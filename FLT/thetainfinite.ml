(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the          *)
(* concrete theta kernel datum of FLT/thetakernel.ml at the infinite         *)
(* places, and the two product formulas over all places, of the standard     *)
(* additive character and of the idele norm.                                 *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), k without real embedding. v is an infinite place of k    *)
(* (an element of infinite_places k: the functions x |-> norm(g x), g a      *)
(* complex embedding), HV = infinite_place_embedding k v the embedding of k  *)
(* chosen for v, E1 = theta_weil_emb1 (k,m) v and E2 = theta_weil_emb2       *)
(* (k,m) v the two embeddings of m chosen above it. An adele has the         *)
(* infinite part FST (a function on the complex embeddings) and the finite   *)
(* part SND (a function on the primes); P is a nonzero prime of the          *)
(* integers of k.                                                            *)
(*                                                                           *)
(* a. THETA_WEIL_COMPONENTS_INFINITE: HV is an embedding of k with place v;  *)
(*    E1 and E2 are two different embeddings of m, and they are exactly the  *)
(*    extensions of HV (ring_homomorphism_extensions); the complex matrix    *)
(*    ring_matrix_map (\a. FST a HV) g of an adelic matrix g in GL2 has the  *)
(*    component of det g as determinant and is multiplicative in g; the      *)
(*    component at HV of idelic_norm (k,m) I x is the product of the         *)
(*    components of x at E1 and E2; the components of sums, products, 0, 1   *)
(*    of adeles of k at HV and of m at E1, E2; an idele of m has nonzero     *)
(*    components at E1, E2; adele_transport (k,m) I z has the component of   *)
(*    z at HV at both E1 and E2. (TINF_EMBEDDINGS_ABOVE: the part on E1, E2  *)
(*    without the hypothesis on the real embeddings.)                        *)
(* b. THETA_WEIL_EMBEDDINGS: there are finitely many places; for an infinite *)
(*    adele z of m the sum over all embeddings g of m of norm(z g)^2 is      *)
(*    twice the sum over the places of norm(z E1)^2 + norm(z E2)^2, and      *)
(*    infinite_idele_norm m z is the product over the places of (norm(z E1)  *)
(*    norm(z E2))^2; the standard character at an infinite adele y of k      *)
(*    (finite part 0) is the product over the places of weil_arch_psi (&1)   *)
(*    (y HV) (TINF_STANDARD_CHARACTER_INFINITE: this part for k alone).      *)
(*    TINF_ITERATE_EMBEDDINGS_ABOVE: any iterated operation over the         *)
(*    embeddings of m is the one over the places of k of the values at E1,   *)
(*    E2 and at their conjugates.                                            *)
(* c. THETA_WEIL_CHARACTER_PRODUCT: for an adele y of k (k any number field  *)
(*    without real embedding) standard_adelic_character k y is the product   *)
(*    over the places of weil_arch_psi (&1) (FST y HV) times the product     *)
(*    over the nonzero primes P of standard_local_character k P (SND y P),   *)
(*    and only finitely many of the latter factors differ from 1.            *)
(* d. THETA_WEIL_IDELE_NORM_PRODUCT: for an idele h of m, sqrt(idele_norm m  *)
(*    h) is the product over the places of norm(FST h E1) norm(FST h E2)     *)
(*    times the product over the nonzero primes P of the square root of      *)
(*    adic_completion_abs at P of the norm, over the completion of k, of     *)
(*    the component semilocal_idele (k,m) I P h of h in the completion       *)
(*    fibre; only finitely many of the latter factors differ from 1.         *)
(*                                                                           *)
(* The first section has the general lemmas (no theta notion):               *)
(*  - sets and iterated operations: TINF_HAS_SIZE_2 (a set of size 2 has an  *)
(*    element, for each element another one, and is the pair of any two      *)
(*    different elements), TINF_ITERATE_PAIR, TINF_SQRT_PRODUCT (the square  *)
(*    root of a product with finite support), the last two corollaries of    *)
(*    theorems of ANT/algmisc.ml and Multivariate/transcendentals.ml;        *)
(*  - embeddings: TINF_ITERATE_COMPLEX_EMBEDDINGS_PAIRS with its forms for   *)
(*    sum and product (a number field without real embedding: its            *)
(*    embeddings are the infinite_place_embedding k v and their conjugates,  *)
(*    without repetition); ANT/infinite_places.ml has the extensions of an   *)
(*    embedding g of k (the embeddings of m that restrict to g) and an       *)
(*    iterated operation over the embeddings of m, sorted by the             *)
(*    restrictions to k;                                                     *)
(*  - the standard character: TINF_RESTRICTION_IN_FINITE_ADELE_RING (a       *)
(*    family that is integral outside a finite set is a finite adele),       *)
(*    TINF_STANDARD_CHARACTER_FINITE_SUPPORT (at a finite adele supported    *)
(*    on a finite set t the character is the product over t of the local     *)
(*    characters), TINF_STANDARD_CHARACTER_INTEGRAL (it is 1 on the          *)
(*    integral finite adeles), TINF_STANDARD_CHARACTER_PRODUCT (the product  *)
(*    formula for any number field, the infinite part written as             *)
(*    standard_adelic_character k (FST y,0));                                *)
(*  - norms: TINF_COMPLETION_FIBRE_NORM (the norm of the completion fibre    *)
(*    over the completion of k is the product of the local norms),           *)
(*    TINF_SEMILOCAL_IDELE_NORM (so the norm of the component of an adele x  *)
(*    is the component of finite_idelic_norm (k,m) I (SND x)),               *)
(*    TINF_FINITE_IDELE_NORM_ABS (finite_idele_norm of a finite idele over   *)
(*    a Dedekind domain is the product of the adic_completion_abs of its     *)
(*    components, almost all 1).                                             *)
(*                                                                           *)
(* Routes. a: COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE (ANT/infinite_places.ml)     *)
(* gives two extensions of HV and the selects of thetakernel.ml pick them;   *)
(* the components are ring homomorphisms (RING_HOMOMORPHISM_ADELE_FST_EVAL   *)
(* of FLT/adelic_strong_approx.ml; RING_MATRIX_DET_MAP,                      *)
(* RING_MATRIX_MAP_MUL of Library/matrix_groups.ml, RING_UNIT_HOMOMORPHIC_   *)
(* IMAGE); the definitions infinite_idelic_norm (FLT/                        *)
(* adele_basechange.ml) and infinite_adele_transport (FLT/                   *)
(* adele_galois.ml). b: the embeddings of m sorted over those of k (an       *)
(* iterated operation over them: ANT/infinite_places.ml), those of k in      *)
(* conjugate pairs (INFINITE_PLACE_EMBEDDING and _CASES of FLT/              *)
(* infinite_adele_mixed.ml; COMPLEX_EMBEDDINGS_CNJ, _CNJ_CNJ,                *)
(* REAL_EMBEDDINGS_CNJ, COMPLEX_EMBEDDINGS_NORM_FUN_EQ of ANT/               *)
(* infinite_places.ml), the extensions of a conjugate (COMPLEX_RING_         *)
(* HOMOMORPHISM_EXTENSIONS_CNJ of adele_basechange.ml), and z(cnj o g) =     *)
(* cnj(z g) for an infinite adele z; STANDARD_ADELIC_CHARACTER_INFINITE      *)
(* (FLT/adelicfourier.ml). c: the character is additive and continuous       *)
(* (ADELIC_ADDITIVE_CHARACTER_STANDARD) and 1 at a single integral           *)
(* component (STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL); every basic      *)
(* open box around an integral finite adele a (OPEN_IN_FINITE_ADELE_         *)
(* TOPOLOGY of FLT/adeles_topology.ml) contains the truncation of a          *)
(* to the finitely many primes where the box is not the integers, and        *)
(* there the character is 1 by finite additivity: so the open set where      *)
(* the character is not 1 does not contain a. An adele is its infinite       *)
(* part plus a finite adele supported on the finitely many primes where it   *)
(* is not integral plus an integral finite adele. d: idele_norm is           *)
(* infinite_idele_norm times finite_idele_norm (FLT/ideles.ml); b for        *)
(* the first factor; for the second FINITE_IDELE_NORM_IDELIC_NORM and        *)
(* FINITE_IDELIC_NORM_UNIT (adele_basechange.ml), FINITE_ADELE_VALUATION_    *)
(* FINITE (FLT/adeles.ml), ADIC_COMPLETION_ABS_FINITE_ADELE and              *)
(* FINITE_IDELE_NORM_ALL_PRIMES (FLT/adelic_height.ml), ALGEBRA_TRACE_       *)
(* NORM_PRODUCT_RING with its hypotheses supplied as in NUMBER_FIELD_TRACE_  *)
(* NORM_COMPLETIONS (adele_basechange.ml), and NUMBER_FIELD_PRIMES_ABOVE     *)
(* for the components of an adele of m in the completion fibre.              *)
(*                                                                           *)
(* Loading: one needs line, FLT/thetakernel.ml; the file sets its            *)
(* numeral priorities and restores the interface at its end.                 *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 20 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetainfinite_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := thetainfinite_saved_tie;;

let thetainfinite_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: sets of two elements, iterated operations.                *)
(* ------------------------------------------------------------------------- *)

(* A set of two elements has an element, for each element another one, and   *)
(* is the pair of any two different elements.                                *)

let TINF_HAS_SIZE_2 = prove
 (`!s:D->bool.
        s HAS_SIZE 2
        ==> (?x. x IN s) /\
            (!x. x IN s ==> ?y. y IN s /\ ~(y = x)) /\
            (!x y. x IN s /\ y IN s /\ ~(y = x) ==> s = {x,y})`,
  GEN_TAC THEN CONV_TAC(LAND_CONV HAS_SIZE_CONV) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:D`; `b:D`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[];
    ASM_MESON_TAC[];
    REWRITE_TAC[IMP_CONJ] THEN REPEAT GEN_TAC THEN
    REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
    REWRITE_TAC[] THEN SET_TAC[]]);;

(* An iterated operation over a pair (from ITERATE_DOUBLETON of              *)
(* ANT/algmisc.ml).                                                          *)

let TINF_ITERATE_PAIR = prove
 (`!op (f:D->B) a b.
        monoidal op /\ ~(a = b) ==> iterate op {a,b} f = op (f a) (f b)`,
  SIMP_TAC[ITERATE_DOUBLETON]);;

(* The square root of a product with finite support (from SQRT_PRODUCT_GEN   *)
(* of Multivariate/transcendentals.ml).                                      *)

let TINF_SQRT_PRODUCT = prove
 (`!(f:B->real) s.
        FINITE {x | x IN s /\ ~(f x = &1)}
        ==> sqrt(product s f) = product s (\x. sqrt(f x))`,
  REPEAT STRIP_TAC THEN MATCH_ACCEPT_TAC SQRT_PRODUCT_GEN);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the complex embeddings of a number field (those of an     *)
(* extension, sorted by their restrictions: ANT/infinite_places.ml).         *)
(* ------------------------------------------------------------------------- *)

(* The complex embeddings of a field without real embedding come in          *)
(* conjugate pairs, one pair for each infinite place.                        *)

let TINF_ITERATE_COMPLEX_EMBEDDINGS_PAIRS = prove
 (`!op (k:A ring) (f:(A->complex)->B).
        monoidal op /\ number_field k /\ real_embeddings k = {}
        ==> iterate op (complex_embeddings k) f =
            iterate op (infinite_places k)
              (\v. op (f(infinite_place_embedding k v))
                      (f(RESTRICTION (ring_carrier k)
                           (cnj o infinite_place_embedding k v))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `c = \g:A->complex. RESTRICTION (ring_carrier k) (cnj o g)` THEN
  SUBGOAL_THEN
   `!g:A->complex. RESTRICTION (ring_carrier k) (cnj o g) = c g`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "c" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring)` THEN
  ABBREV_TAC `nv = \(g:A->complex) (x:A). norm(g x)` THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places k
        ==> (e:(A->real)->A->complex) v IN complex_embeddings k /\
            (nv:(A->complex)->A->real) (e v) = v`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
    EXPAND_TAC "e" THEN EXPAND_TAC "nv" THEN
    MATCH_MP_TAC INFINITE_PLACE_EMBEDDING THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A->complex.
        g IN complex_embeddings k
        ==> c g IN complex_embeddings k /\ c(c g) = g /\ ~(c g = g) /\
            (nv:(A->complex)->A->real) (c g) = nv g /\
            nv g IN infinite_places k /\
            ((e:(A->real)->A->complex) (nv g) = g \/ e (nv g) = c g)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    EXPAND_TAC "c" THEN EXPAND_TAC "nv" THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ; COMPLEX_EMBEDDINGS_CNJ_CNJ] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `g:A->complex`] REAL_EMBEDDINGS_CNJ) THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      MP_TAC(ISPECL
       [`k:A ring`; `g:A->complex`;
        `RESTRICTION (ring_carrier k) (cnj o (g:A->complex))`]
       COMPLEX_EMBEDDINGS_NORM_FUN_EQ) THEN
      ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ];
      REWRITE_TAC[infinite_places; IN_IMAGE] THEN
      EXISTS_TAC `g:A->complex` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "e" THEN MATCH_MP_TAC INFINITE_PLACE_EMBEDDING_CASES THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_embeddings k =
    IMAGE (e:(A->real)->A->complex) (infinite_places k) UNION
    IMAGE (\v. (c:(A->complex)->A->complex) (e v)) (infinite_places k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) (MATCH_MP ITERATE_UNION th) o
      lhand o snd)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    REWRITE_TAC[SET_RULE
     `DISJOINT (IMAGE f s) (IMAGE g s) <=>
      !x y. x IN s /\ y IN s ==> ~((f:C->D) x = g y)`] THEN
    ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `iterate op (IMAGE (e:(A->real)->A->complex) (infinite_places k))
               (f:(A->complex)->B) =
    iterate op (infinite_places k) (f o e) /\
    iterate op (IMAGE (\v. (c:(A->complex)->A->complex) (e v))
                      (infinite_places k)) f =
    iterate op (infinite_places k) (f o (\v. c (e v)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP
     (INST_TYPE [`:A->real`,`:A`; `:A->complex`,`:B`; `:B`,`:C`]
       ITERATE_IMAGE) th)) THEN
    REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP ITERATE_OP th)]) THEN
  REWRITE_TAC[o_THM]);;

let TINF_SUM_COMPLEX_EMBEDDINGS_PAIRS = prove
 (`!(k:A ring) (f:(A->complex)->real).
        number_field k /\ real_embeddings k = {}
        ==> sum (complex_embeddings k) f =
            sum (infinite_places k)
              (\v. f(infinite_place_embedding k v) +
                   f(RESTRICTION (ring_carrier k)
                       (cnj o infinite_place_embedding k v)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sum] THEN
  MATCH_MP_TAC TINF_ITERATE_COMPLEX_EMBEDDINGS_PAIRS THEN
  ASM_REWRITE_TAC[MONOIDAL_REAL_ADD]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the standard additive character of the adeles as the      *)
(* product of its local components.                                          *)
(* ------------------------------------------------------------------------- *)

(* A family of local elements that is integral outside a finite set is a     *)
(* finite adele.                                                             *)

let TINF_RESTRICTION_IN_FINITE_ADELE_RING = prove
 (`!(r:A ring) t f.
        FINITE t /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> f P IN
                 ring_carrier(fraction_ring(adic_completion_ring r P))) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(P IN t)
             ==> f P IN
                 IMAGE (ring_fractionate (adic_completion_ring r P)
                          {a | ring_regular (adic_completion_ring r P) a})
                       (ring_carrier(adic_completion_ring r P)))
        ==> RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})} f IN
            ring_carrier(finite_adele_ring r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:(A->bool)->bool` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_SMT_TAC[]);;

(* Finite additivity: at a finite adele with components x P at the primes    *)
(* of a finite set t and 0 elsewhere the standard character is the product   *)
(* over t of the local characters.                                           *)

let TINF_STANDARD_CHARACTER_FINITE_SUPPORT = prove
 (`!(k:A ring) x t.
        number_field k /\ FINITE t /\
        (!P. P IN t
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                 x P IN
                 ring_carrier
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P)))
        ==> standard_adelic_character k
              (ring_0(infinite_adele_ring k),
               RESTRICTION
                {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k})}
                (\P. if P IN t then x P
                     else ring_0(fraction_ring
                           (adic_completion_ring (ring_of_integers k) P)))) =
            cproduct t (\P. standard_local_character k P (x P))`,
  GEN_TAC THEN GEN_TAC THEN
  ASM_CASES_TAC `number_field (k:A ring)` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && not(is_forall(concl th)))) THEN
    REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; RING_OF_INTEGERS];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[standard_local_character; RING_OF_INTEGERS] THEN
  FIRST_X_ASSUM(fun th ->
    W(MP_TAC o PART_MATCH (rand o rand) th o rand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`ring_of_integers (k:A ring)`; `{p:A->bool}`;
        `\P:A->bool.
            if P = p
            then (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) p
            else ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers (k:A ring)) P))`]
       TINF_RESTRICTION_IN_FINITE_ADELE_RING);
      MP_TAC(ISPECL
       [`ring_of_integers (k:A ring)`; `t:(A->bool)->bool`;
        `\P:A->bool.
            if P IN t
            then (x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
            else ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers (k:A ring)) P))`]
       TINF_RESTRICTION_IN_FINITE_ADELE_RING)] THEN
    REWRITE_TAC[RING_OF_INTEGERS; FINITE_SING; IN_SING] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    (CONJ_TAC THEN X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
     ASM_REWRITE_TAC[] THENL
      [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0];
       MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
         SUBRING_ADIC_COMPLETION_INTEGERS) THEN
       SIMP_TAC[subring_of]]);
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[adele_ring; PROD_RING] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONJ_TAC THENL [SIMP_TAC[RING_ADD_LZERO; RING_0]; ALL_TAC] THEN
  REWRITE_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `q:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM; IN_INSERT] THEN
  ASM_CASES_TAC `q:A->bool = p` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RING_ADD_RZERO];
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_0]]);;

(* The standard character is 1 at the integral finite adeles: it is          *)
(* continuous, and every basic open box around an integral finite adele a    *)
(* contains the truncation of a to finitely many primes.                     *)

let TINF_STANDARD_CHARACTER_INTEGRAL = prove
 (`!(k:A ring) a.
        number_field k /\
        a IN integral_finite_adeles (ring_of_integers k)
        ==> standard_adelic_character k
              (ring_0(infinite_adele_ring k),a) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `f = \b:(A->bool)->(num->A->bool)#(num->A->bool)->bool.
          standard_adelic_character (k:A ring)
            (ring_0(infinite_adele_ring k),b)` THEN
  SUBGOAL_THEN
   `(f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a =
    Cx(&1)`
  MP_TAC THENL
   [ALL_TAC; EXPAND_TAC "f" THEN REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `continuous_map
     (finite_adele_topology (ring_of_integers (k:A ring)),euclidean)
     (f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `(f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) =
      standard_adelic_character (k:A ring) o
      (\b. ring_0(infinite_adele_ring k),b)`
    SUBST1_TAC THENL
     [EXPAND_TAC "f" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN CONJ_TAC THENL
     [REWRITE_TAC[adele_topology; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST] THEN
      DISJ2_TAC THEN
      REWRITE_TAC[REWRITE_RULE[topological_ring]
        TOPOLOGICAL_RING_INFINITE_ADELE_RING; RING_0];
      MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
      ASM_SIMP_TAC[adelic_additive_character]];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_map] THEN
  DISCH_THEN(MP_TAC o SPEC `(:complex) DELETE Cx(&1)` o CONJUNCT2) THEN
  SIMP_TAC[GSYM OPEN_IN; OPEN_DELETE; OPEN_UNIV] THEN
  ASM_SIMP_TAC[OPEN_IN_FINITE_ADELE_TOPOLOGY;
               TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN
  DISCH_THEN(MP_TAC o SPEC
   `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_DELETE; IN_UNIV] THEN
  ASM_CASES_TAC
   `(f:((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) a =
    Cx(&1)` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `u:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `t = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 (ring_of_integers k)}) /\
             ~((u:(A->bool)->((num->A->bool)#(num->A->bool)->bool)->bool)
                 P =
               IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {c | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               c})
                     (ring_carrier
                        (adic_completion_ring (ring_of_integers k) P)))}` THEN
  UNDISCH_TAC
   `a IN integral_finite_adeles (ring_of_integers (k:A ring))` THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\
        ~(P = {ring_0 (ring_of_integers k)})
        ==> ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) P)) IN
            IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {c | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) c})
                  (ring_carrier
                     (adic_completion_ring (ring_of_integers k) P)) /\
            IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {c | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) c})
                  (ring_carrier
                     (adic_completion_ring (ring_of_integers k) P)) SUBSET
            ring_carrier(fraction_ring
              (adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
      SUBRING_ADIC_COMPLETION_INTEGERS) THEN
    SIMP_TAC[subring_of];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION
     {P | prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 (ring_of_integers k)})}
     (\P. if P IN t
          then (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
          else ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers k) P)))` o
   GEN_REWRITE_RULE I [SUBSET]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [UNDISCH_TAC
       `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        cartesian_product
         {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 (ring_of_integers k)})} u` THEN
      REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      UNDISCH_TAC `~((q:A->bool) IN t)` THEN EXPAND_TAC "t" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `d ==> (c /\ ~d ==> e)`) THEN
  EXPAND_TAC "f" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `t:(A->bool)->bool`] TINF_STANDARD_CHARACTER_FINITE_SUPPORT) THEN
  REWRITE_TAC[RING_OF_INTEGERS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `q:A->bool` THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS]);;

(* The product formula: an adele is its infinite part, plus a finite adele   *)
(* supported on the finitely many primes where it is not integral, plus an   *)
(* integral finite adele.                                                    *)

let TINF_STANDARD_CHARACTER_PRODUCT = prove
 (`!(k:A ring) y.
        number_field k /\ y IN ring_carrier (adele_ring k)
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~(standard_local_character k P (SND y P) =
                          Cx(&1))} /\
            standard_adelic_character k y =
            standard_adelic_character k
              (FST y,ring_0(finite_adele_ring (ring_of_integers k))) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})}
                     (\P. standard_local_character k P (SND y P))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
  REWRITE_TAC[GSYM adele_ring] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[adelic_additive_character] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `s = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\
             ~((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
               IMAGE (ring_fractionate
                        (adic_completion_ring (ring_of_integers k) P)
                        {c | ring_regular
                               (adic_completion_ring (ring_of_integers k) P)
                               c})
                     (ring_carrier
                        (adic_completion_ring (ring_of_integers k) P)))}` THEN
  SUBGOAL_THEN
   `FINITE(s:(A->bool)->bool) /\
    (!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
         ==> (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
             ring_carrier(fraction_ring
               (adic_completion_ring (ring_of_integers k) P))) /\
    EXTENSIONAL {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                     ~(P = {ring_0 k})} a`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
    EXPAND_TAC "s" THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_OF_INTEGERS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> ring_0(fraction_ring
              (adic_completion_ring (ring_of_integers k) P)) IN
            IMAGE (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {c | ring_regular
                            (adic_completion_ring (ring_of_integers k) P) c})
                  (ring_carrier
                     (adic_completion_ring (ring_of_integers k) P))`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `q:A->bool`]
      SUBRING_ADIC_COMPLETION_INTEGERS) THEN
    SIMP_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s)
        ==> standard_local_character k P
              ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) =
            Cx(&1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:A->bool` THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) q` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q = {ring_0 (k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `q:A->bool` THEN
    MATCH_MP_TAC(TAUT
     `(a /\ b /\ ~d ==> c) ==> (a /\ b /\ ~c ==> d)`) THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                  ~(P = {ring_0 k})}
             (\P. standard_local_character k P
                   ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)) =
    cproduct s (\P. standard_local_character k P (a P))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    CONJ_TAC THENL [EXPAND_TAC "s" THEN SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `a1 = RESTRICTION
          {P | prime_ideal (ring_of_integers (k:A ring)) P /\
               ~(P = {ring_0 k})}
          (\P. if P IN s
               then (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
               else ring_0(fraction_ring
                     (adic_completion_ring (ring_of_integers k) P)))` THEN
  ABBREV_TAC
   `a2 = RESTRICTION
          {P | prime_ideal (ring_of_integers (k:A ring)) P /\
               ~(P = {ring_0 k})}
          (\P. if P IN s
               then ring_0(fraction_ring
                     (adic_completion_ring (ring_of_integers k) P))
               else (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)` THEN
  SUBGOAL_THEN
   `(a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    integral_finite_adeles (ring_of_integers (k:A ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "a2" THEN
    REWRITE_TAC[integral_finite_adeles; RING_OF_INTEGERS;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `~((q:A->bool) IN s)` THEN EXPAND_TAC "s" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    REWRITE_TAC[subring_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a1:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `s:(A->bool)->bool`;
      `\P:A->bool.
          if P IN s
          then (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P
          else ring_0(fraction_ring
                (adic_completion_ring (ring_of_integers (k:A ring)) P))`]
     TINF_RESTRICTION_IN_FINITE_ADELE_RING) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `q:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[RING_0]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (finite_adele_ring(ring_of_integers (k:A ring))) a1 a2 =
    (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a1"; "a2"] THEN
    REWRITE_TAC[FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    SUBGOAL_THEN
     `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) =
      RESTRICTION {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                       ~(P = {ring_0 k})} a`
     (fun th -> GEN_REWRITE_TAC RAND_CONV [th])
    THENL
     [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
      ASM_REWRITE_TAC[IN];
      ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[RING_ADD_LZERO; RING_ADD_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(A->complex)->complex,
     a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) =
    ring_add (adele_ring k)
      (z,ring_0(finite_adele_ring (ring_of_integers k)))
      (ring_add (adele_ring k)
         (ring_0(infinite_adele_ring k),a1)
         (ring_0(infinite_adele_ring k),a2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_SIMP_TAC[PAIR_EQ; RING_ADD_RZERO; RING_ADD_LZERO; RING_0; RING_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(A->complex)->complex,
     ring_0(finite_adele_ring (ring_of_integers (k:A ring)))) IN
    ring_carrier(adele_ring k) /\
    (ring_0(infinite_adele_ring (k:A ring)),
     (a1:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    ring_carrier(adele_ring k) /\
    (ring_0(infinite_adele_ring (k:A ring)),
     (a2:(A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    ring_carrier(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; FST; SND] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[TINF_STANDARD_CHARACTER_INTEGRAL; COMPLEX_MUL_RID] THEN
  EXPAND_TAC "a1" THEN
  MATCH_MP_TAC TINF_STANDARD_CHARACTER_FINITE_SUPPORT THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the norm of the completion fibre, the finite idele        *)
(* norm by local absolute values.                                            *)
(* ------------------------------------------------------------------------- *)

(* The norm of the completion fibre (the product of the completions of l     *)
(* at the primes above p) over the completion of k at p is the product of    *)
(* the local norms.                                                          *)

let TINF_COMPLETION_FIBRE_NORM = prove
 (`!(k:A ring) (l:B ring) h p x.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        x IN ring_carrier(completion_fibre (k,l) h p)
        ==> algebra_norm
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p) x =
            ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             {P | prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P}
             (\P. algebra_norm
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p),
                    fraction_ring
                     (adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)
                   (x P))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom] THEN
  ABBREV_TAC
   `fbr = {P | prime_ideal (ring_of_integers l) P /\
               IMAGE (h:A->B) p SUBSET P}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN fbr
        ==> ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (h:A->B) p P) /\
            ?n g. free_basis
                   (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                    fraction_ring(adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P) n g`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN EXPAND_TAC "fbr" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN STRIP_TAC THEN
    EXISTS_TAC
     `extension_degree
       (fraction_ring(adic_completion_ring (ring_of_integers k) p),
        fraction_ring(adic_completion_ring (ring_of_integers l) P))
       (adic_completion_field_hom
         (ring_of_integers k,ring_of_integers l) (h:A->B) p P)` THEN
    MATCH_MP_TAC FINITE_EXTENSION_FREE_BASIS THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) p P`;
      `fraction_ring(adic_completion_ring (ring_of_integers k:A ring) p)`;
      `fraction_ring(adic_completion_ring (ring_of_integers l:B ring) P)`]
      EXTENSION_DEGREE_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_RELATIVE_LOCAL_DEGREE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM adic_completion_field_hom] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
    REWRITE_TAC[field_extension; MULT_EQ_0] THEN
    ANTS_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC(TAUT `~p ==> (p <=> ~q) ==> q`) THEN ASM_ARITH_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    MP_TAC(ISPECL [`ring_of_integers l:B ring`; `P:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
    SIMP_TAC[field_of_fractions];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
    `\P. fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
    `\P. adic_completion_field_hom
          (ring_of_integers k:A ring,ring_of_integers l:B ring) (h:A->B) p P`;
    `fbr:(B->bool)->bool`;
    `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
   ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2));;

(* The component of an adele of l in the completion fibre above p; its       *)
(* norm is the component at p of the idelic norm.                            *)

let TINF_SEMILOCAL_IDELE_NORM = prove
 (`!(k:A ring) (l:B ring) h p x.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        x IN ring_carrier (adele_ring l)
        ==> semilocal_idele (k,l) h p x IN
            ring_carrier(completion_fibre (k,l) h p) /\
            algebra_norm
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              completion_fibre (k,l) h p)
             (completion_fibre_hom (k,l) h p)
             (semilocal_idele (k,l) h p x) =
            finite_idelic_norm (k,l) h (SND x) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING; semilocal_idele;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    X_GEN_TAC `q:B->bool` THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIMES_ABOVE) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o SPEC `q:B->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `(x:((B->complex)->complex)#
         ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) IN
      ring_carrier (adele_ring l)` THEN
    SPEC_TAC(`x:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`,
             `x:((B->complex)->complex)#
                ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS;
                FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                RING_OF_INTEGERS] THEN
    ASM_SIMP_TAC[];
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
      `semilocal_idele (k:A ring,l:B ring) h p x`]
     TINF_COMPLETION_FIBRE_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[finite_idelic_norm; RESTRICTION; IN_ELIM_THM;
                    RING_OF_INTEGERS] THEN
    MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[semilocal_idele; prime_fibre; RESTRICTION; IN_ELIM_THM]]);;

(* The norm of a finite idele is the product of the absolute values of its   *)
(* components, almost all of which are 1.                                    *)

let TINF_FINITE_IDELE_NORM_ABS = prove
 (`!(r:A ring) a.
        dedekind_domain r /\ ring_unit (finite_adele_ring r) a
        ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        ~(adic_completion_abs r P (a P) = &1)} /\
            finite_idele_norm r a =
            product {P | prime_ideal r P /\ ~(P = {ring_0 r})}
                    (\P. adic_completion_abs r P (a P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})
        ==> adic_completion_abs r P
              ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) =
            &(ideal_norm r P) zpow --(finite_adele_valuation r P a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC ADIC_COMPLETION_ABS_FINITE_ADELE THEN
    UNDISCH_TAC `ring_unit (finite_adele_ring (r:A ring)) a` THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
                IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     FINITE_ADELE_VALUATION_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(adic_completion_abs (r:A ring) P
          ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) = &1)` THEN
    ASM_SIMP_TAC[INT_NEG_0; REAL_ZPOW_0];
    REWRITE_TAC[GSYM FINITE_IDELE_NORM_ALL_PRIMES] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The infinite places: the embedding of k at a place and the two            *)
(* embeddings of m above it; the components of adeles and of adelic          *)
(* matrices there (a).                                                       *)
(* ------------------------------------------------------------------------- *)

(* The two selected embeddings of m above the embedding of k at a place      *)
(* (no hypothesis on the real embeddings of k).                              *)

let TINF_EMBEDDINGS_ABOVE = prove
 (`!(k:A ring) (m:A ring) v.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ v IN infinite_places k
        ==> theta_weil_emb1 (k,m) v IN complex_embeddings m /\
            theta_weil_emb2 (k,m) v IN complex_embeddings m /\
            ~(theta_weil_emb1 (k,m) v = theta_weil_emb2 (k,m) v) /\
            ring_homomorphism_extensions (k,m,complex_ring)
              (I,infinite_place_embedding k v) =
            {theta_weil_emb1 (k,m) v,theta_weil_emb2 (k,m) v} /\
            RESTRICTION (ring_carrier k) (theta_weil_emb1 (k,m) v o I) =
            infinite_place_embedding k v /\
            RESTRICTION (ring_carrier k) (theta_weil_emb2 (k,m) v o I) =
            infinite_place_embedding k v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `m:A ring`;
                 `infinite_place_embedding (k:A ring) v`]
    COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`;
                 `infinite_place_embedding (k:A ring) v`]
    RING_HOMOMORPHISM_EXTENSIONS_COMPLEX_EMBEDDINGS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = ring_homomorphism_extensions (k:A ring,m:A ring,complex_ring)
          (I,infinite_place_embedding k v)` THEN
  DISCH_THEN(fun th ->
    SUBST1_TAC(SYM th) THEN
    SUBGOAL_THEN
     `!f:A->complex.
          f IN s
          ==> f IN complex_embeddings m /\
              RESTRICTION (ring_carrier k) (f o I) =
              infinite_place_embedding k v`
    (LABEL_TAC "ext") THENL [REWRITE_TAC[th; IN_ELIM_THM]; ALL_TAC]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TINF_HAS_SIZE_2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN `theta_weil_emb1 (k:A ring,m:A ring) v IN s` ASSUME_TAC THENL
   [REWRITE_TAC[theta_weil_emb1] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "s")) THEN
    CONV_TAC SELECT_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `theta_weil_emb2 (k:A ring,m:A ring) v IN s /\
    ~(theta_weil_emb2 (k,m) v = theta_weil_emb1 (k,m) v)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[theta_weil_emb2] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = "s")) THEN
    CONV_TAC SELECT_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(theta_weil_emb1 (k:A ring,m:A ring) v = theta_weil_emb2 (k,m) v)`
  ASSUME_TAC THENL
   [DISCH_THEN(ASSUME_TAC o SYM) THEN
    UNDISCH_TAC
     `~(theta_weil_emb2 (k:A ring,m:A ring) v = theta_weil_emb1 (k,m) v)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`theta_weil_emb1 (k:A ring,m:A ring) v`;
    `theta_weil_emb2 (k:A ring,m:A ring) v`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "ext" (fun th ->
    MP_TAC(SPEC `theta_weil_emb1 (k:A ring,m:A ring) v` th) THEN
    MP_TAC(SPEC `theta_weil_emb2 (k:A ring,m:A ring) v` th)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let THETA_WEIL_COMPONENTS_INFINITE = prove
 (`!(k:A ring) (m:A ring) v.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     v IN infinite_places k
     ==> infinite_place_embedding k v IN complex_embeddings k /\
         (\x. norm(infinite_place_embedding k v x)) = v /\
         theta_weil_emb1 (k,m) v IN complex_embeddings m /\
         theta_weil_emb2 (k,m) v IN complex_embeddings m /\
         ~(theta_weil_emb1 (k,m) v = theta_weil_emb2 (k,m) v) /\
         ring_homomorphism_extensions (k,m,complex_ring)
           (I,infinite_place_embedding k v) =
         {theta_weil_emb1 (k,m) v,theta_weil_emb2 (k,m) v} /\
         (!(g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> ring_matrix_det complex_ring
                  (ring_matrix_map
                     (\a. FST a (infinite_place_embedding k v)) g) =
                FST(ring_matrix_det (adele_ring k) g)
                   (infinite_place_embedding k v)) /\
         (!(g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) g'.
            g IN group_carrier(general_linear_group(adele_ring k)) /\
            g' IN group_carrier(general_linear_group(adele_ring k))
            ==> ring_matrix_map (\a. FST a (infinite_place_embedding k v))
                  (ring_matrix_mul (adele_ring k) g g') =
                ring_matrix_mul complex_ring
                  (ring_matrix_map
                     (\a. FST a (infinite_place_embedding k v)) g)
                  (ring_matrix_map
                     (\a. FST a (infinite_place_embedding k v)) g')) /\
         (!x. x IN ring_carrier (adele_ring m)
              ==> FST(idelic_norm (k,m) I x) (infinite_place_embedding k v) =
                  FST x (theta_weil_emb1 (k,m) v) *
                  FST x (theta_weil_emb2 (k,m) v)) /\
         (!x y. x IN ring_carrier (adele_ring m) /\
                y IN ring_carrier (adele_ring m)
                ==> FST(ring_mul (adele_ring m) x y)
                       (theta_weil_emb1 (k,m) v) =
                    FST x (theta_weil_emb1 (k,m) v) *
                    FST y (theta_weil_emb1 (k,m) v) /\
                    FST(ring_mul (adele_ring m) x y)
                       (theta_weil_emb2 (k,m) v) =
                    FST x (theta_weil_emb2 (k,m) v) *
                    FST y (theta_weil_emb2 (k,m) v) /\
                    FST(ring_add (adele_ring m) x y)
                       (theta_weil_emb1 (k,m) v) =
                    FST x (theta_weil_emb1 (k,m) v) +
                    FST y (theta_weil_emb1 (k,m) v) /\
                    FST(ring_add (adele_ring m) x y)
                       (theta_weil_emb2 (k,m) v) =
                    FST x (theta_weil_emb2 (k,m) v) +
                    FST y (theta_weil_emb2 (k,m) v)) /\
         FST(ring_1 (adele_ring m)) (theta_weil_emb1 (k,m) v) = Cx(&1) /\
         FST(ring_1 (adele_ring m)) (theta_weil_emb2 (k,m) v) = Cx(&1) /\
         (!h. ring_unit (adele_ring m) h
              ==> ~(FST h (theta_weil_emb1 (k,m) v) = Cx(&0)) /\
                  ~(FST h (theta_weil_emb2 (k,m) v) = Cx(&0))) /\
         (!y z. y IN ring_carrier (adele_ring k) /\
                z IN ring_carrier (adele_ring k)
                ==> FST(ring_mul (adele_ring k) y z)
                       (infinite_place_embedding k v) =
                    FST y (infinite_place_embedding k v) *
                    FST z (infinite_place_embedding k v) /\
                    FST(ring_add (adele_ring k) y z)
                       (infinite_place_embedding k v) =
                    FST y (infinite_place_embedding k v) +
                    FST z (infinite_place_embedding k v) /\
                    FST(ring_sub (adele_ring k) y z)
                       (infinite_place_embedding k v) =
                    FST y (infinite_place_embedding k v) -
                    FST z (infinite_place_embedding k v)) /\
         FST(ring_0 (adele_ring k)) (infinite_place_embedding k v) =
         Cx(&0) /\
         FST(ring_1 (adele_ring k)) (infinite_place_embedding k v) =
         Cx(&1) /\
         (!z. z IN ring_carrier (adele_ring k)
              ==> FST(adele_transport (k,m) I z)
                     (theta_weil_emb1 (k,m) v) =
                  FST z (infinite_place_embedding k v) /\
                  FST(adele_transport (k,m) I z)
                     (theta_weil_emb2 (k,m) v) =
                  FST z (infinite_place_embedding k v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`] INFINITE_PLACE_EMBEDDING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    TINF_EMBEDDINGS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring) v` THEN
  ABBREV_TAC `e1 = theta_weil_emb1 (k:A ring,m:A ring) v` THEN
  ABBREV_TAC `e2 = theta_weil_emb2 (k:A ring,m:A ring) v` THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`]
    RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
  MP_TAC(ISPECL [`m:A ring`; `e1:A->complex`]
    RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
  MP_TAC(ISPECL [`m:A ring`; `e2:A->complex`]
    RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC
     `g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`adele_ring (k:A ring)`; `complex_ring`;
      `\a:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
          FST a (e:A->complex)`;
      `g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
     RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC
     [`g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`;
      `g':(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC
     `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN REWRITE_TAC[idelic_norm; infinite_idelic_norm] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                 NOT_IN_EMPTY; COMPLEX_MUL_RID];
    RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC
     `h:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`adele_ring (m:A ring)`; `complex_ring`;
        `\a:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
            FST a (e1:A->complex)`;
        `h:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       RING_UNIT_HOMOMORPHIC_IMAGE);
      MP_TAC(ISPECL
       [`adele_ring (m:A ring)`; `complex_ring`;
        `\a:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
            FST a (e2:A->complex)`;
        `h:((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
       RING_UNIT_HOMOMORPHIC_IMAGE)] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV];
    RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[ring_sub; RING_NEG; complex_sub];
    RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[];
    RULE_ASSUM_TAC(REWRITE_RULE
     [ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC
     `z:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    REWRITE_TAC[adele_transport; infinite_adele_transport] THEN
    ASM_REWRITE_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* The embeddings of m over the places of k: sums and products over them;    *)
(* the standard character at the infinite adeles (b).                        *)
(* ------------------------------------------------------------------------- *)

(* An iterated operation over the embeddings of m as one over the places     *)
(* of k: the two embeddings above each place and their conjugates.           *)

let TINF_ITERATE_EMBEDDINGS_ABOVE = prove
 (`!op (k:A ring) (m:A ring) (f:(A->complex)->B).
        monoidal op /\
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {}
        ==> iterate op (complex_embeddings m) f =
            iterate op (infinite_places k)
              (\v. op (op (f(theta_weil_emb1 (k,m) v))
                          (f(theta_weil_emb2 (k,m) v)))
                      (op (f(RESTRICTION (ring_carrier m)
                               (cnj o theta_weil_emb1 (k,m) v)))
                          (f(RESTRICTION (ring_carrier m)
                               (cnj o theta_weil_emb2 (k,m) v)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`op:B->B->B`; `k:A ring`; `m:A ring`; `I:A->A`; `f:(A->complex)->B`]
   ITERATE_COMPLEX_EMBEDDINGS_EXTENSIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`op:B->B->B`; `k:A ring`;
    `\g. iterate (op:B->B->B)
           (ring_homomorphism_extensions (k:A ring,m:A ring,complex_ring)
              (I,g))
           (f:(A->complex)->B)`]
   TINF_ITERATE_COMPLEX_EMBEDDINGS_PAIRS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP ITERATE_EQ) THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
    TINF_EMBEDDINGS_ABOVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_RING_HOMOMORPHISM_EXTENSIONS_CNJ] THEN
  REWRITE_TAC[IMAGE_CLAUSES] THEN BINOP_TAC THEN
  MATCH_MP_TAC TINF_ITERATE_PAIR THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]);;

(* The standard character at an infinite adele of k as a product over the    *)
(* places (k alone).                                                         *)

let TINF_STANDARD_CHARACTER_INFINITE = prove
 (`!(k:A ring) y.
        number_field k /\ real_embeddings k = {} /\
        y IN ring_carrier (infinite_adele_ring k)
        ==> standard_adelic_character k
              (y,ring_0 (finite_adele_ring (ring_of_integers k))) =
            cproduct (infinite_places k)
                     (\v. weil_arch_psi (&1)
                            (y (infinite_place_embedding k v)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[STANDARD_ADELIC_CHARACTER_INFINITE] THEN
  ASM_SIMP_TAC[TINF_SUM_COMPLEX_EMBEDDINGS_PAIRS] THEN
  SUBGOAL_THEN `FINITE(infinite_places (k:A ring))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_INFINITE_PLACES]; ALL_TAC] THEN
  REWRITE_TAC[weil_arch_psi; COMPLEX_ADD_CNJ; REAL_MUL_LID] THEN
  ASM_SIMP_TAC[GSYM CEXP_VSUM] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_CX] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `y IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `infinite_place_embedding (k:A ring) v` o
    CONJUNCT2) THEN
  ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDING] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_CNJ] THEN REAL_ARITH_TAC);;

let THETA_WEIL_EMBEDDINGS = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {}
     ==> FINITE (infinite_places k) /\
         (!z. z IN ring_carrier (infinite_adele_ring m)
              ==> sum (complex_embeddings m) (\g. norm(z g) pow 2) =
                  &2 * sum (infinite_places k)
                           (\v. norm(z (theta_weil_emb1 (k,m) v)) pow 2 +
                                norm(z (theta_weil_emb2 (k,m) v)) pow 2) /\
                  infinite_idele_norm m z =
                  product (infinite_places k)
                          (\v. (norm(z (theta_weil_emb1 (k,m) v)) *
                                norm(z (theta_weil_emb2 (k,m) v))) pow 2)) /\
         (!y. y IN ring_carrier (infinite_adele_ring k)
              ==> standard_adelic_character k
                    (y,ring_0 (finite_adele_ring (ring_of_integers k))) =
                  cproduct (infinite_places k)
                           (\v. weil_arch_psi (&1)
                                  (y (infinite_place_embedding k v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_INFINITE_PLACES; TINF_STANDARD_CHARACTER_INFINITE] THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings m
        ==> norm((z:(A->complex)->complex)
                   (RESTRICTION (ring_carrier m) (cnj o g))) = norm(z g)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (m:A ring))` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
    SIMP_TAC[COMPLEX_NORM_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN infinite_places k
        ==> theta_weil_emb1 (k:A ring,m:A ring) v IN complex_embeddings m /\
            theta_weil_emb2 (k,m) v IN complex_embeddings m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `v:A->real`]
      TINF_EMBEDDINGS_ABOVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[sum] THEN
    MP_TAC(ISPECL
     [`(+):real->real->real`; `k:A ring`; `m:A ring`;
      `\g:A->complex. norm((z:(A->complex)->complex) g) pow 2`]
     TINF_ITERATE_EMBEDDINGS_ABOVE) THEN
    ASM_REWRITE_TAC[MONOIDAL_REAL_ADD] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM sum; GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[infinite_idele_norm; product] THEN
    MP_TAC(ISPECL
     [`( * ):real->real->real`; `k:A ring`; `m:A ring`;
      `\g:A->complex. norm((z:(A->complex)->complex) g)`]
     TINF_ITERATE_EMBEDDINGS_ABOVE) THEN
    ASM_REWRITE_TAC[MONOIDAL_REAL_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM product] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The product formula of the standard character over all places (c).        *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_CHARACTER_PRODUCT = prove
 (`!(k:A ring) y.
     number_field k /\ real_embeddings k = {} /\
     y IN ring_carrier (adele_ring k)
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ~(standard_local_character k P (SND y P) = Cx(&1))} /\
         standard_adelic_character k y =
         cproduct (infinite_places k)
                  (\v. weil_arch_psi (&1)
                         (FST y (infinite_place_embedding k v))) *
         cproduct {P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k})}
                  (\P. standard_local_character k P (SND y P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TINF_STANDARD_CHARACTER_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC TINF_STANDARD_CHARACTER_INFINITE THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(y:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
    ring_carrier (adele_ring k)` THEN
  SPEC_TAC(`y:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`,
           `y:((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
  SIMP_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* The idele norm of m as a product over the places of k (d).                *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_IDELE_NORM_PRODUCT = prove
 (`!(k:A ring) (m:A ring) h.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
     ring_unit (adele_ring m) h
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ~(adic_completion_abs (ring_of_integers k) P
                        (algebra_norm
                          (fraction_ring
                            (adic_completion_ring (ring_of_integers k) P),
                           completion_fibre (k,m) I P)
                          (completion_fibre_hom (k,m) I P)
                          (semilocal_idele (k,m) I P h)) = &1)} /\
         sqrt(idele_norm m h) =
         product (infinite_places k)
                 (\v. norm(FST h (theta_weil_emb1 (k,m) v)) *
                      norm(FST h (theta_weil_emb2 (k,m) v))) *
         product {P | prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})}
                 (\P. sqrt(adic_completion_abs (ring_of_integers k) P
                            (algebra_norm
                              (fraction_ring
                                (adic_completion_ring
                                  (ring_of_integers k) P),
                               completion_fibre (k,m) I P)
                              (completion_fibre_hom (k,m) I P)
                              (semilocal_idele (k,m) I P h))))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `m:A ring`; `z:(A->complex)->complex`;
    `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING] THEN
  REWRITE_TAC[GSYM adele_ring] THEN STRIP_TAC THEN
  ABBREV_TAC
   `b = finite_idelic_norm (k:A ring,m:A ring) I
          (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> algebra_norm
             (fraction_ring(adic_completion_ring (ring_of_integers k) P),
              completion_fibre (k,m) I P)
             (completion_fibre_hom (k,m) I P)
             (semilocal_idele (k:A ring,m:A ring) I P (z,a)) =
            (b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "b" THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
      `(z:(A->complex)->complex,
        a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     TINF_SEMILOCAL_IDELE_NORM) THEN
    ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
   TINF_FINITE_IDELE_NORM_ABS) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  ANTS_TAC THENL
   [EXPAND_TAC "b" THEN
    MATCH_MP_TAC FINITE_IDELIC_NORM_UNIT THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(adic_completion_abs (ring_of_integers k) P
            (algebra_norm
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               completion_fibre (k,m) I P)
              (completion_fibre_hom (k,m) I P)
              (semilocal_idele (k:A ring,m:A ring) I P (z,a))) = &1)} =
    {P | prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k}) /\
         ~(adic_completion_abs (ring_of_integers k) P
             ((b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P) = &1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `q:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) q` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `q = {ring_0 (k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                 ~(P = {ring_0 k})}
            (\P. sqrt(adic_completion_abs (ring_of_integers k) P
                       (algebra_norm
                         (fraction_ring
                           (adic_completion_ring (ring_of_integers k) P),
                          completion_fibre (k,m) I P)
                         (completion_fibre_hom (k,m) I P)
                         (semilocal_idele (k:A ring,m:A ring) I P (z,a))))) =
    product {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                 ~(P = {ring_0 k})}
            (\P. sqrt(adic_completion_abs (ring_of_integers k) P
                 ((b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[idele_norm; SQRT_MUL] THEN BINOP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`] THETA_WEIL_EMBEDDINGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
    DISCH_THEN(MP_TAC o SPEC `z:(A->complex)->complex`) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[SQRT_PRODUCT] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC POW_2_SQRT THEN
    SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`;
      `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
     FINITE_IDELE_NORM_IDELIC_NORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TINF_SQRT_PRODUCT THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC]]);;

the_interface := thetainfinite_saved_interface;;
