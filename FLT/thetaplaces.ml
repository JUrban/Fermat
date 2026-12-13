(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series:              *)
(* the concrete theta kernel datum, part 1: the Weil datum at each prime of  *)
(* k and the components at a prime of adeles, matrices and pairs.            *)
(*                                                                           *)
(* Setting: k and m number fields on one type A, m of degree 2 over k (the   *)
(* inclusion is I), P a nonzero prime of the integers of k. KP is the        *)
(* completion of k at P (fraction_ring(adic_completion_ring (ring_of_        *)
(* integers k) P)) with the absolute value adic_completion_abs               *)
(* (ring_of_integers k) P; FIB = completion_fibre (k,m) I P is the product   *)
(* of the completions of m at the primes Q over P (the set prime_fibre       *)
(* (k,m) I P), a KP-algebra through completion_fibre_hom (k,m) I P. An       *)
(* adele has the infinite part FST and the finite part SND. The components   *)
(* at P: of an adele y of k the element SND y P of KP; of an adele x of m    *)
(* the element semilocal_idele (k,m) I P x of FIB (the family of the SND x   *)
(* Q, Q over P; defined for every adele); of a matrix g over the adeles of   *)
(* k the matrix ring_matrix_map (\a. SND a P) g over KP.                     *)
(* theta_weil_local (k,m) P (FLT/thetakernel.ml) is the tuple D of           *)
(* FLT/weildatum.ml at P, with the uniformizer theta_weil_unif k P and       *)
(* the measure theta_weil_measure (k,m) P, both defined by choice.           *)
(*                                                                           *)
(* The statements:                                                           *)
(*   THETA_WEIL_LOCAL_DATUM  theta_weil_unif k P is the unique w of KP with  *)
(*     diag(w,1), embedded at P, equal to hecke_generator k P, and has       *)
(*     absolute value 1 / N(P); theta_weil_local (k,m) P satisfies           *)
(*     weil_datum, with the level of standard_local_character k P (which is  *)
(*     >= 0) and the product topology of the fibre, and weil_selfdual; its   *)
(*     integers weil_ball D 0 are the product of the completed integers,     *)
(*     theta_weil_units (k,m) P is semilocal_integral_units (k,m) I P, and   *)
(*     the norm of the fibre is the product of the local norms.              *)
(*   THETA_WEIL_GOOD_PRIMES  all but finitely many nonzero primes are in     *)
(*     theta_weil_good (k,m); at a good prime the datum has level 0 and the  *)
(*     dual of the integers is the integers; for a Hecke character chi of m  *)
(*     the set theta_weil_bad (k,m) chi is a finite set of nonzero primes,   *)
(*     and at a nonzero prime outside it the prime is good and               *)
(*     semilocal_character (k,m) I chi P is 1 on theta_weil_units (k,m) P.   *)
(*   THETA_WEIL_COMPONENTS_FINITE  the component at P of a matrix of GL2 of  *)
(*     the adeles of k is in GL2(KP), with the component of the determinant  *)
(*     as determinant, and products go to products; the component of an      *)
(*     adele x of m is in FIB, and the component at P of idelic_norm (k,m)   *)
(*     I x is the norm of the fibre at it; sums, products, 1, units and      *)
(*     inverses of adeles of m go to those of the components; the same for   *)
(*     the adeles of k (with differences and 0; the component of an idele    *)
(*     is not 0); the component of adele_transport (k,m) I z is              *)
(*     completion_fibre_hom at the component of z.                           *)
(*   THETA_WEIL_COMPONENTS_INTEGRAL  at all but finitely many nonzero        *)
(*     primes P: the component of an adele of m is in weil_ball D 0, that    *)
(*     of an idele of m is in theta_weil_units (k,m) P, that of an adele of  *)
(*     k has absolute value <= 1 (= 1 for an idele), and the component of a  *)
(*     matrix of GL2 of the adeles of k has entries of absolute value <= 1.  *)
(*                                                                           *)
(* Further theorems (prefix TPLC_).                                          *)
(*   General lemmas (the first four sections; no theta notion; k:A ring,     *)
(*   l:B ring, h : k -> l as in FLT/semilocal_ideles.ml):                    *)
(*   TPLC_PRIME_FIBRE_OVER, TPLC_FINITE_PRIMES_BELOW  a prime of l over p is *)
(*     nonzero and contracts to p; the primes of k under the primes of a     *)
(*     finite set are finitely many.                                         *)
(*   TPLC_FINITE_RAMIFIED_INDEX  FINITE_RAMIFIED with ramification indices.  *)
(*   TPLC_RING_HOMOMORPHISM_ADELE_COMPONENT, TPLC_GL_COMPONENT, _MUL, _1,    *)
(*   _INV  y |-> SND y P is a ring homomorphism from the adeles of k to KP;  *)
(*     the matrices at P of matrices of GL_N of the adeles.                  *)
(*   TPLC_GL_EMBEDDING_COMPONENTS  the matrix at Q of finite_gl_embedding k  *)
(*     (local_gl_embedding O_k P g) is g for Q = P and 1 otherwise.          *)
(*   TPLC_SEMILOCAL_IDELE_COMPONENT, _IN_CARRIER, _CLAUSES, _INV,            *)
(*   TPLC_RING_HOMOMORPHISM_SEMILOCAL_IDELE  semilocal_idele (k,l) h p is a  *)
(*     ring homomorphism from the adeles of l to the fibre.                  *)
(*   TPLC_IDELIC_NORM_COMPONENT, TPLC_SEMILOCAL_IDELE_ADELE_TRANSPORT,       *)
(*   TPLC_SEMILOCAL_IDELE_ADELE_MAP  the component at p of idelic_norm is    *)
(*     the product over the fibre of the local norms; the components over p  *)
(*     of a base change and of a principal adele (completion_fibre_map).     *)
(*   TPLC_FINITE_ADELE_INTEGRAL_COFINITE, TPLC_SEMILOCAL_IDELE_INTEGRAL_     *)
(*   COFINITE, TPLC_SEMILOCAL_IDELE_UNITS_COFINITE, TPLC_ADELE_ABS_LE_1_     *)
(*   COFINITE, TPLC_IDELE_ABS_EQ_1_COFINITE, TPLC_GL_ADELE_INTEGRAL_         *)
(*   COFINITE, TPLC_GL_COMPONENT_DET_COFINITE  integrality at almost all     *)
(*     primes.                                                               *)
(*   On the datum:                                                           *)
(*   TPLC_UNIFORMIZER, TPLC_MEASURE  the two selects are met (uniqueness of  *)
(*     w, without a carrier condition: WPLC_HECKE_UNIFORMIZER_UNIQUE of      *)
(*     FLT/weilplaces.ml).                                                   *)
(*   TPLC_UNIFORMIZER_IDELE_COMPONENT, TPLC_HECKE_GENERATOR_COMPONENTS  the  *)
(*     components of uniformizer_idele k P and of hecke_generator k P at     *)
(*     every nonzero prime Q (theta_weil_unif k P at Q = P).                 *)
(*   TPLC_GOOD_PRIME, TPLC_FINITE_NOT_GOOD, TPLC_FINITE_BAD,                 *)
(*   TPLC_NOT_BAD_PRIME  the parts of THETA_WEIL_GOOD_PRIMES; the last also  *)
(*     says that chi is unramified at the primes over P.                     *)
(*   TPLC_NORM_COMPONENT, TPLC_PAIR_COMPONENT, TPLC_PAIR_MUL_COMPONENT  the  *)
(*     norm clause; for (g,h) in theta_pairs (k,m) the components at P are   *)
(*     a matrix of GL2(KP) and a unit of FIB with det = norm (the arguments  *)
(*     of weil_pair); the components of theta_pair_mul are the products.     *)
(*   TPLC_PAIR_UNRAMIFIED_COFINITE  for (g,h) in theta_pairs (k,m), at       *)
(*     almost all P: P is good, the matrix at P is integral and the          *)
(*     component of h is in theta_weil_units (k,m) P.                        *)
(*   TPLC_FAM_EV_SUPPORT  for (par,fam) in theta_weil_space (k,m) and an     *)
(*     adele x of m, fam P is 1 at the component of x at almost all P (the   *)
(*     support of the product theta_weil_fam_ev).                            *)
(*                                                                           *)
(* Route. Every statement is the definition of the adele rings unfolded at   *)
(* one prime. The finite adeles are a restricted product (FINITE_ADELE_RING, *)
(* RING_UNIT_FINITE_ADELE_RING of FLT/adeles.ml), so evaluation at P is      *)
(* a ring homomorphism (ADELICGL2_RING_HOMOMORPHISM_EVAL of                  *)
(* FLT/adelicgl2.ml, RING_HOMOMORPHISM_SND) and the matrix statements        *)
(* are RING_MATRIX_MAP_MUL, RING_MATRIX_DET_MAP, RING_MATRIX_MAP_1,          *)
(* RING_MATRIX_MAP_INV of Library/matrix_groups.ml and                       *)
(* RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP of                                *)
(* FLT/adelic_strong_approx.ml. The fibre is a product ring over             *)
(* prime_fibre (COMPLETION_FIBRE_PRIME_FIBRE of                              *)
(* FLT/semilocal_ideles.ml), and a prime Q over P is nonzero and             *)
(* contracts to P (NUMBER_FIELD_ADIC_COMPLETION_EXTENSION of                 *)
(* FLT/adele_basechange.ml): this gives the clauses for semilocal_idele      *)
(* from ADELE_RING_SND_COMPONENTS of FLT/adelic_height.ml, the norm          *)
(* clause from the definition of finite_idelic_norm (adele_basechange.ml)    *)
(* and the norm formula of the fibre, and the transport clause from the      *)
(* definition of finite_adele_transport (FLT/adele_galois.ml).               *)
(* Integrality: a finite adele is integral, and a finite idele a unit, at    *)
(* all but finitely many primes of m by definition; the primes of k below    *)
(* finitely many primes of m are finitely many (the image under              *)
(* contraction); for k the absolute values are                               *)
(* ADIC_COMPLETION_ABS_FINITE_ADELE_LE_1, ADIC_COMPLETION_ABS_FINITE_ADELE   *)
(* (adelic_height.ml) and FINITE_ADELE_VALUATION_FINITE (adeles.ml). The     *)
(* datum: theta_weil_unif and theta_weil_measure are selects that            *)
(* WEIL_FIBRE_UNIFORMIZER and WEIL_FIBRE_HAAR_EXISTS meet, and               *)
(* WEIL_DATUM_COMPLETION_FIBRE at these two is the rest; w is unique         *)
(* (WPLC_HECKE_UNIFORMIZER_UNIQUE of FLT/weilplaces.ml) because              *)
(* the matrix at P of the embedded matrix is the matrix itself               *)
(* (LOCAL_GL_EMBEDDING_COMPONENT of adelicgl2.ml and the definition of       *)
(* finite_gl_embedding). Good primes: FINITE_RAMIFIED of                     *)
(* ANT/splitting_types.ml (unramified implies ramification index 1 at every  *)
(* prime above), WEIL_FIBRE_LEVEL_FINITE at p0 = theta_weil_unif k P,        *)
(* WEIL_FIBRE_UNRAMIFIED; bad primes: HECKE_CHARACTER_FINITELY_RAMIFIED of   *)
(* FLT/heckechar.ml (the primes below finitely many primes) and the          *)
(* last clause of WEIL_FIBRE_CHARACTER.                                      *)
(*                                                                           *)
(* The main theorems of FLT/weilfibre.ml and FLT/weilplaces.ml are           *)
(* used, and the lemma WPLC_HECKE_UNIFORMIZER_UNIQUE of weilplaces.ml.       *)
(*                                                                           *)
(* Loading: the three needs lines below; the file sets its numeral           *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 41 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let thetaplaces_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/weilfibre.ml";;
type_invention_error := false;;
needs "FLT/weilplaces.ml";;
type_invention_error := thetaplaces_saved_tie;;

let thetaplaces_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the primes of l over a prime of k, for number fields k,   *)
(* l and a homomorphism h : k -> l (as in FLT/semilocal_ideles.ml).          *)
(* ------------------------------------------------------------------------- *)

(* A prime of l over p is nonzero and contracts to p.                        *)

let TPLC_PRIME_FIBRE_OVER = prove
 (`!(k:A ring) (l:B ring) h p P.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        P IN prime_fibre (k,l) h p
        ==> prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
            IMAGE h p SUBSET P /\
            {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* The primes of k under the primes of a finite set are finitely many.       *)

let TPLC_FINITE_PRIMES_BELOW = prove
 (`!(k:A ring) (l:B ring) h s.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        FINITE {P | prime_ideal (ring_of_integers l) P /\
                    ~(P = {ring_0 l}) /\ P IN s}
        ==> FINITE {p | prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k}) /\
                        ?P. P IN prime_fibre (k,l) h p /\ P IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\P. {x | x IN ring_carrier(ring_of_integers k) /\
                    (h:A->B) x IN P})
          {P | prime_ideal (ring_of_integers l) P /\
               ~(P = {ring_0 l}) /\ P IN s}` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
  EXISTS_TAC `P:B->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    TPLC_PRIME_FIBRE_OVER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* FINITE_RAMIFIED (ANT/splitting_types.ml) with ramification indices.       *)

let TPLC_FINITE_RAMIFIED_INDEX = prove
 (`!(k:A ring) (l:B ring) h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> FINITE {p | prime_ideal (ring_of_integers k) p /\
                        ~(p = {ring_0 k}) /\
                        ~(!P. prime_ideal (ring_of_integers l) P /\
                              IMAGE h p SUBSET P
                              ==> ramification_index
                                   (ring_of_integers k,ring_of_integers l)
                                   h P = 1)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_RAMIFIED) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[unramified] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the component at a prime of an adele of k and of a        *)
(* matrix over the adeles of k.                                              *)
(* ------------------------------------------------------------------------- *)

let TPLC_RING_HOMOMORPHISM_ADELE_COMPONENT = prove
 (`!(k:A ring) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ring_homomorphism
             (adele_ring k,
              fraction_ring(adic_completion_ring (ring_of_integers k) P))
             (\a. SND a P)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\a:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). SND a (P:A->bool)) =
    (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x P) o SND`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  REWRITE_TAC[adele_ring] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `finite_adele_ring(ring_of_integers(k:A ring))` THEN
  REWRITE_TAC[RING_HOMOMORPHISM_SND] THEN
  MATCH_MP_TAC ADELICGL2_RING_HOMOMORPHISM_EVAL THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let TPLC_GL_COMPONENT = prove
 (`!(k:A ring) P
    (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N).
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_map (\a. SND a P) g IN
            group_carrier
             (general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P))) /\
            ring_matrix_det
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (ring_matrix_map (\a. SND a P) g) =
            SND(ring_matrix_det (adele_ring k) g) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`]
    TPLC_RING_HOMOMORPHISM_ADELE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `adele_ring(k:A ring)` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun th ->
      MP_TAC(ISPEC
       `g:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N`
       (MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MATRIX_DET_MAP) th))) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]]);;

let TPLC_GL_COMPONENT_MUL = prove
 (`!(k:A ring) P
    (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) g'.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        g' IN group_carrier(general_linear_group(adele_ring k))
        ==> ring_matrix_map (\a. SND a P)
              (ring_matrix_mul (adele_ring k) g g') =
            ring_matrix_mul
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (ring_matrix_map (\a. SND a P) g)
              (ring_matrix_map (\a. SND a P) g')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
  ASM_SIMP_TAC[TPLC_RING_HOMOMORPHISM_ADELE_COMPONENT] THEN
  ASM_MESON_TAC[IN_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: the components of an adele of l over a prime of k         *)
(* (semilocal_idele, defined for every adele).                               *)
(* ------------------------------------------------------------------------- *)

let TPLC_SEMILOCAL_IDELE_COMPONENT = prove
 (`!(k:A ring) (l:B ring) h p x P.
        P IN prime_fibre (k,l) h p
        ==> semilocal_idele (k,l) h p x P = SND x P`,
  SIMP_TAC[semilocal_idele; RESTRICTION]);;

let TPLC_SEMILOCAL_IDELE_IN_CARRIER = prove
 (`!(k:A ring) (l:B ring) h p x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        x IN ring_carrier(adele_ring l)
        ==> semilocal_idele (k,l) h p x IN
            ring_carrier(completion_fibre (k,l) h p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING; semilocal_idele;
              RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    TPLC_PRIME_FIBRE_OVER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC ADELE_RING_SND_IN_CARRIER THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let TPLC_SEMILOCAL_IDELE_CLAUSES = prove
 (`!(k:A ring) (l:B ring) h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> semilocal_idele (k,l) h p (ring_0(adele_ring l)) =
            ring_0(completion_fibre (k,l) h p) /\
            semilocal_idele (k,l) h p (ring_1(adele_ring l)) =
            ring_1(completion_fibre (k,l) h p) /\
            (!x. semilocal_idele (k,l) h p (ring_neg(adele_ring l) x) =
                 ring_neg(completion_fibre (k,l) h p)
                   (semilocal_idele (k,l) h p x)) /\
            (!x y. semilocal_idele (k,l) h p (ring_add(adele_ring l) x y) =
                   ring_add(completion_fibre (k,l) h p)
                     (semilocal_idele (k,l) h p x)
                     (semilocal_idele (k,l) h p y)) /\
            (!x y. semilocal_idele (k,l) h p (ring_sub(adele_ring l) x y) =
                   ring_sub(completion_fibre (k,l) h p)
                     (semilocal_idele (k,l) h p x)
                     (semilocal_idele (k,l) h p y)) /\
            (!x y. semilocal_idele (k,l) h p (ring_mul(adele_ring l) x y) =
                   ring_mul(completion_fibre (k,l) h p)
                     (semilocal_idele (k,l) h p x)
                     (semilocal_idele (k,l) h p y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h p
        ==> prime_ideal (ring_of_integers l) P /\
            ~(P = {ring_0(ring_of_integers l)})`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      TPLC_PRIME_FIBRE_OVER) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_sub; COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              semilocal_idele; RESTRICTION_EXTENSION] THEN
  ASM_SIMP_TAC[RESTRICTION; ADELE_RING_SND_COMPONENTS]);;

let TPLC_RING_HOMOMORPHISM_SEMILOCAL_IDELE = prove
 (`!(k:A ring) (l:B ring) h p.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ring_homomorphism
             (adele_ring l,completion_fibre (k,l) h p)
             (semilocal_idele (k,l) h p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TPLC_SEMILOCAL_IDELE_CLAUSES) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TPLC_SEMILOCAL_IDELE_IN_CARRIER THEN
  ASM_REWRITE_TAC[]);;

let TPLC_SEMILOCAL_IDELE_INV = prove
 (`!(k:A ring) (l:B ring) h p x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        ring_unit (adele_ring l) x
        ==> ring_unit (completion_fibre (k,l) h p)
                      (semilocal_idele (k,l) h p x) /\
            semilocal_idele (k,l) h p (ring_inv (adele_ring l) x) =
            ring_inv (completion_fibre (k,l) h p)
                     (semilocal_idele (k,l) h p x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    TPLC_RING_HOMOMORPHISM_SEMILOCAL_IDELE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `adele_ring(l:B ring)` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[]]);;

(* The component at p of the norm of an adele of l: the product of the       *)
(* local norms over the primes above p.                                      *)

let TPLC_IDELIC_NORM_COMPONENT = prove
 (`!(k:A ring) (l:B ring) h p x.
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> SND(idelic_norm (k,l) h x) p =
            ring_product
             (fraction_ring(adic_completion_ring (ring_of_integers k) p))
             (prime_fibre (k,l) h p)
             (\P. algebra_norm
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) p),
                    fraction_ring
                     (adic_completion_ring (ring_of_integers l) P))
                   (adic_completion_field_hom
                     (ring_of_integers k,ring_of_integers l) h p P)
                   (semilocal_idele (k,l) h p x P))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[idelic_norm; finite_idelic_norm; RESTRICTION; IN_ELIM_THM;
                  RING_OF_INTEGERS; prime_fibre] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  SIMP_TAC[semilocal_idele; prime_fibre; RESTRICTION]);;

(* The components over p of the base change of an adele of k, and of a       *)
(* principal adele of l.                                                     *)

let TPLC_SEMILOCAL_IDELE_ADELE_TRANSPORT = prove
 (`!(k:A ring) (l:B ring) h p z.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> semilocal_idele (k,l) h p (adele_transport (k,l) h z) =
            completion_fibre_hom (k,l) h p (SND z p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[semilocal_idele; adele_transport; completion_fibre_hom;
              prime_fibre; RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[finite_adele_transport; RESTRICTION; IN_ELIM_THM;
                  RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas: integrality at almost all primes.                         *)
(* ------------------------------------------------------------------------- *)

let TPLC_FINITE_ADELE_INTEGRAL_COFINITE = prove
 (`!(r:A ring) x.
        x IN ring_carrier(finite_adele_ring r)
        ==> FINITE {P | prime_ideal r P /\ ~(P = {ring_0 r}) /\
                        ~(x P IN
                          IMAGE (ring_fractionate (adic_completion_ring r P)
                                  {a | ring_regular
                                        (adic_completion_ring r P) a})
                                (ring_carrier(adic_completion_ring r P)))}`,
  SIMP_TAC[FINITE_ADELE_RING; IN_ELIM_THM]);;

let TPLC_SEMILOCAL_IDELE_INTEGRAL_COFINITE = prove
 (`!(k:A ring) (l:B ring) h x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        x IN ring_carrier(adele_ring l)
        ==> FINITE
             {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  ~(semilocal_idele (k,l) h p x IN
                    cartesian_product (prime_fibre (k,l) h p)
                     (\P. IMAGE (ring_fractionate
                                  (adic_completion_ring
                                    (ring_of_integers l) P)
                                  {a | ring_regular
                                        (adic_completion_ring
                                          (ring_of_integers l) P) a})
                                (ring_carrier
                                  (adic_completion_ring
                                    (ring_of_integers l) P))))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `{P | ~(SND (x:((B->complex)->complex)#
                   ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) P IN
            IMAGE (ring_fractionate
                    (adic_completion_ring (ring_of_integers(l:B ring)) P)
                    {a | ring_regular
                          (adic_completion_ring (ring_of_integers l) P) a})
                  (ring_carrier
                    (adic_completion_ring (ring_of_integers l) P)))}`]
   TPLC_FINITE_PRIMES_BELOW) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`ring_of_integers(l:B ring)`;
      `SND (x:((B->complex)->complex)#
              ((B->bool)->(num->B->bool)#(num->B->bool)->bool))`]
     TPLC_FINITE_ADELE_INTEGRAL_COFINITE) THEN
    ASM_SIMP_TAC[ADELE_RING_CARRIER_SND; RING_OF_INTEGERS];
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[IN_ELIM_THM; semilocal_idele;
                RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
    MESON_TAC[]]);;

let TPLC_SEMILOCAL_IDELE_UNITS_COFINITE = prove
 (`!(k:A ring) (l:B ring) h x.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        ring_unit (adele_ring l) x
        ==> FINITE
             {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  ~(semilocal_idele (k,l) h p x IN
                    semilocal_integral_units (k,l) h p)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `{P | ~ring_unit
            (subring_generated
              (fraction_ring
                (adic_completion_ring (ring_of_integers(l:B ring)) P))
              (IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) P)
                       {a | ring_regular
                             (adic_completion_ring
                               (ring_of_integers l) P) a})
                     (ring_carrier
                       (adic_completion_ring (ring_of_integers l) P))))
            (SND (x:((B->complex)->complex)#
                    ((B->bool)->(num->B->bool)#(num->B->bool)->bool)) P)}`]
   TPLC_FINITE_PRIMES_BELOW) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
    REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; RING_OF_INTEGERS] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[semilocal_integral_units; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
    `x:((B->complex)->complex)#
       ((B->bool)->(num->B->bool)#(num->B->bool)->bool)`]
   TPLC_SEMILOCAL_IDELE_IN_CARRIER) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_TAC THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `P:B->bool` THEN
  ASM_CASES_TAC `(P:B->bool) IN prime_fibre (k:A ring,l:B ring) h p` THEN
  ASM_SIMP_TAC[TPLC_SEMILOCAL_IDELE_COMPONENT]);;

let TPLC_ADELE_ABS_LE_1_COFINITE = prove
 (`!(k:A ring) y.
        number_field k /\ y IN ring_carrier(adele_ring k)
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~(adic_completion_abs (ring_of_integers k) P
                            (SND y P) <= &1)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`;
    `SND (y:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   TPLC_FINITE_ADELE_INTEGRAL_COFINITE) THEN
  ASM_SIMP_TAC[ADELE_RING_CARRIER_SND; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC ADIC_COMPLETION_ABS_FINITE_ADELE_LE_1 THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; ETA_AX;
               ADELE_RING_CARRIER_SND; NUMBER_FIELD_PRIME_IDEAL_NORM_NZ]);;

let TPLC_IDELE_ABS_EQ_1_COFINITE = prove
 (`!(k:A ring) y.
        number_field k /\ ring_unit (adele_ring k) y
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~(adic_completion_abs (ring_of_integers k) P
                            (SND y P) = &1)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`;
    `SND (y:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   FINITE_ADELE_VALUATION_FINITE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; ADELE_RING_UNIT_SND;
               RING_OF_INTEGERS] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers(k:A ring)`; `P:A->bool`;
    `SND (y:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))`]
   ADIC_COMPLETION_ABS_FINITE_ADELE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; ADELE_RING_UNIT_SND;
                 RING_OF_INTEGERS; ETA_AX];
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_NEG_0; REAL_ZPOW_0]]);;

let TPLC_GL_ADELE_INTEGRAL_COFINITE = prove
 (`!(k:A ring)
    (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
        number_field k /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                                ==> adic_completion_abs
                                      (ring_of_integers k) P
                                      ((ring_matrix_map (\a. SND a P) g)$i$j)
                                    <= &1)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MP_TAC(ISPECL [`k:A ring`; t] TPLC_ADELE_ABS_LE_1_COFINITE))
   [`(g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$1`;
    `(g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$1$2`;
    `(g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$1`;
    `(g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)$2$2`] THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; FORALL_1_2_2] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  GEN_TAC THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The uniformizer theta_weil_unif k P and the measure theta_weil_measure    *)
(* (k,m) P: the selects are met.                                             *)
(* ------------------------------------------------------------------------- *)

let TPLC_UNIFORMIZER = prove
 (`!(k:A ring) P.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> theta_weil_unif k P IN
            ring_carrier
              (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
            finite_gl_embedding k
              (local_gl_embedding (ring_of_integers k) P
                 (ring_mat2 (theta_weil_unif k P)
                    (ring_0(fraction_ring
                              (adic_completion_ring (ring_of_integers k) P)))
                    (ring_0(fraction_ring
                              (adic_completion_ring (ring_of_integers k) P)))
                    (ring_1(fraction_ring
                              (adic_completion_ring
                                 (ring_of_integers k) P))))) =
            hecke_generator k P /\
            adic_completion_abs (ring_of_integers k) P (theta_weil_unif k P) =
            inv(&(ideal_norm (ring_of_integers k) P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC o
             MATCH_MP WEIL_FIBRE_UNIFORMIZER) THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[theta_weil_unif] THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM MATCH_ACCEPT_TAC]);;

let TPLC_MEASURE = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> haar_measure
              (ring_additive_group(completion_fibre (k,m) I P))
              (product_topology (prime_fibre (k,m) I P)
                 (\Q. adic_completion_field_topology
                        (ring_of_integers m) Q))
              (theta_weil_measure (k,m) P) /\
            weil_selfdual (theta_weil_local (k,m) P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`] TPLC_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `theta_weil_unif (k:A ring) P`]
   WEIL_FIBRE_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  REWRITE_TAC[GSYM theta_weil_measure; GSYM theta_weil_local]);;

(* ------------------------------------------------------------------------- *)
(* The Weil datum at a prime.                                                *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_LOCAL_DATUM = prove
 (`!(k:A ring) (m:A ring) P.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
     ==> theta_weil_unif k P IN
         ring_carrier
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
         finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P
              (ring_mat2 (theta_weil_unif k P)
                 (ring_0 (fraction_ring
                            (adic_completion_ring (ring_of_integers k) P)))
                 (ring_0 (fraction_ring
                            (adic_completion_ring (ring_of_integers k) P)))
                 (ring_1 (fraction_ring
                            (adic_completion_ring
                               (ring_of_integers k) P))))) =
         hecke_generator k P /\
         (!w. w IN ring_carrier
                     (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P)) /\
              finite_gl_embedding k
                (local_gl_embedding (ring_of_integers k) P
                   (ring_mat2 (w)
                      (ring_0 (fraction_ring
                                 (adic_completion_ring
                                    (ring_of_integers k) P)))
                      (ring_0 (fraction_ring
                                 (adic_completion_ring
                                    (ring_of_integers k) P)))
                      (ring_1 (fraction_ring
                                 (adic_completion_ring
                                    (ring_of_integers k) P))))) =
              hecke_generator k P
              ==> w = theta_weil_unif k P) /\
         adic_completion_abs (ring_of_integers k) P (theta_weil_unif k P) =
         inv(&(ideal_norm (ring_of_integers k) P)) /\
         weil_datum (theta_weil_local (k,m) P)
           (additive_character_level
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               adic_completion_abs (ring_of_integers k) P,
               theta_weil_unif k P)
              (standard_local_character k P))
           (product_topology (prime_fibre (k,m) I P)
              (\Q. adic_completion_field_topology
                     (ring_of_integers m) Q)) /\
         weil_selfdual (theta_weil_local (k,m) P) /\
         &0 <= additive_character_level
                 (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P),
                  adic_completion_abs (ring_of_integers k) P,
                  theta_weil_unif k P)
                 (standard_local_character k P) /\
         weil_ball (theta_weil_local (k,m) P) (&0) =
         cartesian_product (prime_fibre (k,m) I P)
           (\Q. IMAGE (ring_fractionate
                         (adic_completion_ring (ring_of_integers m) Q)
                         {a | ring_regular
                                (adic_completion_ring
                                   (ring_of_integers m) Q) a})
                      (ring_carrier
                         (adic_completion_ring (ring_of_integers m) Q))) /\
         theta_weil_units (k,m) P = semilocal_integral_units (k,m) I P /\
         (!x. x IN ring_carrier (completion_fibre (k,m) I P)
              ==> algebra_norm
                    (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P),
                     completion_fibre (k,m) I P)
                    (completion_fibre_hom (k,m) I P) x =
                  ring_product
                    (fraction_ring
                       (adic_completion_ring (ring_of_integers k) P))
                    (prime_fibre (k,m) I P)
                    (\Q. algebra_norm
                           (fraction_ring
                              (adic_completion_ring
                                 (ring_of_integers k) P),
                            fraction_ring
                              (adic_completion_ring
                                 (ring_of_integers m) Q))
                           (adic_completion_field_hom
                              (ring_of_integers k,ring_of_integers m)
                              I P Q)
                           (x Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`] TPLC_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`] TPLC_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `theta_weil_unif (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`]
   WEIL_DATUM_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local; GSYM theta_weil_units] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC WPLC_HECKE_UNIFORMIZER_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `P:A->bool`] THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The good primes and the bad primes.                                       *)
(* ------------------------------------------------------------------------- *)

let TPLC_GOOD_PRIME = prove
 (`!(k:A ring) (m:A ring) P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ P IN theta_weil_good (k,m)
        ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            weil_datum (theta_weil_local (k,m) P) (&0)
              (product_topology (prime_fibre (k,m) I P)
                 (\Q. adic_completion_field_topology
                        (ring_of_integers m) Q)) /\
            weil_dual (theta_weil_local (k,m) P)
              (weil_ball (theta_weil_local (k,m) P) (&0)) =
            weil_ball (theta_weil_local (k,m) P) (&0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_good; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`; `theta_weil_unif (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`]
   WEIL_FIBRE_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[GSYM theta_weil_local]);;

let TPLC_FINITE_NOT_GOOD = prove
 (`!(k:A ring) (m:A ring).
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~(P IN theta_weil_good (k,m))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` WEIL_FIBRE_LEVEL_FINITE) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`]
    TPLC_FINITE_RAMIFIED_INDEX) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; theta_weil_good] THEN
  X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers(k:A ring)) P` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `P = {ring_0(k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN MATCH_MP_TAC MONO_OR THEN
  REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `theta_weil_unif (k:A ring) P` THEN
  MP_TAC(SPECL [`k:A ring`; `P:A->bool`] TPLC_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TPLC_FINITE_BAD = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ hecke_character m chi
        ==> FINITE (theta_weil_bad (k,m) chi)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`;
    `{Q:A->bool | ~hecke_unramified_at (m:A ring) chi Q}`]
   TPLC_FINITE_PRIMES_BELOW) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HECKE_CHARACTER_FINITELY_RAMIFIED THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `hecke_character (m:A ring)
        (chi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)` THEN
    SIMP_TAC[hecke_character];
    ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] TPLC_FINITE_NOT_GOOD) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; theta_weil_bad; prime_fibre] THEN
  SMT_TAC[]);;

let TPLC_NOT_BAD_PRIME = prove
 (`!(k:A ring) (m:A ring) chi P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ hecke_character m chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN theta_weil_bad (k,m) chi)
        ==> P IN theta_weil_good (k,m) /\
            (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                 ==> hecke_unramified_at m chi Q) /\
            (!x. x IN theta_weil_units (k,m) P
                 ==> semilocal_character (k,m) I chi P x = Cx(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_bad; IN_ELIM_THM] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `P:A->bool`; `theta_weil_unif (k:A ring) P`;
    `theta_weil_measure (k:A ring,m:A ring) P`]
   WEIL_FIBRE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let THETA_WEIL_GOOD_PRIMES = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\ ~(P IN theta_weil_good (k,m))} /\
         (!P. P IN theta_weil_good (k,m)
              ==> prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\
                  weil_datum (theta_weil_local (k,m) P) (&0)
                    (product_topology (prime_fibre (k,m) I P)
                       (\Q. adic_completion_field_topology
                              (ring_of_integers m) Q)) /\
                  weil_dual (theta_weil_local (k,m) P)
                    (weil_ball (theta_weil_local (k,m) P) (&0)) =
                  weil_ball (theta_weil_local (k,m) P) (&0)) /\
         (!chi. hecke_character m chi
                ==> FINITE (theta_weil_bad (k,m) chi) /\
                    (!P. P IN theta_weil_bad (k,m) chi
                         ==> prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k})) /\
                    (!P. prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k}) /\
                         ~(P IN theta_weil_bad (k,m) chi)
                         ==> P IN theta_weil_good (k,m) /\
                             !x. x IN theta_weil_units (k,m) P
                                 ==> semilocal_character (k,m) I chi P x =
                                     Cx(&1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TPLC_FINITE_NOT_GOOD THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TPLC_GOOD_PRIME THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TPLC_FINITE_BAD THEN ASM_REWRITE_TAC[];
      SIMP_TAC[theta_weil_bad; IN_ELIM_THM];
      GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`k:A ring`; `m:A ring`;
        `chi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `P:A->bool`] TPLC_NOT_BAD_PRIME) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The components at a prime of adeles, matrices and pairs.                  *)
(* ------------------------------------------------------------------------- *)

let TPLC_NORM_COMPONENT = prove
 (`!(k:A ring) (m:A ring) P x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        x IN ring_carrier(adele_ring m)
        ==> semilocal_idele (k,m) I P x IN
            ring_carrier(completion_fibre (k,m) I P) /\
            SND(idelic_norm (k,m) I x) P =
            algebra_norm
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               completion_fibre (k,m) I P)
              (completion_fibre_hom (k,m) I P)
              (semilocal_idele (k,m) I P x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TPLC_SEMILOCAL_IDELE_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
    THETA_WEIL_LOCAL_DATUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `semilocal_idele (k:A ring,m:A ring) I P x` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC TPLC_IDELIC_NORM_COMPONENT THEN ASM_REWRITE_TAC[]);;

let THETA_WEIL_COMPONENTS_FINITE = prove
 (`!(k:A ring) (m:A ring) P.
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2 /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
     ==> (!(g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> ring_matrix_map (\a. SND a P) (g) IN
                group_carrier
                 (general_linear_group
                   (fraction_ring
                     (adic_completion_ring (ring_of_integers k) P))) /\
                ring_matrix_det
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P))
                  (ring_matrix_map (\a. SND a P) (g)) =
                SND(ring_matrix_det (adele_ring k) g) P) /\
         (!(g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) g'.
            g IN group_carrier(general_linear_group(adele_ring k)) /\
            g' IN group_carrier(general_linear_group(adele_ring k))
            ==> ring_matrix_map (\a. SND a P)
                  (ring_matrix_mul (adele_ring k) g g') =
                ring_matrix_mul
                  (fraction_ring
                    (adic_completion_ring (ring_of_integers k) P))
                  (ring_matrix_map (\a. SND a P) (g))
                  (ring_matrix_map (\a. SND a P) (g'))) /\
         (!x. x IN ring_carrier (adele_ring m)
              ==> semilocal_idele (k,m) I P (x) IN
                  ring_carrier (completion_fibre (k,m) I P) /\
                  SND(idelic_norm (k,m) I x) P =
                  algebra_norm
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P),
                     completion_fibre (k,m) I P)
                    (completion_fibre_hom (k,m) I P)
                    (semilocal_idele (k,m) I P (x))) /\
         (!x y. x IN ring_carrier (adele_ring m) /\
                y IN ring_carrier (adele_ring m)
                ==> semilocal_idele (k,m) I P (ring_mul (adele_ring m) x y) =
                    ring_mul (completion_fibre (k,m) I P)
                      (semilocal_idele (k,m) I P (x))
                      (semilocal_idele (k,m) I P (y)) /\
                    semilocal_idele (k,m) I P (ring_add (adele_ring m) x y) =
                    ring_add (completion_fibre (k,m) I P)
                      (semilocal_idele (k,m) I P (x))
                      (semilocal_idele (k,m) I P (y))) /\
         semilocal_idele (k,m) I P (ring_1 (adele_ring m)) =
         ring_1 (completion_fibre (k,m) I P) /\
         (!h. ring_unit (adele_ring m) h
              ==> ring_unit (completion_fibre (k,m) I P)
                    (semilocal_idele (k,m) I P (h)) /\
                  semilocal_idele (k,m) I P (ring_inv (adele_ring m) h) =
                  ring_inv (completion_fibre (k,m) I P)
                    (semilocal_idele (k,m) I P (h))) /\
         (!y. y IN ring_carrier (adele_ring k)
              ==> SND y P IN
                  ring_carrier
                    (fraction_ring
                      (adic_completion_ring (ring_of_integers k) P))) /\
         (!y z. y IN ring_carrier (adele_ring k) /\
                z IN ring_carrier (adele_ring k)
                ==> SND(ring_mul (adele_ring k) y z) P =
                    ring_mul
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))
                      (SND y P) (SND z P) /\
                    SND(ring_add (adele_ring k) y z) P =
                    ring_add
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))
                      (SND y P) (SND z P) /\
                    SND(ring_sub (adele_ring k) y z) P =
                    ring_sub
                      (fraction_ring
                        (adic_completion_ring (ring_of_integers k) P))
                      (SND y P) (SND z P)) /\
         SND(ring_0 (adele_ring k)) P =
         ring_0 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P)) /\
         SND(ring_1 (adele_ring k)) P =
         ring_1 (fraction_ring
                  (adic_completion_ring (ring_of_integers k) P)) /\
         (!y. ring_unit (adele_ring k) y
              ==> ~(SND y P =
                    ring_0 (fraction_ring
                             (adic_completion_ring
                               (ring_of_integers k) P)))) /\
         (!z. z IN ring_carrier (adele_ring k)
              ==> semilocal_idele (k,m) I P (adele_transport (k,m) I z) =
                  completion_fibre_hom (k,m) I P (SND z P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    TPLC_SEMILOCAL_IDELE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers(k:A ring)) P /\
    ~(P = {ring_0(ring_of_integers k)})`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TPLC_GL_COMPONENT THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC TPLC_GL_COMPONENT_MUL THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TPLC_NORM_COMPONENT THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TPLC_SEMILOCAL_IDELE_INV THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ADELE_RING_SND_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS];
    ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS];
    ASM_SIMP_TAC[ADELE_RING_SND_COMPONENTS];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC IDELE_SND_COMPONENT_NONZERO THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC TPLC_SEMILOCAL_IDELE_ADELE_TRANSPORT THEN
    ASM_REWRITE_TAC[]]);;

(* The components at P of a pair (g,h) of theta_pairs (k,m): a matrix of     *)
(* GL2 of the completion and a unit of the fibre with det = norm (the        *)
(* arguments of weil_pair in theta_weil_act_at).                             *)

let TPLC_PAIR_COMPONENT = prove
 (`!(k:A ring) (m:A ring) P
    (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) h.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        (g,h) IN theta_pairs (k,m)
        ==> ring_matrix_map (\a. SND a P) g IN
            group_carrier
             (general_linear_group
               (fraction_ring
                 (adic_completion_ring (ring_of_integers k) P))) /\
            ring_unit (completion_fibre (k,m) I P)
              (semilocal_idele (k,m) I P h) /\
            ring_matrix_det
              (fraction_ring(adic_completion_ring (ring_of_integers k) P))
              (ring_matrix_map (\a. SND a P) g) =
            algebra_norm
              (fraction_ring(adic_completion_ring (ring_of_integers k) P),
               completion_fibre (k,m) I P)
              (completion_fibre_hom (k,m) I P)
              (semilocal_idele (k,m) I P h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_pairs; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   TPLC_GL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
    `h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TPLC_NORM_COMPONENT) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
    `h:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
   TPLC_SEMILOCAL_IDELE_INV) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integrality of the components at almost all primes.                       *)
(* ------------------------------------------------------------------------- *)

let THETA_WEIL_COMPONENTS_INTEGRAL = prove
 (`!(k:A ring) (m:A ring).
     number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
     extension_degree (k,m) I = 2
     ==> (!x. x IN ring_carrier (adele_ring m)
              ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ~(semilocal_idele (k,m) I P (x) IN
                                weil_ball (theta_weil_local (k,m) P)
                                  (&0))}) /\
         (!h. ring_unit (adele_ring m) h
              ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ~(semilocal_idele (k,m) I P (h) IN
                                theta_weil_units (k,m) P)}) /\
         (!y. y IN ring_carrier (adele_ring k)
              ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ~(adic_completion_abs (ring_of_integers k) P
                                  (SND y P) <= &1)}) /\
         (!y. ring_unit (adele_ring k) y
              ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\
                              ~(adic_completion_abs (ring_of_integers k) P
                                  (SND y P) = &1)}) /\
         (!(g:(((A->complex)->complex)#
               ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2).
            g IN group_carrier(general_linear_group(adele_ring k))
            ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k}) /\
                            ~(!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                                    ==> adic_completion_abs
                                          (ring_of_integers k) P
                                          ((ring_matrix_map (\a. SND a P)
                                              (g))$i$j) <= &1)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC
     `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     TPLC_SEMILOCAL_IDELE_INTEGRAL_COFINITE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC
     `h:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`;
      `h:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     TPLC_SEMILOCAL_IDELE_UNITS_COFINITE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
    GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `m:A ring`; `P:A->bool`]
      THETA_WEIL_LOCAL_DATUM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC TPLC_ADELE_ABS_LE_1_COFINITE THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC TPLC_IDELE_ABS_EQ_1_COFINITE THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC TPLC_GL_ADELE_INTEGRAL_COFINITE THEN ASM_REWRITE_TAC[]]);;

(* The values of a family of the space S at the components of an adele       *)
(* are 1 at almost all primes (the support of theta_weil_fam_ev).            *)

let TPLC_FAM_EV_SUPPORT = prove
 (`!(k:A ring) (m:A ring) par fam x.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        (par,fam) IN theta_weil_space (k,m) /\
        x IN ring_carrier (adele_ring m)
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\
                        ~(fam P (semilocal_idele (k,m) I P x) = Cx(&1))}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_weil_space; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `m:A ring`] THETA_WEIL_COMPONENTS_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` o
    CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `FINITE {P | prime_ideal (ring_of_integers(k:A ring)) P /\
                ~(P = {ring_0 k}) /\
                ~((fam:(A->bool)->
                       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                       ->complex) P = theta_weil_ind (k,m:A ring) P)}` THEN
  REWRITE_TAC[IMP_IMP; GSYM FINITE_UNION] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC `prime_ideal (ring_of_integers(k:A ring)) P` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `P = {ring_0(k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `(fam:(A->bool)->
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) P =
    theta_weil_ind (k,m:A ring) P` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[theta_weil_ind] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := thetaplaces_saved_interface;;
