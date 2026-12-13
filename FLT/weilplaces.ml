(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the          *)
(* completion fibre of a quadratic extension m / k of number fields at the   *)
(* single primes P of k, as the concrete theta kernel datum applies the      *)
(* Weil representation of FLT/weildatum.ml to it.                            *)
(*                                                                           *)
(* Setting: k and m number fields on one type, m of degree 2 over k (the     *)
(* inclusion is I), P a nonzero prime of O_k, KP the completion of k at P,   *)
(* FIB = completion_fibre (k,m) I P the product of the completions MQ of m   *)
(* at the primes Q over P, FHOM = completion_fibre_hom the map of KP into    *)
(* it, NVP = adic_completion_abs (ring_of_integers k) P the normalized       *)
(* absolute value, PSIP = standard_local_character k P, p0 an element of KP  *)
(* with NVP p0 = 1 / N(P), and DF = (KP,FIB,FHOM,NVP,p0,PSIP,mu) the datum   *)
(* of the fibre for a measure mu.                                            *)
(*                                                                           *)
(* The statements:                                                           *)
(* WEIL_FIBRE_SPLIT                                                          *)
(*     Two primes P1, P2 over P: the element "1 at P1, 0 at P2" of FIB is an *)
(*     idempotent other than 0 and 1, its complement is "1 at P2, 0 at P1",  *)
(*     and FHOM w * e + (1 - e) is the component at P of the idele           *)
(*     theta_local_idele (k,m) P P1 w of FLT/thetadatum.ml (likewise         *)
(*     for P2).                                                              *)
(* WEIL_FIBRE_INERT                                                          *)
(*     One prime over P: the norm of FIB over KP vanishes only at 0.         *)
(* WEIL_FIBRE_UNIFORMIZER                                                    *)
(*     Some w in KP has diag(w,1), embedded at P, equal to                   *)
(*     hecke_generator k P, and every such w has NVP w = 1 / N(P).           *)
(* WEIL_FIBRE_REPS                                                           *)
(*     A set c of representatives of O_k modulo P is finite, maps            *)
(*     injectively into KP, and its image is a set of representatives of the *)
(*     integers of KP modulo the maximal ideal.                              *)
(* WEIL_FIBRE_HAAR_EXISTS                                                    *)
(*     Some Haar measure mu of FIB (for the product topology) is self-dual:  *)
(*     weil_selfdual DF.                                                     *)
(* WEIL_FIBRE_UNRAMIFIED                                                     *)
(*     If PSIP has level 0 and every prime over P has ramification index 1,  *)
(*     the integers weil_ball DF 0 of FIB are their own dual for PSIP o B.   *)
(* WEIL_FIBRE_CHARACTER                                                      *)
(*     For a Hecke character chi of m the function                           *)
(*     semilocal_character (k,m) I chi P is multiplicative and nowhere 0 on  *)
(*     semilocal_integral_units (k,m) I P, it is 1 on the units congruent to *)
(*     1 modulo some ball weil_ball DF c, c >= 1, and 1 on all of them if    *)
(*     chi is unramified at the primes over P.                               *)
(* WEIL_FIBRE_LEVEL_FINITE                                                   *)
(*     Only finitely many P have a standard character of level other than 0. *)
(*                                                                           *)
(* Routes. The fibre has at most [m:k] primes (the fundamental identity,     *)
(* NUMBER_FIELD_FUNDAMENTAL_IDENTITY of ANT/relative_degree.ml), so two      *)
(* different primes over P are all of them, and the split statement is a     *)
(* computation in the product ring. Norm and trace of the fibre are the      *)
(* product and the sum of the local ones (WFIB_FIBRE_NORM_TRACE of           *)
(* FLT/weilfibre.ml); a norm of a field extension vanishes only at 0         *)
(* (ALGEBRA_NORM_EQ_0_FREE_BASIS of Library/ring_det.ml). The                *)
(* uniformizer is the image of the element of valuation 1 chosen in          *)
(* hecke_generator (FLT/adelicgl2.ml); the embedding of GL2(KP) is           *)
(* injective by its components. The representatives: the absolute value is   *)
(* N(P) to the power minus the valuation (WPLC_ADIC_ABS_ZPOW), the integers  *)
(* of KP are the elements of absolute value at most 1 (DVR_DEDEKIND_         *)
(* VALUATION_IDEAL_POW of FLT/adeles.ml), and every integer of KP is         *)
(* congruent to an integer of k (DEDEKIND_ADIC_COMPLETION_APPROX of          *)
(* FLT/localfield.ml). A Haar measure of a field with a nonarchimedean       *)
(* absolute value, compact balls and a second countable topology comes from  *)
(* HAAR_MEASURE_INDEX_CONTENT of FLT/haarconstruct.ml with the balls of      *)
(* radius 2^-n; the completions have one (WFIB_COMPLETION_HAAR_EXISTS of     *)
(* FLT/weilfibre.ml), the fibre gets one by HAAR_MEASURE_PRODUCT_GROUP,      *)
(* and WEIL_SELFDUAL_EXISTS rescales it. The balls, the polar form and the   *)
(* duals of weildatum.ml do not depend on the measure                        *)
(* (WPLC_WEIL_MEASURE_FREE), so the statements with an arbitrary mu follow   *)
(* from the datum of weilfibre.ml at this measure. The unramified case: the  *)
(* polar form is B(x,y) = Tr(x y') with y' = FHOM(Tr y) - y (from            *)
(* WEIL_NORM_TRACE and WEIL_POLAR_BILINEAR), PSIP of the trace of the fibre  *)
(* is the product over Q of the standard characters of the MQ                *)
(* (STANDARD_LOCAL_CHARACTER_TRACE of FLT/tatelocal_psitrace.ml), these      *)
(* have level 0                                                              *)
(* (ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_UNRAMIFIED, same file) *)
(* and so the integers of MQ as dual (ADIC_COMPLETION_LEVEL_ZERO_ANNIHILATOR *)
(* of FLT/adelicfourier.ml); y' is integral exactly when y is. The           *)
(* character: a Hecke character admits a modulus                             *)
(* (HECKE_CHARACTER_EXISTS_ADMITS_MODULUS, HECKE_ADMITS_MODULUS_LOCAL of     *)
(* FLT/heckechar.ml), and an element of weil_ball DF c is FHOM(p0^c)         *)
(* times an integer of the fibre (WEIL_BALL_LATTICE), so its components lie  *)
(* in the c-th powers of the maximal ideals. The levels: the level is 0 over *)
(* the rational field                                                        *)
(* (ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_RATIONAL of            *)
(* FLT/tatelocal_level.ml), a homomorphism of rational_field into k          *)
(* exists (PRIME_SUBFIELD_HOMOMORPHISM_EXISTS of Library/fieldtheory.ml),    *)
(* and the level does not change at the primes unramified over it, all but   *)
(* finitely many (FINITE_RAMIFIED of ANT/splitting_types.ml).                *)
(*                                                                           *)
(* WEIL_FIBRE_HAAR_EXISTS, WEIL_FIBRE_UNRAMIFIED and WEIL_FIBRE_CHARACTER    *)
(* use WEIL_DATUM_COMPLETION_FIBRE of FLT/weilfibre.ml and theorems of       *)
(* FLT/weillattice.ml; WFIB_FIBRE_NORM_TRACE and                             *)
(* WFIB_COMPLETION_HAAR_EXISTS of weilfibre.ml are used as well.             *)
(*                                                                           *)
(* Loading: the thirteen needs lines below in this order (big chains         *)
(* first). The file sets its numeral priorities and restores the interface   *)
(* at its end.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 46 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back.                         *)
(* ------------------------------------------------------------------------- *)

let weilplaces_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetadatum.ml";;
type_invention_error := false;;
needs "FLT/weildatum.ml";;
type_invention_error := false;;
needs "FLT/infinite_adele_mixed.ml";;
type_invention_error := false;;
needs "FLT/semilocal_ideles.ml";;
type_invention_error := false;;
needs "FLT/adelic_height.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_conductor.ml";;
type_invention_error := false;;
needs "FLT/adelicschwartz.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_gauss.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_zetaone.ml";;
type_invention_error := false;;
needs "FLT/tatelocal_psitrace.ml";;
type_invention_error := false;;
needs "FLT/haarconstruct.ml";;
type_invention_error := false;;
needs "FLT/weillattice.ml";;
type_invention_error := false;;
needs "FLT/weilfibre.ml";;
needs "Multivariate/complex_ring_lemmas.ml";;
type_invention_error := weilplaces_saved_tie;;

let weilplaces_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

let WPLC_EXPAND_TAC s =
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(rhs(concl th)) &&
    fst(dest_var(rhs(concl th))) = s)) THEN
  BETA_TAC;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The value of a character at a finite sum (from the theorem of             *)
(* Multivariate/complex_ring.ml); a unit of the image of a ring in a larger  *)
(* ring is the image of a unit (the pointwise form of                        *)
(* RING_MONOMORPHISM_UNITS_IMAGE of Library/ring_groups.ml); a set of        *)
(* representatives modulo an ideal of finite index is finite (from the       *)
(* theorem on representatives of Library/ringtheory.ml).                     *)
(* ------------------------------------------------------------------------- *)

let WPLC_CHARACTER_RING_SUM = prove
 (`!(r:A ring) (psi:A->complex).
        psi(ring_0 r) = Cx(&1) /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> psi(ring_add r x y) = psi x * psi y)
        ==> !(s:K->bool).
                FINITE s
                ==> !f. (!i. i IN s ==> f i IN ring_carrier r)
                        ==> psi(ring_sum r s f) = cproduct s (\i. psi(f i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `psi:A->complex`]
    ADDITIVE_CHARACTER_RING_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPECL [`f:K->A`; `s:K->bool`]) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let WPLC_RING_UNIT_SUBRING_IMAGE = prove
 (`!(r:A ring) (k:B ring) (h:A->B) x.
        ring_monomorphism (r,k) h /\
        ring_unit (subring_generated k (IMAGE h (ring_carrier r))) x
        ==> ?u. ring_unit r u /\ h u = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP RING_MONOMORPHISM_UNITS_IMAGE) MP_TAC) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let WPLC_RESIDUE_REPRESENTATIVES_FINITE = prove
 (`!(r:A ring) j c.
        ring_ideal r j /\ FINITE(ring_carrier(quotient_ring r j)) /\
        c SUBSET ring_carrier r /\
        (!y. y IN ring_carrier r ==> ?!b. b IN c /\ ring_sub r y b IN j)
        ==> FINITE c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `c:A->bool`]
    RING_COSET_REPRESENTATIVES_CARD) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The primes over a prime p in an extension l / k of number fields          *)
(* (prime_fibre): finitely many, at least one, at most [l:k] by the          *)
(* fundamental identity; two different ones are all of them in a             *)
(* quadratic extension, so there are one or two. At each of them the         *)
(* completions are fields, the map of the completions is a                   *)
(* monomorphism and the larger completion has a basis over the               *)
(* smaller.                                                                  *)
(* ------------------------------------------------------------------------- *)

let WPLC_PRIME_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> FINITE(prime_fibre (k,l) h p) /\
            ~(prime_fibre (k,l) h p = {}) /\
            (!P. P IN prime_fibre (k,l) h p
                 ==> 1 <= ramification_index
                            (ring_of_integers k,ring_of_integers l) h P /\
                     1 <= residue_degree
                            (ring_of_integers k,ring_of_integers l) h P) /\
            nsum (prime_fibre (k,l) h p)
                 (\P. ramification_index
                        (ring_of_integers k,ring_of_integers l) h P *
                      residue_degree
                        (ring_of_integers k,ring_of_integers l) h P) =
            extension_degree (k,l) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    NUMBER_FIELD_FUNDAMENTAL_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_RAMIFICATION_RESIDUE_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let WPLC_CARD_PRIME_FIBRE_LE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> CARD(prime_fibre (k,l) h p) <= extension_degree (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP WPLC_PRIME_FIBRE) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN MATCH_MP_TAC NSUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0; DE_MORGAN_THM]);;

let WPLC_PRIME_FIBRE_QUADRATIC_TWO = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p P1 P2.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        extension_degree (k,l) h = 2 /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        P1 IN prime_fibre (k,l) h p /\ P2 IN prime_fibre (k,l) h p /\
        ~(P1 = P2)
        ==> prime_fibre (k,l) h p = {P1,P2}`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    WPLC_PRIME_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    WPLC_CARD_PRIME_FIBRE_LE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{P1:B->bool,P2}`; `prime_fibre (k:A ring,l:B ring) h p`]
    CARD_SUBSET) THEN
  ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let WPLC_FIBRE_LOCAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p P.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        P IN prime_fibre (k,l) h p
        ==> prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
            ~(P = {ring_0 l}) /\
            field(fraction_ring(adic_completion_ring (ring_of_integers k) p))
                /\
            field(fraction_ring(adic_completion_ring (ring_of_integers l) P))
                /\
            ring_monomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            ring_homomorphism
             (fraction_ring(adic_completion_ring (ring_of_integers k) p),
              fraction_ring(adic_completion_ring (ring_of_integers l) P))
             (adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h p P) /\
            (?n g. 0 < n /\
                   free_basis
                    (fraction_ring(adic_completion_ring
                                    (ring_of_integers k) p),
                     fraction_ring(adic_completion_ring
                                    (ring_of_integers l) P))
                    (adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h p P) n g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_of_fractions];
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[field_of_fractions];
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `ring_of_integers(l:B ring)`;
                   `h:A->B`; `P:B->bool`; `p:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD_FREE_BASIS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->num->B->bool`
      (ASSUME_TAC o CONJUNCT2)) THEN
    EXISTS_TAC
     `ramification_index (ring_of_integers(k:A ring),ring_of_integers(l:B
         ring))
        h P *
      residue_degree (ring_of_integers k,ring_of_integers l) h P` THEN
    EXISTS_TAC
     `ring_fractionate (adic_completion_ring (ring_of_integers(l:B ring)) P)
        {a | ring_regular (adic_completion_ring (ring_of_integers l) P) a} o
      (b:num->num->B->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[ARITH_RULE `0 < n <=> ~(n = 0)`; MULT_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The map of a number field into its completion at a prime: a monomorphism, *)
(* with the usual clauses; on the integers of k it is the map into the       *)
(* completed ring followed by the map into its field of fractions.           *)
(* WPLC_COMPLETION_MAP is the second clause of                               *)
(* FINITE_ADELE_COMPONENT_MONOMORPHISM of FLT/second_inequality.ml (a        *)
(* file that is loaded through weilfibre.ml) and WPLC_COMPLETION_MAP_INTEGER *)
(* is FINITE_ADELE_MAP_INTEGRAL_COMPONENT of FLT/automorphic.ml (a file      *)
(* that is not in the closure of this one).                                  *)
(* ------------------------------------------------------------------------- *)

let WPLC_COMPLETION_MAP = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_monomorphism (k,fraction_ring(adic_completion_ring
            (ring_of_integers k) P))
             (\a. finite_adele_map (ring_of_integers k,k) I a P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
  REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

let WPLC_COMPLETION_MAP_CLAUSES = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (!a. a IN ring_carrier k
                 ==> finite_adele_map (ring_of_integers k,k) I a P IN
                     ring_carrier(fraction_ring(adic_completion_ring
                     (ring_of_integers k) P))) /\
            finite_adele_map (ring_of_integers k,k) I (ring_0 k) P =
                ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
                P)) /\
            finite_adele_map (ring_of_integers k,k) I (ring_1 k) P =
                ring_1(fraction_ring(adic_completion_ring (ring_of_integers k)
                P)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> finite_adele_map (ring_of_integers k,k) I (ring_add k a
                       b) P =
                       ring_add (fraction_ring(adic_completion_ring
                           (ring_of_integers k) P)) (finite_adele_map
                           (ring_of_integers k,k) I a P) (finite_adele_map
                           (ring_of_integers k,k) I b P)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> finite_adele_map (ring_of_integers k,k) I (ring_sub k a
                       b) P =
                       ring_sub (fraction_ring(adic_completion_ring
                           (ring_of_integers k) P)) (finite_adele_map
                           (ring_of_integers k,k) I a P) (finite_adele_map
                           (ring_of_integers k,k) I b P)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k
                   ==> finite_adele_map (ring_of_integers k,k) I (ring_mul k a
                       b) P =
                       ring_mul (fraction_ring(adic_completion_ring
                           (ring_of_integers k) P)) (finite_adele_map
                           (ring_of_integers k,k) I a P) (finite_adele_map
                           (ring_of_integers k,k) I b P)) /\
            (!a b. a IN ring_carrier k /\ b IN ring_carrier k /\
                   finite_adele_map (ring_of_integers k,k) I a P =
                       finite_adele_map (ring_of_integers k,k) I b P
                   ==> a = b) /\
            (!a. a IN ring_carrier k
                 ==> (finite_adele_map (ring_of_integers k,k) I a P =
                     ring_0(fraction_ring(adic_completion_ring
                     (ring_of_integers k) P)) <=> a = ring_0 k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WPLC_COMPLETION_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [ring_monomorphism])
      THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[RING_0]);;

let WPLC_COMPLETION_MAP_INTEGER = prove
 (`!(k:A ring) P y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ y IN ring_carrier(ring_of_integers k)
        ==> finite_adele_map (ring_of_integers k,k) I y P =
            (ring_fractionate (adic_completion_ring (ring_of_integers k) P) {a
                | ring_regular (adic_completion_ring (ring_of_integers k) P)
                a}) (adic_completion_ring_map (ring_of_integers k) P y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:A` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The absolute value of the completion (adic_completion_abs) and the        *)
(* valuation: comparison with a power of N(P); the image of the n-th         *)
(* power of the maximal ideal is the set of elements of valuation at         *)
(* least n, or of absolute value at most N(P)^-n; the integers of the        *)
(* completion are the elements of absolute value at most 1; the image        *)
(* of an integer of k has absolute value at most 1, and less than 1          *)
(* exactly for the elements of P; an integer of the completion is            *)
(* congruent to an integer of k modulo the maximal ideal.                    *)
(* WPLC_ADIC_INTEGERS is the case of a ring of integers of the first         *)
(* clause of ADIC_COMPLETION_ABS_INTEGRAL_UNIT of                            *)
(* FLT/localdoublecoset.ml, and the first clause of                          *)
(* WPLC_ADIC_ABS_INTEGER is                                                  *)
(* ADIC_COMPLETION_ABS_FINITE_ADELE_MAP_INTEGER_LE_1 of                      *)
(* FLT/siegelsets.ml (files not in the closure of this one).                 *)
(* ------------------------------------------------------------------------- *)

let WPLC_ADIC_ABS_ZPOW = prove
 (`!(k:A ring) P x (n:int).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (adic_completion_abs (ring_of_integers k) P x <= &(ideal_norm
            (ring_of_integers k) P) zpow n <=>
             x = ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
                 P)) \/ --n <= dedekind_valuation (adic_completion_ring
                 (ring_of_integers k) P,fraction_ring(adic_completion_ring
                 (ring_of_integers k) P)) (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) P) {a |
                 ring_regular (adic_completion_ring (ring_of_integers k) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
                 x) /\
            (adic_completion_abs (ring_of_integers k) P x < &(ideal_norm
                (ring_of_integers k) P) zpow n <=>
             x = ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
                 P)) \/ --n < dedekind_valuation (adic_completion_ring
                 (ring_of_integers k) P,fraction_ring(adic_completion_ring
                 (ring_of_integers k) P)) (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) P) {a |
                 ring_regular (adic_completion_ring (ring_of_integers k) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
                 x) /\
            (adic_completion_abs (ring_of_integers k) P x = &(ideal_norm
                (ring_of_integers k) P) zpow n <=>
             ~(x = ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                 k) P))) /\ dedekind_valuation (adic_completion_ring
                 (ring_of_integers k) P,fraction_ring(adic_completion_ring
                 (ring_of_integers k) P)) (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) P) {a |
                 ring_regular (adic_completion_ring (ring_of_integers k) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) x
                 = --n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 < &(ideal_norm (ring_of_integers (k:A ring)) P)` ASSUME_TAC
      THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[adic_completion_abs] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `&0 < &(ideal_norm (ring_of_integers (k:A ring)) P) zpow n`
       MP_TAC THENL
     [MATCH_MP_TAC REAL_ZPOW_LT THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_ZPOW_MONO_LE_EQ; REAL_ZPOW_MONO_LT_EQ;
                 REAL_ZPOW_INJ] THEN
    SPEC_TAC(`dedekind_valuation (adic_completion_ring (ring_of_integers (k:A
        ring)) P,fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) P)) (ring_fractionate (adic_completion_ring (ring_of_integers
        (k:A ring)) P) {a | ring_regular (adic_completion_ring
        (ring_of_integers (k:A ring)) P) a}) (ideal_generated
        (adic_completion_ring (ring_of_integers (k:A ring)) P) (IMAGE
        (adic_completion_ring_map (ring_of_integers (k:A ring)) P) P))
        x`,`v:int`) THEN INT_ARITH_TAC]);;

let WPLC_ADIC_IDEAL_POW = prove
 (`!(k:A ring) P x n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (x IN IMAGE (ring_fractionate (adic_completion_ring
            (ring_of_integers k) P) {a | ring_regular (adic_completion_ring
            (ring_of_integers k) P) a}) (ideal_pow (adic_completion_ring
            (ring_of_integers k) P) (ideal_generated (adic_completion_ring
            (ring_of_integers k) P) (IMAGE (adic_completion_ring_map
            (ring_of_integers k) P) P)) n) <=>
             x IN ring_carrier(fraction_ring(adic_completion_ring
                 (ring_of_integers k) P)) /\
             (x = ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                 k) P)) \/ &n <= dedekind_valuation (adic_completion_ring
                 (ring_of_integers k) P,fraction_ring(adic_completion_ring
                 (ring_of_integers k) P)) (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) P) {a |
                 ring_regular (adic_completion_ring (ring_of_integers k) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
                 x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (k:A ring)) P`;
       `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring)) P)
       a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) P) P)`;
        `n:num`] DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let WPLC_ADIC_IDEAL_POW_ABS = prove
 (`!(k:A ring) P x n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (x IN IMAGE (ring_fractionate (adic_completion_ring
            (ring_of_integers k) P) {a | ring_regular (adic_completion_ring
            (ring_of_integers k) P) a}) (ideal_pow (adic_completion_ring
            (ring_of_integers k) P) (ideal_generated (adic_completion_ring
            (ring_of_integers k) P) (IMAGE (adic_completion_ring_map
            (ring_of_integers k) P) P)) n) <=>
             x IN ring_carrier(fraction_ring(adic_completion_ring
                 (ring_of_integers k) P)) /\
             adic_completion_abs (ring_of_integers k) P x <= &(ideal_norm
                 (ring_of_integers k) P) zpow --(&n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[WPLC_ADIC_IDEAL_POW] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `x:(num->A->bool)#(num->A->bool)->bool`; `--(&n):int`]
    WPLC_ADIC_ABS_ZPOW) THEN
  ASM_REWRITE_TAC[INT_NEG_NEG] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let WPLC_ADIC_INTEGERS = prove
 (`!(k:A ring) P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> (x IN IMAGE (ring_fractionate (adic_completion_ring
            (ring_of_integers k) P) {a | ring_regular (adic_completion_ring
            (ring_of_integers k) P) a}) (ring_carrier(adic_completion_ring
            (ring_of_integers k) P)) <=>
             x IN ring_carrier(fraction_ring(adic_completion_ring
                 (ring_of_integers k) P)) /\ adic_completion_abs
                 (ring_of_integers k) P x <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `x:(num->A->bool)#(num->A->bool)->bool`; `0`]
    WPLC_ADIC_IDEAL_POW_ABS) THEN
  ASM_REWRITE_TAC[IDEAL_POW_0; INT_NEG_0; REAL_ZPOW_0]);;

let WPLC_ADIC_ABS_INTEGER = prove
 (`!(k:A ring) P a.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\ a IN ring_carrier(ring_of_integers k)
        ==> adic_completion_abs (ring_of_integers k) P (finite_adele_map
            (ring_of_integers k,k) I a P) <= &1 /\
            (adic_completion_abs (ring_of_integers k) P (finite_adele_map
                (ring_of_integers k,k) I a P) < &1 <=> a IN P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] WPLC_COMPLETION_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `finite_adele_map (ring_of_integers
      (k:A ring),(k:A ring)) I (a:A) P`;
                 `&0:int`] WPLC_ADIC_ABS_ZPOW) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0; INT_NEG_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[] THEN
  ASM_CASES_TAC `a:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      IN_RING_IDEAL_0) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `a:A`] FINITE_ADELE_VALUATION_MAP) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; finite_adele_valuation] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `a:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `a:A`] DEDEKIND_VALUATION_IMAGE) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS; I_THM] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_POS]);;

let WPLC_ADIC_INTEGER_APPROX = prove
 (`!(k:A ring) P x.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)) /\ adic_completion_abs (ring_of_integers k) P x <= &1
        ==> ?y. y IN ring_carrier(ring_of_integers k) /\
                adic_completion_abs (ring_of_integers k) P (ring_sub
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                    P)) x (finite_adele_map (ring_of_integers k,k) I y P)) <
                    &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `x:(num->A->bool)#(num->A->bool)->bool`]
    WPLC_ADIC_INTEGERS) THEN
  ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                 `z:num->A->bool`; `1`] DEDEKIND_ADIC_COMPLETION_APPROX) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`]
    WPLC_COMPLETION_MAP_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `adic_completion_ring_map (ring_of_integers(k:A ring)) P y IN
    ring_carrier(adic_completion_ring (ring_of_integers k) P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ring_of_integers(k:A ring)` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP;
                 PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
  ABBREV_TAC
   `t = (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
       P) {a | ring_regular (adic_completion_ring (ring_of_integers (k:A ring))
       P) a})
         (ring_sub (adic_completion_ring (ring_of_integers k) P) z
           (adic_completion_ring_map (ring_of_integers k) P y))` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `t:(num->A->bool)#(num->A->bool)->bool`; `1`]
    WPLC_ADIC_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
      `t:(num->A->bool)#(num->A->bool)->bool`; `&0:int`]
    WPLC_ADIC_ABS_ZPOW) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0; INT_NEG_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
  MATCH_ACCEPT_TAC(INT_ARITH `!v:int. &1 <= v ==> &0 < v`));;

(* ------------------------------------------------------------------------- *)
(* A uniformizer of the completion: the image of an element of O_k of        *)
(* valuation 1 (it exists: ANT/nf_valuation.ml) has absolute value           *)
(* 1 / N(P).                                                                 *)
(* ------------------------------------------------------------------------- *)

let WPLC_PRIME_ELEMENT_ABS = prove
 (`!(k:A ring) P u.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        u IN ring_carrier(ring_of_integers k) /\ ~(u = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P u = &1
        ==> finite_adele_map (ring_of_integers k,k) I u P IN
            ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)) /\
            adic_completion_abs (ring_of_integers k) P (finite_adele_map
                (ring_of_integers k,k) I u P) = inv(&(ideal_norm
                (ring_of_integers k) P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] WPLC_COMPLETION_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                 `finite_adele_map (ring_of_integers k,k) I (u:A)`]
    ADIC_COMPLETION_ABS_FINITE_ADELE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `P:A->bool`; `u:A`] FINITE_ADELE_VALUATION_MAP) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1]);;

let WPLC_UNIFORMIZER_EXISTS = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?p0. p0 IN ring_carrier(fraction_ring(adic_completion_ring
            (ring_of_integers k) P)) /\
                 adic_completion_abs (ring_of_integers k) P p0 =
                     inv(&(ideal_norm (ring_of_integers k) P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_VALUATION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `finite_adele_map (ring_of_integers (k:A ring),(k:A ring)) I (u:A)
      P` THEN
  MATCH_MP_TAC WPLC_PRIME_ELEMENT_ABS THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Units of the integers of a completion and the higher unit groups          *)
(* higher_units_at of FLT/heckechar.ml: a unit of the integers is            *)
(* in the group of level 0, and in the group of level n if it is             *)
(* congruent to 1 modulo the n-th power of the maximal ideal. The            *)
(* elements of semilocal_integral_units are units of the fibre whose         *)
(* components are units of the integers. WPLC_UNIT_HIGHER_UNITS is one       *)
(* inclusion of HIGHER_UNITS_AT_0 of FLT/cft_descent.ml (loaded              *)
(* through weilfibre.ml), without its hypotheses.                            *)
(* ------------------------------------------------------------------------- *)

let WPLC_UNIT_HIGHER_UNITS = prove
 (`!(r:A ring) P x.
        ring_unit
         (subring_generated (fraction_ring(adic_completion_ring r P))
           (IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier(adic_completion_ring r P)))) x
        ==> x IN higher_units_at r P 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
      {a | ring_regular (adic_completion_ring r P) a}`;
    `x:(num->A->bool)#(num->A->bool)->bool`] WPLC_RING_UNIT_SUBRING_IMAGE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE] THEN
  REWRITE_TAC[higher_units_at; PRINCIPAL_UNITS_0; UNIT_GROUP; IN_IMAGE;
              IN_ELIM_THM] THEN
  MESON_TAC[]);;

let WPLC_HIGHER_UNITS_CRITERION = prove
 (`!(r:A ring) P n x.
        ring_unit
         (subring_generated (fraction_ring(adic_completion_ring r P))
           (IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier(adic_completion_ring r P)))) x /\
        ring_sub (fraction_ring(adic_completion_ring r P)) x
         (ring_1(fraction_ring(adic_completion_ring r P))) IN
        IMAGE (ring_fractionate (adic_completion_ring r P)
                {a | ring_regular (adic_completion_ring r P) a})
              (ideal_pow (adic_completion_ring r P)
                (ideal_generated (adic_completion_ring r P)
                  (IMAGE (adic_completion_ring_map r P) P)) n)
        ==> x IN higher_units_at r P n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
      {a | ring_regular (adic_completion_ring r P) a}`;
    `x:(num->A->bool)#(num->A->bool)->bool`] WPLC_RING_UNIT_SUBRING_IMAGE) THEN
  ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASSUME_TAC(ISPEC `adic_completion_ring (r:A ring) P`
    RING_MONOMORPHISM_FRACTIONATE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_1;
                 GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)]) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->A->bool` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[higher_units_at; principal_units] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `ring_sub (adic_completion_ring (r:A ring) P) u
     (ring_1(adic_completion_ring r P)) = s`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_1] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `ideal_pow (adic_completion_ring (r:A ring) P)
      (ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map r P) P)) n`]
   RING_IDEAL_IMP_SUBSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN ASM SET_TAC[]);;

let WPLC_SEMILOCAL_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p x.
        x IN semilocal_integral_units (k,l) h p
        ==> x IN ring_carrier(completion_fibre (k,l) h p) /\
            ring_unit (completion_fibre (k,l) h p) x /\
            (!P. P IN prime_fibre (k,l) h p
                 ==> ring_unit (subring_generated
                     (fraction_ring(adic_completion_ring (ring_of_integers l)
                     P)) (IMAGE (ring_fractionate (adic_completion_ring
                     (ring_of_integers l) P) {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers l)
                     P))))
                               (x P) /\
                     x P IN higher_units_at (ring_of_integers l) P 0 /\
                     ring_unit (fraction_ring(adic_completion_ring
                         (ring_of_integers l) P)) (x P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[semilocal_integral_units; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC WPLC_UNIT_HIGHER_UNITS THEN ASM_REWRITE_TAC[];
      POP_ASSUM MP_TAC THEN
      SIMP_TAC[RING_UNIT_SUBRING_GENERATED;
               SUBRING_ADIC_COMPLETION_INTEGERS]];
    DISCH_TAC THEN
    UNDISCH_TAC
     `(x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      ring_carrier(completion_fibre (k:A ring,l:B ring) h p)` THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; RING_UNIT_PRODUCT_RING;
                PRODUCT_RING; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The map of the completions KP -> LQ on the integers: an element of        *)
(* absolute value at most 1 goes to an integer; the image of the c-th        *)
(* power of a uniformizer of KP times an integer lies in the c-th            *)
(* power of the maximal ideal; the integers of the fibre are stable          *)
(* under y |-> FHOM(c) - y for integral c.                                   *)
(* ------------------------------------------------------------------------- *)

let WPLC_HOM_INTEGRAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p P a.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        P IN prime_fibre (k,l) h p /\
        a IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) p)) /\ adic_completion_abs (ring_of_integers k) p a <= &1
        ==> adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h
            p P a IN IMAGE (ring_fractionate (adic_completion_ring
            (ring_of_integers l) P) {a | ring_regular (adic_completion_ring
            (ring_of_integers l) P) a}) (ring_carrier(adic_completion_ring
            (ring_of_integers l) P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`] WPLC_FIBRE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
       (l:B ring)) (h:A->B) p P a IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) P))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) p)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WPLC_ADIC_INTEGERS] THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`;
                 `adic_completion_field_hom (ring_of_integers (k:A
                     ring),ring_of_integers (l:B ring)) (h:A->B) p P a`;
                 `&0:int`] WPLC_ADIC_ABS_ZPOW) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0; INT_NEG_0] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `a = ring_0(fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) p))` THENL
   [DISJ1_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0]; DISJ2_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`; `a:(num->A->bool)#(num->A->bool)->bool`]
    PRIME_FIBRE_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC INT_LE_MUL THEN REWRITE_TAC[INT_POS] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
      `a:(num->A->bool)#(num->A->bool)->bool`; `&0:int`]
    WPLC_ADIC_ABS_ZPOW) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_0; INT_NEG_0] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let WPLC_HOM_POW_IDEAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p P p0 c b.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        P IN prime_fibre (k,l) h p /\
        p0 IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) p)) /\ adic_completion_abs (ring_of_integers k) p p0 =
            inv(&(ideal_norm (ring_of_integers k) p)) /\
        b IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l)
            P) {a | ring_regular (adic_completion_ring (ring_of_integers l) P)
            a}) (ring_carrier(adic_completion_ring (ring_of_integers l) P))
        ==> ring_mul (fraction_ring(adic_completion_ring (ring_of_integers l)
            P))
             (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
                 h p P (ring_pow (fraction_ring(adic_completion_ring
                 (ring_of_integers k) p)) p0 c)) b IN
            IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l)
                P) {a | ring_regular (adic_completion_ring (ring_of_integers l)
                P) a}) (ideal_pow (adic_completion_ring (ring_of_integers l) P)
                (ideal_generated (adic_completion_ring (ring_of_integers l) P)
                (IMAGE (adic_completion_ring_map (ring_of_integers l) P) P))
                c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`] WPLC_FIBRE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`;
      `p0:(num->A->bool)#(num->A->bool)->bool`; `--(&1):int`]
    WPLC_ADIC_ABS_ZPOW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_1; INT_NEG_NEG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `p:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 4 (CONJUNCTS th)) THEN ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 4 (CONJUNCTS th)) THEN ASSUME_TAC(el 5 (CONJUNCTS th))) THEN
  ABBREV_TAC `a = ring_pow (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) p)) p0 c` THEN
  SUBGOAL_THEN
   `a IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) p)) /\
    ~(a = ring_0(fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) p))) /\
    dedekind_valuation (adic_completion_ring (ring_of_integers (k:A ring))
        p,fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p))
        (ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
        p) {a | ring_regular (adic_completion_ring (ring_of_integers (k:A
        ring)) p) a}) (ideal_generated (adic_completion_ring (ring_of_integers
        (k:A ring)) p) (IMAGE (adic_completion_ring_map (ring_of_integers (k:A
        ring)) p) p)) a = &c`
  STRIP_ASSUME_TAC THENL
   [WPLC_EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring (ring_of_integers (k:A ring)) p`;
         `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) p)`;
         `ring_fractionate (adic_completion_ring (ring_of_integers (k:A ring))
         p) {a | ring_regular (adic_completion_ring (ring_of_integers (k:A
         ring)) p) a}`;
      `ideal_generated (adic_completion_ring (ring_of_integers (k:A ring)) p)
          (IMAGE (adic_completion_ring_map (ring_of_integers (k:A ring)) p)
          p)`; `p0:(num->A->bool)#(num->A->bool)->bool`; `c:num`]
     DEDEKIND_VALUATION_POW) THEN
    ASM_REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
       (l:B ring)) (h:A->B) p P a IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l) P)) /\
    b IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
        P))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) p)` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l:B ring`; `P:B->bool`;
          `b:(num->B->bool)#(num->B->bool)->bool`]
        WPLC_ADIC_INTEGERS) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WPLC_ADIC_IDEAL_POW; RING_MUL] THEN
  ASM_CASES_TAC
   `ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
       P))
     (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
         l) (h:A->B) p P a) b = ring_0(fraction_ring(adic_completion_ring
         (ring_of_integers l) P))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
       (l:B ring)) (h:A->B) p P a = ring_0(fraction_ring(adic_completion_ring
       (ring_of_integers l) P))) /\
    ~(b = ring_0(fraction_ring(adic_completion_ring (ring_of_integers l) P)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LZERO; RING_MUL_RZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers (l:B ring)) P`;
       `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
       `ring_fractionate (adic_completion_ring (ring_of_integers (l:B ring)) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers (l:B ring)) P)
       a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers (l:B ring)) P)
        (IMAGE (adic_completion_ring_map (ring_of_integers (l:B ring)) P) P)`;
    `adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
        (l:B ring)) (h:A->B) p P a`; `b:(num->B->bool)#(num->B->bool)->bool`]
   DEDEKIND_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`; `a:(num->A->bool)#(num->A->bool)->bool`]
    PRIME_FIBRE_ADIC_COMPLETION_FIELD_HOM_VALUATION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`;
      `b:(num->B->bool)#(num->B->bool)->bool`; `0`]
    WPLC_ADIC_IDEAL_POW) THEN
  ASM_REWRITE_TAC[IDEAL_POW_0] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
    WPLC_PRIME_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `P:B->bool` o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`ramification_index
             (ring_of_integers(k:A ring),ring_of_integers(l:B ring)) h P`,
           `e:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(INT_ARITH
   `(c:int) <= x /\ &0 <= y ==> c <= x + y`) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL; INT_OF_NUM_LE] THEN
  MP_TAC(SPECL [`1`; `e:num`; `c:num`; `c:num`] LE_MULT2) THEN
  ASM_REWRITE_TAC[LE_REFL; MULT_CLAUSES]);;

let WPLC_INTS_SHIFT = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p c u u'.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        c IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) p)) /\ adic_completion_abs (ring_of_integers k) p c <= &1 /\
        u IN cartesian_product (prime_fibre (k,l) h p) (\P. IMAGE
            (ring_fractionate (adic_completion_ring (ring_of_integers l) P) {a
            | ring_regular (adic_completion_ring (ring_of_integers l) P) a})
            (ring_carrier(adic_completion_ring (ring_of_integers l) P))) /\
        u' IN ring_carrier(completion_fibre (k,l) h p) /\
        (!P. P IN prime_fibre (k,l) h p
             ==> u' P = ring_sub (fraction_ring(adic_completion_ring
                 (ring_of_integers l) P)) (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P c) (u P))
        ==> u' IN cartesian_product (prime_fibre (k,l) h p) (\P. IMAGE
            (ring_fractionate (adic_completion_ring (ring_of_integers l) P) {a
            | ring_regular (adic_completion_ring (ring_of_integers l) P) a})
            (ring_carrier(adic_completion_ring (ring_of_integers l) P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(u':(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
    ring_carrier(completion_fibre (k:A ring,l:B ring) h p)` THEN
  UNDISCH_TAC
   `(u:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
    cartesian_product (prime_fibre (k:A ring,l:B ring) h p)
     (\P. IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l) P)
         {a | ring_regular (adic_completion_ring (ring_of_integers l) P) a})
         (ring_carrier(adic_completion_ring (ring_of_integers l) P)))` THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC IN_SUBRING_SUB THEN
  REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC WPLC_HOM_INTEGRAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A Haar measure of a field with a nonarchimedean absolute value,           *)
(* compact balls and a second countable topology (the index content          *)
(* of the balls of radius 2^-n: HAAR_MEASURE_INDEX_CONTENT of                *)
(* FLT/haarconstruct.ml), and of the completion fibre                        *)
(* (HAAR_MEASURE_PRODUCT_GROUP, from the Haar measures of the                *)
(* completions: WFIB_COMPLETION_HAAR_EXISTS of FLT/weilfibre.ml).            *)
(* WPLC_MCBALL_ZERO is MCBALL_ABSOLUTE_VALUE_METRIC_0 of                     *)
(* ANT/absolute_values.ml (not in the closure of this file).                 *)
(* ------------------------------------------------------------------------- *)

let WPLC_HAAR_MEASURE_COMPLETION_FIBRE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?mu. haar_measure
                  (ring_additive_group(completion_fibre (k,l) h p))
                  (product_topology (prime_fibre (k,l) h p)
                    (\P. adic_completion_field_topology (ring_of_integers l)
                        P))
                  mu`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE;
              RING_ADDITIVE_GROUP_PRODUCT_RING] THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h p
        ==> ?m. haar_measure
            (ring_additive_group(fraction_ring(adic_completion_ring
            (ring_of_integers l) P))) (adic_completion_field_topology
            (ring_of_integers l) P) m`
  MP_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC WFIB_COMPLETION_HAAR_EXISTS THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] WPLC_FIBRE_LOCAL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:(B->bool)->((num->B->bool)#(num->B->bool)->bool)
      measure_space`) THEN
  MP_TAC(ISPECL
   [`prime_fibre (k:A ring,l:B ring) h p`;
    `\P:B->bool. ring_additive_group(fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) P))`;
    `\P:B->bool. adic_completion_field_topology (ring_of_integers (l:B ring))
        P`;
    `m:(B->bool)->((num->B->bool)#(num->B->bool)->bool) measure_space`]
   HAAR_MEASURE_PRODUCT_GROUP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[WPLC_PRIME_FIBRE]; ALL_TAC] THEN
    X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`]
      SECOND_COUNTABLE_ADIC_COMPLETION_FIELD_TOPOLOGY) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `P:B->bool`] WPLC_FIBRE_LOCAL) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
                 COUNTABLE_RING_OF_INTEGERS];
    SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The standard character of a completion: additive, 1 at 0; at the          *)
(* trace of an element of the fibre it is the product of the standard        *)
(* characters of the components. At a prime Q over P of ramification         *)
(* index 1, with the character at P of level 0, the integers of the          *)
(* completion at Q are their own dual for the character at Q; so an          *)
(* element t of the fibre is integral exactly if the product of the          *)
(* characters at the x_Q t_Q is 1 for all integral x.                        *)
(* ------------------------------------------------------------------------- *)

let WPLC_STANDARD_LOCAL_CHARACTER = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> standard_local_character k P
            (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
            P))) = Cx(&1) /\
            (!x y. x IN ring_carrier(fraction_ring(adic_completion_ring
                (ring_of_integers k) P)) /\
                   y IN ring_carrier(fraction_ring(adic_completion_ring
                       (ring_of_integers k) P))
                   ==> standard_local_character k P (ring_add
                       (fraction_ring(adic_completion_ring (ring_of_integers k)
                       P)) x y) =
                       standard_local_character k P x *
                           standard_local_character k P y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] WPLC_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:(num->A->bool)#(num->A->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `ring_of_integers(k:A ring)`; `P:A->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
        `adic_completion_abs (ring_of_integers (k:A ring)) P`;
        `p0:(num->A->bool)#(num->A->bool)->bool`]
   ADIC_COMPLETION_FIELD_STANDARD_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REWRITE_TAC[adic_completion_abs];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[el 7 (CONJUNCTS th)] THEN
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN
    MATCH_MP_TAC(el 8 (CONJUNCTS th))) THEN
  REWRITE_TAC[RING_0; ADIC_COMPLETION_ABS_0] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_ZPOW_LT THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ]);;

let WPLC_FIBRE_CHARACTER_TRACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p z.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        z IN ring_carrier(completion_fibre (k,l) h p)
        ==> standard_local_character k p
             (algebra_trace (fraction_ring(adic_completion_ring
                 (ring_of_integers k) p),completion_fibre (k,l) h p)
               (completion_fibre_hom (k,l) h p) z) =
            cproduct (prime_fibre (k,l) h p) (\P. standard_local_character l P
                (z P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `z:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
                     WFIB_FIBRE_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:A->bool`] WPLC_STANDARD_LOCAL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o ISPEC `prime_fibre (k:A ring,l:B ring) h p` o
    MATCH_MP WPLC_CHARACTER_RING_SUM) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[WPLC_PRIME_FIBRE]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPEC
   `\P. algebra_trace (fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) p),fraction_ring(adic_completion_ring (ring_of_integers (l:B
       ring)) P))
         (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
             (h:A->B) p P) ((z:(B->bool)->(num->B->bool)#(num->B->bool)->bool)
             P)`) THEN
  REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC STANDARD_LOCAL_CHARACTER_TRACE THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`] WPLC_FIBRE_LOCAL) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `(z:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
       ring_carrier(completion_fibre (k:A ring,l:B ring) h p)` THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT] THEN
  ASM_SIMP_TAC[]);;

let WPLC_LOCAL_DUAL_INTEGERS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p P p0.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        p0 IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) p)) /\ adic_completion_abs (ring_of_integers k) p p0 =
            inv(&(ideal_norm (ring_of_integers k) p)) /\
        additive_character_level (fraction_ring(adic_completion_ring
            (ring_of_integers k) p),adic_completion_abs (ring_of_integers k)
            p,p0) (standard_local_character k p) = &0 /\
        P IN prime_fibre (k,l) h p /\
        ramification_index (ring_of_integers k,ring_of_integers l) h P = 1
        ==> {y | y IN ring_carrier(fraction_ring(adic_completion_ring
            (ring_of_integers l) P)) /\
                 !z. z IN IMAGE (ring_fractionate (adic_completion_ring
                     (ring_of_integers l) P) {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers l)
                     P))
                     ==> standard_local_character l P (ring_mul
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         l) P)) z y) = Cx(&1)} =
            IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l)
                P) {a | ring_regular (adic_completion_ring (ring_of_integers l)
                P) a}) (ring_carrier(adic_completion_ring (ring_of_integers l)
                P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                 `P:B->bool`] WPLC_FIBRE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`] WPLC_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:(num->B->bool)#(num->B->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`;
    `adic_completion_abs (ring_of_integers (k:A ring)) p`;
        `p0:(num->A->bool)#(num->A->bool)->bool`; `adic_completion_abs
        (ring_of_integers (l:B ring)) P`;
        `q0:(num->B->bool)#(num->B->bool)->bool`]
   ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_UNRAMIFIED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:B ring`; `ring_of_integers(l:B ring)`; `P:B->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) P)`;
        `adic_completion_abs (ring_of_integers (l:B ring)) P`;
        `q0:(num->B->bool)#(num->B->bool)->bool`]
   ADIC_COMPLETION_FIELD_STANDARD_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REWRITE_TAC[adic_completion_abs];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(el 9 (CONJUNCTS th)) THEN MP_TAC(el 8 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[REAL_INV_INV; REAL_ZPOW_0; INT_ADD_LID; REAL_ZPOW_1] THEN
  DISCH_TAC THEN DISCH_THEN(X_CHOOSE_THEN
      `x:(num->B->bool)#(num->B->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `P:B->bool`;
                 `standard_local_character (l:B ring) P`]
    ADIC_COMPLETION_LEVEL_ZERO_ANNIHILATOR) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
               WPLC_ADIC_INTEGERS] THEN
  EXISTS_TAC `x:(num->B->bool)#(num->B->bool)->bool` THEN ASM_REWRITE_TAC[]
      THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`;
      `x:(num->B->bool)#(num->B->bool)->bool`; `&1:int`]
    WPLC_ADIC_ABS_ZPOW) THEN
  ASM_REWRITE_TAC[REAL_ZPOW_1] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let WPLC_FIBRE_DUAL_COMPONENTS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) p p0 t.
        number_field k /\ number_field l /\ ring_homomorphism (k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        p0 IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) p)) /\ adic_completion_abs (ring_of_integers k) p p0 =
            inv(&(ideal_norm (ring_of_integers k) p)) /\
        additive_character_level (fraction_ring(adic_completion_ring
            (ring_of_integers k) p),adic_completion_abs (ring_of_integers k)
            p,p0) (standard_local_character k p) = &0 /\
        (!P. P IN prime_fibre (k,l) h p
             ==> ramification_index
                   (ring_of_integers k,ring_of_integers l) h P = 1) /\
        t IN ring_carrier(completion_fibre (k,l) h p)
        ==> ((!x. x IN cartesian_product (prime_fibre (k,l) h p)
                         (\P. IMAGE (ring_fractionate (adic_completion_ring
                             (ring_of_integers l) P) {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) P) a})
                             (ring_carrier(adic_completion_ring
                             (ring_of_integers l) P)))
                  ==> cproduct (prime_fibre (k,l) h p)
                       (\P. standard_local_character l P (ring_mul
                           (fraction_ring(adic_completion_ring
                           (ring_of_integers l) P)) (x P) (t P))) =
                      Cx(&1)) <=>
             t IN cartesian_product (prime_fibre (k,l) h p) (\P. IMAGE
                 (ring_fractionate (adic_completion_ring (ring_of_integers l)
                 P) {a | ring_regular (adic_completion_ring (ring_of_integers
                 l) P) a}) (ring_carrier(adic_completion_ring (ring_of_integers
                 l) P))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. P IN prime_fibre (k:A ring,l:B ring) h p
        ==> (t:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P IN
            ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            l) P)) /\
            {y | y IN ring_carrier(fraction_ring(adic_completion_ring
                (ring_of_integers l) P)) /\
                 !z. z IN IMAGE (ring_fractionate (adic_completion_ring
                     (ring_of_integers l) P) {a | ring_regular
                     (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers l)
                     P))
                     ==> standard_local_character l P (ring_mul
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         l) P)) z y) = Cx(&1)} =
            IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers l)
                P) {a | ring_regular (adic_completion_ring (ring_of_integers l)
                P) a}) (ring_carrier(adic_completion_ring (ring_of_integers l)
                P))`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `(t:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
        ring_carrier(completion_fibre (k:A ring,l:B ring) h p)` THEN
      REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                  IN_CARTESIAN_PRODUCT] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC WPLC_LOCAL_DUAL_INTEGERS THEN
      MAP_EVERY EXISTS_TAC
       [`k:A ring`; `h:A->B`; `p:A->bool`;
           `p0:(num->A->bool)#(num->A->bool)->bool`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
    cartesian_product (prime_fibre (k:A ring,l:B ring) h p) (\P. IMAGE
        (ring_fractionate (adic_completion_ring (ring_of_integers l) P) {a |
        ring_regular (adic_completion_ring (ring_of_integers l) P) a})
        (ring_carrier(adic_completion_ring (ring_of_integers l) P))) <=>
    !P. P IN prime_fibre (k,l) h p ==> t P IN IMAGE (ring_fractionate
        (adic_completion_ring (ring_of_integers l) P) {a | ring_regular
        (adic_completion_ring (ring_of_integers l) P) a})
        (ring_carrier(adic_completion_ring (ring_of_integers l) P))`
  SUBST1_TAC THENL
   [REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    UNDISCH_TAC
     `(t:(B->bool)->(num->B->bool)#(num->B->bool)->bool) IN
      ring_carrier(completion_fibre (k:A ring,l:B ring) h p)` THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                IN_CARTESIAN_PRODUCT] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THENL
   [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `z:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
    USE_THEN "hyp" (MP_TAC o SPEC
     `RESTRICTION (prime_fibre (k:A ring,l:B ring) h p)
        (\P. if P = Q then z else ring_0(fraction_ring(adic_completion_ring
            (ring_of_integers l)
            P))):(B->bool)->(num->B->bool)#(num->B->bool)->bool`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_0 THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `cproduct (prime_fibre (k:A ring,l:B ring) h p)
       (\P. if P = Q
            then standard_local_character l Q (ring_mul
                (fraction_ring(adic_completion_ring (ring_of_integers l) Q)) z
                ((t:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q))
            else Cx(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "loc" (MP_TAC o SPEC `P:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN
      MP_TAC(ISPECL [`l:B ring`; `P:B->bool`]
        WPLC_STANDARD_LOCAL_CHARACTER) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                     `P:B->bool`] WPLC_FIBRE_LOCAL) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[CPRODUCT_DELTA]];
    X_GEN_TAC `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool` THEN
        REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ_1 THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    USE_THEN "loc" (MP_TAC o SPEC `Q:B->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC
        `(t:(B->bool)->(num->B->bool)#(num->B->bool)->bool) Q`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC(TAUT `b /\ (a ==> c) ==> ((a <=> b) ==> c)`) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* The datum of the completion fibre at the single primes.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The balls, the polar form and the duals of FLT/weildatum.ml do            *)
(* not depend on the measure. For any datum the polar form is                *)
(* B(x,y) = Tr(x y') with y' = h(Tr y) - y, and Tr y' = Tr y (from the       *)
(* statements WEIL_NORM_TRACE and WEIL_POLAR_BILINEAR of weillattice.ml).    *)
(* ------------------------------------------------------------------------- *)

let WPLC_WEIL_POLAR_TRACE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) nv p0 psi mu n top x y.
        weil_datum (k,l,h,nv,p0,psi,mu) n top /\
        x IN ring_carrier l /\ y IN ring_carrier l
        ==> algebra_trace (k,l) h y IN ring_carrier k /\
            ring_sub l (h(algebra_trace (k,l) h y)) y IN ring_carrier l /\
            weil_polar (k,l,h,nv,p0,psi,mu) x y =
            algebra_trace (k,l) h
             (ring_mul l x (ring_sub l (h(algebra_trace (k,l) h y)) y)) /\
            algebra_trace (k,l) h
             (ring_sub l (h(algebra_trace (k,l) h y)) y) =
            algebra_trace (k,l) h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k:A ring,l:B ring) h` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_datum]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`]
   WEIL_POLAR_BILINEAR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `nv:A->real`; `p0:A`;
    `psi:A->complex`; `mu:B measure_space`; `n:int`; `top:B topology`]
   WEIL_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "n2" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "n3" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "n4" (el 3 (CONJUNCTS th))) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:B`; `y:B`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
  ABBREV_TAC `c = algebra_trace (k:A ring,l:B ring) h y` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier l /\ b IN ring_carrier l
          ==> algebra_trace (k:A ring,l:B ring) h (ring_sub l a b) =
              ring_sub k (algebra_trace (k,l) h a) (algebra_trace (k,l) h b)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN STRIP_TAC THEN
    USE_THEN "n2" (MP_TAC o SPECL [`ring_sub l (a:B) b`; `b:B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add l (ring_sub l (a:B) b) b = a` SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `ring_add r (ring_sub r (a:C) b) b = a`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(RING_RULE
     `(x:C) = ring_add r s t ==> s = ring_sub r x t`) THEN
    REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul l x (ring_sub l ((h:A->B) c) y) =
      ring_sub l (ring_mul l (h c) x) (ring_mul l x y)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r (x:C) (ring_sub r d y) =
        ring_sub r (ring_mul r d x) (ring_mul r x y)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    USE_THEN "n3" (MP_TAC o SPECL [`c:A`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    USE_THEN "n4" (MP_TAC o SPEC `c:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r (c:C) c) c = c`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The split case and the inert case.                                        *)
(* ------------------------------------------------------------------------- *)

let WEIL_FIBRE_SPLIT = prove
 (`!(k:A ring) (m:A ring) P P1 P2 w.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\
   prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
   prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
   prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
   ~(P1 = P2) /\
   w IN ring_carrier
         (fraction_ring(adic_completion_ring (ring_of_integers k) P))
   ==> (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) IN
       ring_carrier (completion_fibre (k,m) I P) /\
       ring_mul (completion_fibre (k,m) I P)
        (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))))
        (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) =
       (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) /\
       ~((RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) =
         ring_0 (completion_fibre (k,m) I P)) /\
       ~((RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) =
         ring_1 (completion_fibre (k,m) I P)) /\
       ring_sub (completion_fibre (k,m) I P)
        (ring_1 (completion_fibre (k,m) I P))
        (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) =
       (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P2
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) /\
       ring_add (completion_fibre (k,m) I P)
        (ring_mul (completion_fibre (k,m) I P)
          (completion_fibre_hom (k,m) I P w)
          (RESTRICTION (prime_fibre (k,m) I P)
            (\Q. if Q = P1
                 then ring_1 (fraction_ring(adic_completion_ring
                                             (ring_of_integers m) Q))
                 else ring_0 (fraction_ring(adic_completion_ring
                                             (ring_of_integers m) Q)))))
        (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P2
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q)))) =
       semilocal_idele (k,m) I P (theta_local_idele (k,m) P P1 w) /\
       ring_add (completion_fibre (k,m) I P)
        (RESTRICTION (prime_fibre (k,m) I P)
          (\Q. if Q = P1
               then ring_1 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))
               else ring_0 (fraction_ring(adic_completion_ring
                                           (ring_of_integers m) Q))))
        (ring_mul (completion_fibre (k,m) I P)
          (completion_fibre_hom (k,m) I P w)
          (RESTRICTION (prime_fibre (k,m) I P)
            (\Q. if Q = P2
                 then ring_1 (fraction_ring(adic_completion_ring
                                             (ring_of_integers m) Q))
                 else ring_0 (fraction_ring(adic_completion_ring
                                             (ring_of_integers m) Q))))) =
       semilocal_idele (k,m) I P (theta_local_idele (k,m) P P2 w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P1:A->bool) IN prime_fibre (k:A ring,m:A ring) I P /\
    P2 IN prime_fibre (k,m) I P`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[prime_fibre; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `P1:A->bool`; `P2:A->bool`]
    WPLC_PRIME_FIBRE_QUADRATIC_TWO) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[prime_fibre] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `P1:A->bool`] WPLC_FIBRE_LOCAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `P2:A->bool`] WPLC_FIBRE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN
   `adic_completion_field_hom (ring_of_integers(k:A ring),ring_of_integers m)
      I P P1 w IN
    ring_carrier(fraction_ring(adic_completion_ring
                                (ring_of_integers(m:A ring)) P1)) /\
    adic_completion_field_hom (ring_of_integers k,ring_of_integers m)
      I P P2 w IN
    ring_carrier(fraction_ring(adic_completion_ring
                                (ring_of_integers m) P2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `fraction_ring(adic_completion_ring
                               (ring_of_integers(k:A ring)) P)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_1(fraction_ring(adic_completion_ring
                            (ring_of_integers(m:A ring)) P1)) =
      ring_0(fraction_ring(adic_completion_ring (ring_of_integers m) P1))) /\
    ~(ring_0(fraction_ring(adic_completion_ring
                            (ring_of_integers(m:A ring)) P2)) =
      ring_1(fraction_ring(adic_completion_ring (ring_of_integers m) P2))) /\
    ~(P2:A->bool = P1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[completion_fibre; completion_fibre_hom; semilocal_idele;
              theta_local_idele; prime_fibre; SND] THEN
  ASM_REWRITE_TAC[PRODUCT_RING; RING_SUB_PRODUCT_RING;
                  RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION_EXTENSION;
                  FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO;
               RING_MUL_RZERO; RING_ADD_LZERO; RING_ADD_RZERO;
               RING_SUB_REFL; RING_SUB_RZERO]);;

let WEIL_FIBRE_INERT = prove
 (`!(k:A ring) (m:A ring) P Q0 x.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
   extension_degree (k,m) I = 2 /\
   prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
   prime_ideal (ring_of_integers m) Q0 /\ IMAGE I P SUBSET Q0 /\
   (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
        ==> Q = Q0) /\
   x IN ring_carrier (completion_fibre (k,m) I P) /\
   algebra_norm
    (fraction_ring(adic_completion_ring (ring_of_integers k) P),
     completion_fibre (k,m) I P)
    (completion_fibre_hom (k,m) I P) x =
   ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
   ==> x = ring_0 (completion_fibre (k,m) I P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime_fibre (k:A ring,m:A ring) I P = {Q0}` ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM; IN_SING] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `Q0:A->bool`] WPLC_FIBRE_LOCAL) THEN
  ASM_REWRITE_TAC[IN_SING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    WFIB_FIBRE_NORM_TRACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[RING_PRODUCT_SING; ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  UNDISCH_TAC
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    ring_carrier(completion_fibre (k:A ring,m:A ring) I P)` THEN
  ASM_REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  EXISTS_TAC `{Q0:A->bool}` THEN
  EXISTS_TAC
   `\Q:A->bool. ring_carrier(fraction_ring(adic_completion_ring
                                             (ring_of_integers(m:A ring)) Q))`
  THEN
  ASM_REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RING_0; FORALL_IN_INSERT;
                  NOT_IN_EMPTY] THEN
  REWRITE_TAC[RESTRICTION; IN_SING] THEN
  MP_TAC(ISPECL
   [`adic_completion_field_hom (ring_of_integers(k:A ring),ring_of_integers m)
       I P Q0`;
    `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers(m:A ring)) Q0)`;
    `n:num`;
    `g:num->(num->A->bool)#(num->A->bool)->bool`;
    `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q0`]
   ALGEBRA_NORM_EQ_0_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    cartesian_product {Q0}
     (\i. ring_carrier(fraction_ring(adic_completion_ring
                                      (ring_of_integers(m:A ring)) i)))` THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The uniformizer of the Hecke generator (the element w is unique)          *)
(* and the representatives of the integers modulo P.                         *)
(* ------------------------------------------------------------------------- *)

let WEIL_FIBRE_UNIFORMIZER = prove
 (`!(k:A ring) P.
   number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
   ==> (?w. w IN ring_carrier (fraction_ring(adic_completion_ring
       (ring_of_integers k) P)) /\ finite_gl_embedding k (local_gl_embedding
       (ring_of_integers k) P (ring_mat2 w (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) P))) (ring_0
       (fraction_ring(adic_completion_ring (ring_of_integers k) P))) (ring_1
       (fraction_ring(adic_completion_ring (ring_of_integers k) P))))) =
       hecke_generator k P) /\
       (!w. w IN ring_carrier (fraction_ring(adic_completion_ring
           (ring_of_integers k) P)) /\ finite_gl_embedding k
           (local_gl_embedding (ring_of_integers k) P (ring_mat2 w (ring_0
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)))
           (ring_0 (fraction_ring(adic_completion_ring (ring_of_integers k)
           P))) (ring_1 (fraction_ring(adic_completion_ring (ring_of_integers
           k) P))))) = hecke_generator k P
            ==> adic_completion_abs (ring_of_integers k) P w = inv(&(ideal_norm
                (ring_of_integers k) P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[hecke_generator] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_VALUATION_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  SPEC_TAC(`@w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
               dedekind_valuation (ring_of_integers k,k) I P w = (&1:int)`,
           `u:A`) THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `u:A`] WPLC_PRIME_ELEMENT_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [EXISTS_TAC `finite_adele_map (ring_of_integers (k:A ring),(k:A ring)) I
       (u:A) P` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:(num->A->bool)#(num->A->bool)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map SND :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 ->
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x
       (P:A->bool))
     :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 ->
         ((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let WPLC_HECKE_UNIFORMIZER_UNIQUE = prove
 (`!(k:A ring) P w w'.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P
           (ring_mat2 w (ring_0(fraction_ring(adic_completion_ring
               (ring_of_integers k) P)))
               (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
               P)))
                      (ring_1(fraction_ring(adic_completion_ring
                          (ring_of_integers k) P))))) =
        hecke_generator k P /\
        finite_gl_embedding k
         (local_gl_embedding (ring_of_integers k) P
           (ring_mat2 w' (ring_0(fraction_ring(adic_completion_ring
               (ring_of_integers k) P)))
               (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k)
               P)))
                      (ring_1(fraction_ring(adic_completion_ring
                          (ring_of_integers k) P))))) =
        hecke_generator k P
        ==> w = w'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)))) THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map SND :(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2 ->
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  REWRITE_TAC[FINITE_GL_EMBEDDING_COMPONENTS] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_map (\x:(A->bool)->(num->A->bool)#(num->A->bool)->bool. x
       (P:A->bool))
     :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2 ->
         ((num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
  ASM_SIMP_TAC[LOCAL_GL_EMBEDDING_COMPONENT; RING_OF_INTEGERS] THEN
  SIMP_TAC[RING_MAT2_EQ]);;

let WEIL_FIBRE_REPS = prove
 (`!(k:A ring) P c.
   number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       c SUBSET ring_carrier (ring_of_integers k) /\
   (!y. y IN ring_carrier (ring_of_integers k)
        ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P)
   ==> FINITE c /\
       (!b b'. b IN c /\ b' IN c /\ finite_adele_map (ring_of_integers k,k) I b
           P = finite_adele_map (ring_of_integers k,k) I b' P ==> b = b') /\
       (!b. b IN c
            ==> finite_adele_map (ring_of_integers k,k) I b P IN ring_carrier
                (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
                adic_completion_abs (ring_of_integers k) P (finite_adele_map
                    (ring_of_integers k,k) I b P) <= &1) /\
       (!x. x IN ring_carrier (fraction_ring(adic_completion_ring
           (ring_of_integers k) P)) /\ adic_completion_abs (ring_of_integers k)
           P x <= &1
            ==> ?!b. b IN IMAGE (\b. finite_adele_map (ring_of_integers k,k) I
                b P) c /\
                     adic_completion_abs (ring_of_integers k) P (ring_sub
                         (fraction_ring(adic_completion_ring (ring_of_integers
                         k) P)) x b) < &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] WPLC_COMPLETION_MAP_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2)
      THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ideal_norm (ring_of_integers(k:A ring)) P = 0) /\
                ~(P = {ring_0(ring_of_integers(k:A ring))})`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier(ring_of_integers k) ==> b IN ring_carrier k`
  ASSUME_TAC THENL
   [MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A. b IN c ==> b IN ring_carrier(ring_of_integers k) /\
                     b IN ring_carrier k`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC WPLC_RESIDUE_REPRESENTATIVES_FINITE THEN
    MAP_EVERY EXISTS_TAC [`ring_of_integers(k:A ring)`; `P:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ASM_MESON_TAC[];
    X_GEN_TAC `b:A` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `b:A`] WPLC_ADIC_ABS_INTEGER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXISTS_IN_IMAGE] THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
        `x:(num->A->bool)#(num->A->bool)->bool`]
      WPLC_ADIC_INTEGER_APPROX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `!y:A. y IN ring_carrier (ring_of_integers k)
            ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P` THEN
    DISCH_THEN(MP_TAC o SPEC `y:A`) THEN
    ASM_REWRITE_TAC[EXISTS_UNIQUE_THM; RING_OF_INTEGERS] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:A` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
         ring)) P)) x (finite_adele_map (ring_of_integers k,k) I b P) =
      ring_add (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) P)) x
           (finite_adele_map (ring_of_integers k,k) I y P))
       (finite_adele_map (ring_of_integers k,k) I (ring_sub k y b) P)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (x:C) b =
        ring_add r (ring_sub r x y) (ring_sub r y b)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                   `ring_sub (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) P)) x (finite_adele_map
                       (ring_of_integers k,k) I y P)`;
                   `finite_adele_map (ring_of_integers (k:A ring),(k:A ring)) I
                       (ring_sub k y b) P`]
      ADIC_COMPLETION_ABS_ADD_LE) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_sub k (y:A) b`]
      WPLC_ADIC_ABS_INTEGER) THEN
    SUBGOAL_THEN `ring_sub k (y:A) b IN ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `y:A`; `b:A`]
        RING_SUB) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a1:A` THEN DISCH_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `a2:A` THEN DISCH_TAC THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `ring_sub k (a1:A) a2 IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `a1:A`; `a2:A`]
      RING_SUB) THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (a1:A) a2 IN P` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `ring_sub k (a1:A) a2`]
      WPLC_ADIC_ABS_INTEGER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub (fraction_ring(adic_completion_ring (ring_of_integers (k:A
         ring)) P)) (finite_adele_map (ring_of_integers k,k) I a1 P)
         (finite_adele_map (ring_of_integers k,k) I a2 P) =
      ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) P))
       (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) P)) x
           (finite_adele_map (ring_of_integers k,k) I a2 P))
       (ring_sub (fraction_ring(adic_completion_ring (ring_of_integers k) P)) x
           (finite_adele_map (ring_of_integers k,k) I a1 P))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (a:C) b =
        ring_sub r (ring_sub r x b) (ring_sub r x a)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`;
                   `ring_sub (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) P)) x (finite_adele_map
                       (ring_of_integers k,k) I a2 P)`;
                   `ring_sub (fraction_ring(adic_completion_ring
                       (ring_of_integers (k:A ring)) P)) x (finite_adele_map
                       (ring_of_integers k,k) I a1 P)`]
      ADIC_COMPLETION_ABS_SUB_LE) THEN
    ASM_SIMP_TAC[RING_SUB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC
   `!y:A. y IN ring_carrier (ring_of_integers k)
          ==> ?!b. b IN c /\ ring_sub (ring_of_integers k) y b IN P` THEN
  DISCH_THEN(MP_TAC o SPEC `a1:A`) THEN
  ASM_SIMP_TAC[EXISTS_UNIQUE_THM; RING_OF_INTEGERS] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[RING_SUB_REFL] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    IN_RING_IDEAL_0) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The self-dual Haar measure of the fibre: a Haar measure exists,           *)
(* the datum of weilfibre.ml holds for it, and WEIL_SELFDUAL_EXISTS          *)
(* of weillattice.ml rescales it.                                            *)
(* ------------------------------------------------------------------------- *)

let WEIL_FIBRE_HAAR_EXISTS = prove
 (`!(k:A ring) (m:A ring) P p0.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ p0 IN ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
       adic_completion_abs (ring_of_integers k) P p0 = inv(&(ideal_norm
       (ring_of_integers k) P))
   ==> ?mu. haar_measure (ring_additive_group (completion_fibre (k,m) I P))
       (product_topology (prime_fibre (k,m) I P) (\Q.
       adic_completion_field_topology (ring_of_integers m) Q)) mu /\
       weil_selfdual (fraction_ring(adic_completion_ring (ring_of_integers k)
       P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
       P,adic_completion_abs (ring_of_integers k) P,p0,standard_local_character
       k P,mu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    WPLC_HAAR_MEASURE_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
      measure_space`) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
      `p0:(num->A->bool)#(num->A->bool)->bool`;
                 `mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     measure_space`]
    WEIL_DATUM_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `completion_fibre ((k:A ring),(m:A ring)) I P`;
    `completion_fibre_hom ((k:A ring),(m:A ring)) I P`; `adic_completion_abs
        (ring_of_integers (k:A ring)) P`;
    `p0:(num->A->bool)#(num->A->bool)->bool`; `standard_local_character (k:A
        ring) P`; `mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
        measure_space`;
    `additive_character_level (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) P),adic_completion_abs (ring_of_integers
        (k:A ring)) P,p0) (standard_local_character (k:A ring) P)`;
        `product_topology (prime_fibre ((k:A ring),(m:A ring)) I P) (\Q.
        adic_completion_field_topology (ring_of_integers (m:A ring)) Q)`]
   WEIL_SELFDUAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `measure_scale c
      (mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space)`
      THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_datum] o
    check (fun th -> can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "measure_scale")) (concl th))) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The unramified case: if the standard character has level 0 and all        *)
(* primes over P have ramification index 1, the integers of the fibre        *)
(* are their own dual. First for a Haar measure, where the datum of          *)
(* weilfibre.ml is available, then for any measure.                          *)
(* ------------------------------------------------------------------------- *)

let WPLC_FIBRE_UNRAMIFIED_HAAR = prove
 (`!(k:A ring) (m:A ring) P p0 mu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        p0 IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)) /\ adic_completion_abs (ring_of_integers k) P p0 =
            inv(&(ideal_norm (ring_of_integers k) P)) /\
        haar_measure (ring_additive_group (completion_fibre (k,m) I P))
            (product_topology (prime_fibre (k,m) I P) (\Q.
            adic_completion_field_topology (ring_of_integers m) Q))
          mu /\
        additive_character_level (fraction_ring(adic_completion_ring
            (ring_of_integers k) P),adic_completion_abs (ring_of_integers k)
            P,p0) (standard_local_character k P) = &0 /\
        (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
             ==> ramification_index
                   (ring_of_integers k,ring_of_integers m) I Q = 1)
        ==> weil_dual ((fraction_ring(adic_completion_ring (ring_of_integers k)
            P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
            P,adic_completion_abs (ring_of_integers k)
            P,p0,standard_local_character k P,mu)) (weil_ball
            ((fraction_ring(adic_completion_ring (ring_of_integers k)
            P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
            P,adic_completion_abs (ring_of_integers k)
            P,p0,standard_local_character k P,mu)) (&0)) =
            weil_ball ((fraction_ring(adic_completion_ring (ring_of_integers k)
                P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
                P,adic_completion_abs (ring_of_integers k)
                P,p0,standard_local_character k P,mu)) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
      `p0:(num->A->bool)#(num->A->bool)->bool`;
                 `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     measure_space`]
    WEIL_DATUM_COMPLETION_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(el 2 (CONJUNCTS th)) THEN MP_TAC(el 0 (CONJUNCTS th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[weil_dual; th] THEN
    MP_TAC(GEN_REWRITE_RULE LAND_CONV [weil_ball] th)) THEN
  REWRITE_TAC[INT_MUL_RZERO; REAL_ZPOW_0] THEN
  GEN_REWRITE_TAC LAND_CONV [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "ball") THEN
  SUBGOAL_THEN
   `!u. u IN cartesian_product (prime_fibre ((k:A ring),(m:A ring)) I P) (\Q.
       IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers (m:A
       ring)) Q) {a | ring_regular (adic_completion_ring (ring_of_integers (m:A
       ring)) Q) a}) (ring_carrier(adic_completion_ring (ring_of_integers (m:A
       ring)) Q)))
        ==> u IN ring_carrier(completion_fibre (k,m) I P) /\
            adic_completion_abs (ring_of_integers k) P (algebra_trace
                (fraction_ring(adic_completion_ring (ring_of_integers k)
                P),completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P)
                u) <= &1`
  ASSUME_TAC THENL
   [REMOVE_THEN "ball" (fun th -> SMT_TAC[th]); ALL_TAC] THEN
  REMOVE_THEN "ball" (K ALL_TAC) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_CASES_TAC `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
      ring_carrier(completion_fibre ((k:A ring),(m:A ring)) I P)`
  THENL [ASM_REWRITE_TAC[]; ASM_SMT_TAC[]] THEN
  MP_TAC(GEN `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` (ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `completion_fibre ((k:A ring),(m:A ring)) I P`;
    `completion_fibre_hom ((k:A ring),(m:A ring)) I P`; `adic_completion_abs
        (ring_of_integers (k:A ring)) P`;
    `p0:(num->A->bool)#(num->A->bool)->bool`; `standard_local_character (k:A
        ring) P`; `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
        measure_space`;
    `&0:int`; `product_topology (prime_fibre ((k:A ring),(m:A ring)) I P) (\Q.
        adic_completion_field_topology (ring_of_integers (m:A ring)) Q)`;
    `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        WPLC_WEIL_POLAR_TRACE)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = algebra_trace (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) P),completion_fibre ((k:A ring),(m:A ring))
      I P) (completion_fibre_hom ((k:A ring),(m:A ring)) I P) y` THEN
  ABBREV_TAC
   `t = ring_sub (completion_fibre ((k:A ring),(m:A ring)) I P)
         (completion_fibre_hom (k,m) I P c) y` THEN
  DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC(SPEC
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_THEN(LABEL_TAC "pol") THEN
  SUBGOAL_THEN
   `!Q. Q IN prime_fibre ((k:A ring),(m:A ring)) I P
        ==> (t:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q =
            ring_sub (fraction_ring(adic_completion_ring (ring_of_integers m)
                Q)) (adic_completion_field_hom (ring_of_integers
                k,ring_of_integers m) I P Q c) (y Q) /\
            adic_completion_field_hom (ring_of_integers k,ring_of_integers m) I
                P Q c IN ring_carrier(fraction_ring(adic_completion_ring
                (ring_of_integers m) Q)) /\
            y Q IN ring_carrier(fraction_ring(adic_completion_ring
                (ring_of_integers m) Q))`
  (LABEL_TAC "comp") THENL
   [X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                   `Q:A->bool`] WPLC_FIBRE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "t" THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; RING_SUB_PRODUCT_RING;
                completion_fibre_hom] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) P)` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
           ring_carrier(completion_fibre ((k:A ring),(m:A ring)) I P)` THEN
      REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                  IN_CARTESIAN_PRODUCT] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN cartesian_product (prime_fibre ((k:A ring),(m:A ring)) I P) (\Q.
       IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers (m:A
       ring)) Q) {a | ring_regular (adic_completion_ring (ring_of_integers (m:A
       ring)) Q) a}) (ring_carrier(adic_completion_ring (ring_of_integers (m:A
       ring)) Q)))
        ==> standard_local_character k P (weil_polar
            ((fraction_ring(adic_completion_ring (ring_of_integers k)
            P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
            P,adic_completion_abs (ring_of_integers k)
            P,p0,standard_local_character k P,mu)) x y) =
            cproduct (prime_fibre (k,m) I P)
             (\Q. standard_local_character m Q (ring_mul
                 (fraction_ring(adic_completion_ring (ring_of_integers m) Q))
                 (x Q) ((t:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                 Q)))`
  (fun th -> SIMP_TAC[th]) THENL
   [X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC
       THEN
    SUBGOAL_THEN
     `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
         ring_carrier(completion_fibre ((k:A ring),(m:A ring)) I P)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "pol" (MP_TAC o SPEC
        `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o el 2 o CONJUNCTS) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
      `ring_mul (completion_fibre ((k:A ring),(m:A ring)) I P) x
          (t:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     WPLC_FIBRE_CHARACTER_TRACE) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
       `p0:(num->A->bool)#(num->A->bool)->bool`;
    `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
        WPLC_FIBRE_DUAL_COMPONENTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
         `c:(num->A->bool)#(num->A->bool)->bool`;
      `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] WPLC_INTS_SHIFT)
          THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `Q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC(RING_RULE
     `(y:C) = ring_sub r a (ring_sub r a y)`) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
         `c:(num->A->bool)#(num->A->bool)->bool`;
      `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
          `t:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] WPLC_INTS_SHIFT)
          THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    USE_THEN "comp" (MP_TAC o SPEC `Q:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[]]);;

let WEIL_FIBRE_UNRAMIFIED = prove
 (`!(k:A ring) (m:A ring) P p0 mu.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ p0 IN ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
       adic_completion_abs (ring_of_integers k) P p0 = inv(&(ideal_norm
       (ring_of_integers k) P)) /\ additive_character_level
       (fraction_ring(adic_completion_ring (ring_of_integers k)
       P),adic_completion_abs (ring_of_integers k) P,p0)
       (standard_local_character k P) = &0 /\
   (!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q ==>
       ramification_index (ring_of_integers k,ring_of_integers m) I Q = 1)
   ==> weil_dual (fraction_ring(adic_completion_ring (ring_of_integers k)
       P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
       P,adic_completion_abs (ring_of_integers k) P,p0,standard_local_character
       k P,mu) (weil_ball (fraction_ring(adic_completion_ring (ring_of_integers
       k) P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
       P,adic_completion_abs (ring_of_integers k) P,p0,standard_local_character
       k P,mu) (&0)) = weil_ball (fraction_ring(adic_completion_ring
       (ring_of_integers k) P),completion_fibre (k,m) I P,completion_fibre_hom
       (k,m) I P,adic_completion_abs (ring_of_integers k)
       P,p0,standard_local_character k P,mu) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    WPLC_HAAR_MEASURE_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
      measure_space`) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
      `p0:(num->A->bool)#(num->A->bool)->bool`;
                 `mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     measure_space`]
    WPLC_FIBRE_UNRAMIFIED_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[weil_dual; weil_polar; weil_ball]);;

(* ------------------------------------------------------------------------- *)
(* The local character of a Hecke character on the units of the fibre.       *)
(* The components of an element of the ball of radius c lie in the           *)
(* c-th powers of the maximal ideals (the scaling clause of                  *)
(* WEIL_BALL_LATTICE of weillattice.ml); a Hecke character admits a          *)
(* modulus, which gives the conductor clause, first for a Haar               *)
(* measure and then for any measure.                                         *)
(* ------------------------------------------------------------------------- *)

let WPLC_FIBRE_BALL_COMPONENTS = prove
 (`!(k:A ring) (m:A ring) P p0 mu c z Q.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        p0 IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)) /\ adic_completion_abs (ring_of_integers k) P p0 =
            inv(&(ideal_norm (ring_of_integers k) P)) /\
        haar_measure (ring_additive_group (completion_fibre (k,m) I P))
            (product_topology (prime_fibre (k,m) I P) (\Q.
            adic_completion_field_topology (ring_of_integers m) Q))
          mu /\
        z IN weil_ball ((fraction_ring(adic_completion_ring (ring_of_integers
            k) P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
            P,adic_completion_abs (ring_of_integers k)
            P,p0,standard_local_character k P,mu)) (&c) /\
        Q IN prime_fibre (k,m) I P
        ==> z Q IN IMAGE (ring_fractionate (adic_completion_ring
            (ring_of_integers m) Q) {a | ring_regular (adic_completion_ring
            (ring_of_integers m) Q) a}) (ideal_pow (adic_completion_ring
            (ring_of_integers m) Q) (ideal_generated (adic_completion_ring
            (ring_of_integers m) Q) (IMAGE (adic_completion_ring_map
            (ring_of_integers m) Q) Q)) c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `P:A->bool`;
      `p0:(num->A->bool)#(num->A->bool)->bool`;
                 `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
                     measure_space`]
    WEIL_DATUM_COMPLETION_FIBRE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
       `completion_fibre ((k:A ring),(m:A ring)) I P`;
    `completion_fibre_hom ((k:A ring),(m:A ring)) I P`; `adic_completion_abs
        (ring_of_integers (k:A ring)) P`;
    `p0:(num->A->bool)#(num->A->bool)->bool`; `standard_local_character (k:A
        ring) P`; `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool)
        measure_space`;
    `additive_character_level (fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) P),adic_completion_abs (ring_of_integers
        (k:A ring)) P,p0) (standard_local_character (k:A ring) P)`;
        `product_topology (prime_fibre ((k:A ring),(m:A ring)) I P) (\Q.
        adic_completion_field_topology (ring_of_integers (m:A ring)) Q)`]
   WEIL_BALL_LATTICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "scale" o el 6 o CONJUNCTS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [weil_datum] o
    check (fun th -> can (find_term (fun t -> is_const t &&
                       fst(dest_const t) = "weil_datum")) (concl th))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE
                (el 1 (CONJUNCTS th))) THEN
    ASSUME_TAC(el 3 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 12 (CONJUNCTS th))) THEN
  ABBREV_TAC `a = ring_pow (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) P)) p0 c` THEN
  SUBGOAL_THEN
   `a IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) P)) /\
    ~(a = ring_0(fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) P))) /\
    adic_completion_abs (ring_of_integers (k:A ring)) P a = adic_completion_abs
        (ring_of_integers k) P p0 zpow &c`
  STRIP_ASSUME_TAC THENL
   [WPLC_EXPAND_TAC "a" THEN
    SUBGOAL_THEN `~(p0 = ring_0(fraction_ring(adic_completion_ring
        (ring_of_integers (k:A ring)) P)))` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `&0 < adic_completion_abs (ring_of_integers (k:A ring)) P
          (ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
          THEN
      REWRITE_TAC[ADIC_COMPLETION_ABS_0; REAL_LT_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) P)`; `adic_completion_abs (ring_of_integers (k:A ring)) P`;
                   `p0:(num->A->bool)#(num->A->bool)->bool`; `c:num`]
                       ABSOLUTE_VALUE_POW) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0; REAL_ZPOW_NUM; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(completion_fibre ((k:A ring),(m:A ring)) I P)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       weil_ball ((fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) P),completion_fibre ((k:A ring),(m:A ring)) I
       P,completion_fibre_hom ((k:A ring),(m:A ring)) I P,adic_completion_abs
       (ring_of_integers (k:A ring)) P,p0,standard_local_character (k:A ring)
       P,mu)) (&c)` THEN
    REWRITE_TAC[weil_ball; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `x = ring_mul (completion_fibre ((k:A ring),(m:A ring)) I P)
         (completion_fibre_hom (k,m) I P (ring_inv
             (fraction_ring(adic_completion_ring (ring_of_integers k) P)) a))
             (z:(A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  SUBGOAL_THEN
   `(x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(completion_fibre ((k:A ring),(m:A ring)) I P) /\
    ring_mul (completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P a) x
        = z`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_inv (fraction_ring(adic_completion_ring (ring_of_integers (k:A
         ring)) P)) a IN ring_carrier(fraction_ring(adic_completion_ring
         (ring_of_integers k) P)) /\
      completion_fibre_hom (k,(m:A ring)) I P a IN
          ring_carrier(completion_fibre (k,m) I P) /\
      completion_fibre_hom (k,m) I P (ring_inv
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) a) IN
      ring_carrier(completion_fibre (k,m) I P) /\
      ring_mul (completion_fibre (k,m) I P) (completion_fibre_hom (k,m) I P a)
       (completion_fibre_hom (k,m) I P (ring_inv
           (fraction_ring(adic_completion_ring (ring_of_integers k) P)) a)) =
           ring_1(completion_fibre (k,m) I P)`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT
       `a /\ (a ==> b /\ c /\ d) ==> a /\ b /\ c /\ d`) THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_INV]; DISCH_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th);
                       GSYM(MATCH_MP RING_HOMOMORPHISM_1 th);
                       FIELD_MUL_RINV])];
      ALL_TAC] THEN
    WPLC_EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC; RING_MUL_LID];
    ALL_TAC] THEN
  USE_THEN "scale" (MP_TAC o SPECL
   [`a:(num->A->bool)#(num->A->bool)->bool`;
       `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`; `&c:int`; `&0:int`])
       THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ADD_RID] THEN
  REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:A->bool` o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(z:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q =
    ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (m:A ring))
        Q))
     (adic_completion_field_hom (ring_of_integers (k:A ring),ring_of_integers
         m) I P Q a) ((x:(A->bool)->(num->A->bool)#(num->A->bool)->bool) Q)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                   `Q:A->bool`] WPLC_FIBRE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [SYM th]) THEN
    REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; PRODUCT_RING;
                completion_fibre_hom] THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  EXPAND_TAC "a" THEN MATCH_MP_TAC WPLC_HOM_POW_IDEAL THEN
  ASM_REWRITE_TAC[]);;

let WPLC_FIBRE_CHARACTER_HAAR = prove
 (`!(k:A ring) (m:A ring) chi P p0 mu.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        p0 IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
            k) P)) /\ adic_completion_abs (ring_of_integers k) P p0 =
            inv(&(ideal_norm (ring_of_integers k) P)) /\
        haar_measure (ring_additive_group (completion_fibre (k,m) I P))
            (product_topology (prime_fibre (k,m) I P) (\Q.
            adic_completion_field_topology (ring_of_integers m) Q))
          mu /\
        hecke_character m chi
        ==> ?c. 1 <= c /\
                !x. x IN semilocal_integral_units (k,m) I P /\
                    ring_sub (completion_fibre (k,m) I P) x (ring_1
                        (completion_fibre (k,m) I P)) IN
                    weil_ball ((fraction_ring(adic_completion_ring
                        (ring_of_integers k) P),completion_fibre (k,m) I
                        P,completion_fibre_hom (k,m) I P,adic_completion_abs
                        (ring_of_integers k) P,p0,standard_local_character k
                        P,mu)) (&c)
                    ==> semilocal_character (k,m) I chi P x = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A ring`; `chi:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `hecke_character (m:A ring) chi` THEN
    ASM_SIMP_TAC[hecke_character];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    WPLC_PRIME_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`\Q:A->bool. ideal_valuation (ring_of_integers(m:A ring)) Q mm`;
    `prime_fibre ((k:A ring),(m:A ring)) I P`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `n + 1` THEN REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN
  X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN STRIP_TAC
      THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WPLC_SEMILOCAL_UNITS) THEN
  REWRITE_TAC[semilocal_character] THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN
  X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                 `Q:A->bool`] WPLC_FIBRE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "higher_units_at")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o check (fun th ->
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "ideal_valuation")) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC HECKE_ADMITS_MODULUS_LOCAL THEN
  EXISTS_TAC `mm:A->bool` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET; RIGHT_IMP_FORALL_THM; IMP_IMP] (ISPECL
   [`ring_of_integers(m:A ring)`; `Q:A->bool`;
    `ideal_valuation (ring_of_integers(m:A ring)) Q mm`; `n + 1`]
   HIGHER_UNITS_AT_ANTIMONO)) THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC WPLC_HIGHER_UNITS_CRITERION THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `P:A->bool`;
       `p0:(num->A->bool)#(num->A->bool)->bool`;
    `mu:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`; `n +
        1`;
    `ring_sub (completion_fibre ((k:A ring),(m:A ring)) I P) x (ring_1
        (completion_fibre (k,m) I P))`;
    `Q:A->bool`] WPLC_FIBRE_BALL_COMPONENTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLETION_FIBRE_PRIME_FIBRE; RING_SUB_PRODUCT_RING;
              PRODUCT_RING] THEN
  ASM_REWRITE_TAC[RESTRICTION]);;

let WEIL_FIBRE_CHARACTER = prove
 (`!(k:A ring) (m:A ring) chi P p0 mu.
   number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
       extension_degree (k,m) I = 2 /\ prime_ideal (ring_of_integers k) P /\
       ~(P = {ring_0 k}) /\ p0 IN ring_carrier
       (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
       adic_completion_abs (ring_of_integers k) P p0 = inv(&(ideal_norm
       (ring_of_integers k) P)) /\ hecke_character m chi
   ==> (!x y. x IN semilocal_integral_units (k,m) I P /\ y IN
       semilocal_integral_units (k,m) I P
              ==> semilocal_character (k,m) I chi P (ring_mul (completion_fibre
                  (k,m) I P) x y) =
                  semilocal_character (k,m) I chi P x *
                  semilocal_character (k,m) I chi P y) /\
       (!x. x IN semilocal_integral_units (k,m) I P
            ==> ~(semilocal_character (k,m) I chi P x = Cx(&0))) /\
       (?c. 1 <= c /\
            !x. x IN semilocal_integral_units (k,m) I P /\
                ring_sub (completion_fibre (k,m) I P) x (ring_1
                    (completion_fibre (k,m) I P)) IN weil_ball
                    (fraction_ring(adic_completion_ring (ring_of_integers k)
                    P),completion_fibre (k,m) I P,completion_fibre_hom (k,m) I
                    P,adic_completion_abs (ring_of_integers k)
                    P,p0,standard_local_character k P,mu) (&c)
                ==> semilocal_character (k,m) I chi P x = Cx(&1)) /\
       ((!Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q ==>
           hecke_unramified_at m chi Q)
        ==> !x. x IN semilocal_integral_units (k,m) I P
                ==> semilocal_character (k,m) I chi P x = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
    WPLC_PRIME_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SEMILOCAL_CHARACTER_MUL THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[WPLC_SEMILOCAL_UNITS];
    X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN DISCH_TAC
        THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WPLC_SEMILOCAL_UNITS) THEN
    ASM_SIMP_TAC[semilocal_character; CPRODUCT_EQ_0] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`;
                   `Q:A->bool`] WPLC_FIBRE_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m:A ring`; `chi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
        `Q:A->bool`]
      HECKE_LOCAL_CHARACTER_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING;
                    SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `m:A ring`; `I:A->A`; `P:A->bool`]
      WPLC_HAAR_MEASURE_COMPLETION_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC
        `mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`)
        THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
         `P:A->bool`;
      `p0:(num->A->bool)#(num->A->bool)->bool`;
          `mu0:((A->bool)->(num->A->bool)#(num->A->bool)->bool) measure_space`]
     WPLC_FIBRE_CHARACTER_HAAR) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[weil_ball];
    DISCH_TAC THEN X_GEN_TAC `x:(A->bool)->(num->A->bool)#(num->A->bool)->bool`
        THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WPLC_SEMILOCAL_UNITS) THEN
    REWRITE_TAC[semilocal_character] THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN
    X_GEN_TAC `Q:A->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:A->bool` o check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "hecke_unramified_at")) (concl th))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(Q:A->bool) IN prime_fibre ((k:A ring),(m:A ring)) I P` THEN
      REWRITE_TAC[prime_fibre; IN_ELIM_THM];
      REWRITE_TAC[hecke_unramified_at] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The level of the standard character is 0 at almost all primes: it         *)
(* is 0 over the rational field and does not change at the primes            *)
(* unramified over it.                                                       *)
(* ------------------------------------------------------------------------- *)

let WEIL_FIBRE_LEVEL_FINITE = prove
 (`!(k:A ring).
   number_field k
   ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
       ?p0. p0 IN ring_carrier (fraction_ring(adic_completion_ring
       (ring_of_integers k) P)) /\ adic_completion_abs (ring_of_integers k) P
       p0 = inv(&(ideal_norm (ring_of_integers k) P)) /\
       ~(additive_character_level (fraction_ring(adic_completion_ring
       (ring_of_integers k) P),adic_completion_abs (ring_of_integers k) P,p0)
       (standard_local_character k P) = &0)}`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `k:A ring`]
    PRIME_SUBFIELD_HOMOMORPHISM_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_REAL_RING; NUMBER_FIELD_IMP_FIELD; REAL_RING_CHAR] THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN SIMP_TAC[number_field];
    REWRITE_TAC[GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ]] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:real->A`) THEN
  ASSUME_TAC NUMBER_FIELD_RATIONAL_FIELD_COMPAT THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
    FINITE_RAMIFIED) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE
     (\p. {P | prime_ideal (ring_of_integers (k:A ring)) P /\
               IMAGE (h:real->A) p SUBSET P})
     {p | prime_ideal (ring_of_integers rational_field) p /\
          ~(p = {ring_0 rational_field}) /\
          ~(unramified
             (ring_of_integers rational_field,ring_of_integers k) h p)})` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    X_GEN_TAC `p:real->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`;
                   `p:real->bool`] NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [SUBSET] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  X_GEN_TAC `P:A->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p0:(num->A->bool)#(num->A->bool)->bool` STRIP_ASSUME_TAC)))
       THEN
  EXISTS_TAC
   `{x | x IN ring_carrier(ring_of_integers rational_field) /\
         (h:real->A) x IN P}` THEN
  MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`; `P:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_CONTRACTION) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  ABBREV_TAC
   `p = {x | x IN ring_carrier(ring_of_integers rational_field) /\
             (h:real->A) x IN P}` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[unramified] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rational_field`; `p:real->bool`]
    WPLC_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q0:(num->real->bool)#(num->real->bool)->bool`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`rational_field`; `k:A ring`; `h:real->A`; `p:real->bool`; `P:A->bool`;
    `adic_completion_abs (ring_of_integers rational_field) (p:real->bool)`;
        `q0:(num->real->bool)#(num->real->bool)->bool`;
    `adic_completion_abs (ring_of_integers (k:A ring)) P`;
        `p0:(num->A->bool)#(num->A->bool)->bool`]
   ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_UNRAMIFIED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[adic_completion_abs]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_of_integers rational_field`; `p:real->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers rational_field)
        (p:real->bool))`;
    `adic_completion_abs (ring_of_integers rational_field) (p:real->bool)`;
        `q0:(num->real->bool)#(num->real->bool)->bool`]
   ADDITIVE_CHARACTER_LEVEL_STANDARD_LOCAL_CHARACTER_RATIONAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN REWRITE_TAC[adic_completion_abs];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := weilplaces_saved_interface;;

