(* ========================================================================= *)
(* The functional equation of the completed abelian Artin L-series over a    *)
(* totally complex number field, from Tate's global zeta integral.           *)
(*                                                                           *)
(* Let l / k be an extension of number fields, Galois through h with abelian *)
(* Galois group, k totally complex, and psi a nontrivial homomorphism from   *)
(* galois_group(k,l) h to C^x that is ramified at some prime. With f the     *)
(* conductor of psi and A = |disc k| N(f), the functions                     *)
(*                                                                           *)
(*   lam s  = A^(s/2) (2 (2 pi)^-s Gamma(s))^r2 L(s,psi),                    *)
(*   lam' s = A^(s/2) (2 (2 pi)^-s Gamma(s))^r2 L(s,cnj o psi)               *)
(*                                                                           *)
(* (Re s > 1; r2 the number of infinite places; L = artin_abelian_lseries)   *)
(* extend to entire functions with lam(1 - s) = W lam' s for a constant W    *)
(* that is not 0 (ARTIN_ABELIAN_COMPLETED_LSERIES_FE_TOTALLY_COMPLEX). The   *)
(* ideal f is contained in exactly the primes at which psi is ramified, and  *)
(* in no square of a prime at which the inertia order is prime to the        *)
(* residue characteristic.                                                   *)
(*                                                                           *)
(* The proof is Tate's. Let om be the idele class character of psi           *)
(* (ARTIN_HECKE_CHARACTER_PAIR, FLT/artinidele.ml), d a finite idele whose   *)
(* valuations are the conductor exponents of om, and f the ideal with these  *)
(* valuations (HECKE_CHARACTER_CONDUCTOR_IDELE). The standard function f0 is *)
(* the Gaussian exp(-pi sum |x_e|^2) times the indicator of 1 + d O^, and    *)
(* its dual g0 the same Gaussian times y |-> psi_fin(-y) on the y with       *)
(* psi_fin trivial on (d y) O^, for the standard additive character. The     *)
(* Fourier transform of f0 is c1 g0 and that of g0 is c2 f0(-.), c1, c2 > 0  *)
(* (TATE_STANDARD_PAIR_FOURIER, from FINITE_ADELE_COSET_INDICATOR_FOURIER of *)
(* FLT/tateglobal_standard.ml); both are Schwartz-Bruhat with one Gaussian   *)
(* majorant, and the sum of f0 over k is not 0. So the global zeta integral  *)
(* Z(s) = INT f0 om |.|^s is entire with                                     *)
(*                                                                           *)
(*   vol Z(1 - s) = c1 INT g0 om^-1 |.|^s          (Re s > 1)                *)
(*                                                                           *)
(* (TATE_STANDARD_ZETA_FE, from TATE_GLOBAL_ZETA_FE of                       *)
(* FLT/tateglobal_zeta.ml; om is not 1 on the ideles of norm 1 by            *)
(* FINITE_ORDER_HECKE_CHARACTER_NONTRIVIAL_NORM_ONE). The left integral is   *)
(* c ((2 pi)^-s Gamma(s))^r2 L(s,psi) with c not 0                           *)
(* (TATE_ZETA_STANDARD_EQ_LSERIES, FLT/tateglobal_euler.ml), the right one   *)
(* is c' A^s times the zeta integral of f0 against om^-1                     *)
(* (TATE_ZETA_STANDARD_DUAL), which is the same expression for cnj o psi,    *)
(* the Artin character of om^-1 (TATE_ZETA_STANDARD_DUAL_EQ_LSERIES). So     *)
(* lam s = A^(s/2) 2^r2 c^-1 Z(s). The constant c' is not 0: otherwise Z     *)
(* would vanish on Re s < 0, hence everywhere, but L(2,psi) is not 0         *)
(* (ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT,                    *)
(* FLT/artinlmul.ml).                                                        *)
(*                                                                           *)
(* ARTIN_ABELIAN_COMPLETED_LSERIES_FE_RAMIFIED is the same statement with    *)
(* the additional hypothesis that k has at least two infinite places, under  *)
(* the name and with the text that it has in FLT/rayproperfe.ml (where it    *)
(* is proved through the ray class L-functions), which this file does not    *)
(* load.                                                                     *)
(*                                                                           *)
(* General lemmas: HECKE_CHARACTER_CONDUCTOR_FINITE_SUPPORT,                 *)
(* HECKE_CHARACTER_CONDUCTOR_IDELE, TATE_STANDARD_PAIR_FOURIER,              *)
(* TATE_STANDARD_PAIR_SCHWARTZ_BRUHAT, TATE_STANDARD_PAIR_MAJORANT,          *)
(* TATE_STANDARD_SUM_NONZERO, TATE_STANDARD_ZETA_FE.                         *)
(* ========================================================================= *)

let artinfe_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/artinidele.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_zeta.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_standard.ml";;
type_invention_error := false;;
needs "FLT/tateglobal_euler.ml";;
type_invention_error := false;;
needs "FLT/thetabounds.ml";;
type_invention_error := false;;
needs "FLT/artinlmul.ml";;
type_invention_error := true;;

let artinfe_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

new_type_abbrev("afe_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("afe_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* PART 1. The conductor of a Hecke character as a finite idele and as an    *)
(* ideal.                                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The conductor exponents of a Hecke character vanish at almost all primes  *)
(* (they are bounded by the valuations of a modulus).                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_CONDUCTOR_FINITE_SUPPORT = prove
 (`!(k:A ring) (chi:afe_ad->complex).
     number_field k /\ hecke_character k chi
     ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ~(local_character_conductor (ring_of_integers k) P
                         (hecke_local_character k chi P) = 0)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:afe_ad->complex`]
    HECKE_CHARACTER_EXISTS_ADMITS_MODULUS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `hecke_character (k:A ring) (chi:afe_ad->complex)` THEN
    ASM_REWRITE_TAC[hecke_character] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `m:A->bool`]
    IDEAL_VALUATION_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `chi:afe_ad->complex`; `m:A->bool`; `P:A->bool`]
    HECKE_ADMITS_MODULUS_CONDUCTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  UNDISCH_TAC
   `~(local_character_conductor (ring_of_integers (k:A ring)) P
        (hecke_local_character k (chi:afe_ad->complex) P) = 0)` THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A finite idele d and a nonzero ideal f whose valuations are the conductor *)
(* exponents of a Hecke character; the norm of d is 1 / N(f).                *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_CONDUCTOR_IDELE = prove
 (`!(k:A ring) (chi:afe_ad->complex).
     number_field k /\ hecke_character k chi
     ==> ?(d:afe_fa) (f:A->bool).
           ring_unit (finite_adele_ring(ring_of_integers k)) d /\
           ring_ideal (ring_of_integers k) f /\ ~(f = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                ==> finite_adele_valuation (ring_of_integers k) P d =
                    &(local_character_conductor (ring_of_integers k) P
                        (hecke_local_character k chi P)) /\
                    ideal_valuation (ring_of_integers k) P f =
                    local_character_conductor (ring_of_integers k) P
                      (hecke_local_character k chi P)) /\
           finite_idele_norm (ring_of_integers k) d =
           inv(&(ideal_norm (ring_of_integers k) f))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `chi:afe_ad->complex`]
    HECKE_CHARACTER_CONDUCTOR_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `\P. local_character_conductor (ring_of_integers (k:A ring)) P
           (hecke_local_character k (chi:afe_ad->complex) P)`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:afe_fa` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `\P. local_character_conductor (ring_of_integers (k:A ring)) P
           (hecke_local_character k (chi:afe_ad->complex) P)`]
    DEDEKIND_IDEAL_PRESCRIBED_VALUATIONS) THEN
  ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`d:afe_fa`; `f:A->bool`] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC FINITE_IDELE_NORM_IDEAL THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* PART 2. The standard pair: the Gaussian tensor f0 of the indicator of     *)
(* 1 + d O^ and its dual g0, for an additive character psi with standard     *)
(* infinite part.                                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Two ring identities.                                                      *)
(* ------------------------------------------------------------------------- *)

let AFE_RING_1 = prove
 (`!r (y:A) a d z.
        y IN ring_carrier r /\ a IN ring_carrier r /\
        d IN ring_carrier r /\ z IN ring_carrier r
        ==> (ring_neg r y = ring_add r a (ring_mul r d z)
             ==> y = ring_add r (ring_neg r a)
                              (ring_mul r d (ring_neg r z))) /\
            (y = ring_add r (ring_neg r a) (ring_mul r d z)
             ==> ring_neg r y =
                 ring_add r a (ring_mul r d (ring_neg r z)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let AFE_RING_2 = prove
 (`!r (e:A) d y u.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ u IN ring_carrier r /\
        ring_mul r u (ring_mul r e d) = ring_1 r
        ==> y = ring_add r (ring_0 r)
                  (ring_mul r u (ring_mul r e (ring_mul r d y)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of f0 is c1 g0 and that of g0 is c2 f0(-.), with    *)
(* positive constants.                                                       *)
(* ------------------------------------------------------------------------- *)

let TATE_STANDARD_PAIR_FOURIER = prove
 (`!(k:A ring) m (psi:afe_ad->complex) (d:afe_fa).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> ?c1 c2.
          &0 < c1 /\ &0 < c2 /\
          !w. w IN ring_carrier(adele_ring k)
              ==> measure_integral m
                   (\v. psi(ring_neg (adele_ring k)
                              (ring_mul (adele_ring k) v w)) *
                        Cx(exp(--pi * sum (complex_embeddings k)
                                          (\e. norm(FST v e) pow 2))) *
                        (if ?z. z IN integral_finite_adeles
                                      (ring_of_integers k) /\
                                SND v =
                                ring_add
                                 (finite_adele_ring(ring_of_integers k))
                                 (ring_1
                                   (finite_adele_ring(ring_of_integers k)))
                                 (ring_mul
                                   (finite_adele_ring(ring_of_integers k))
                                   d z)
                         then Cx(&1) else Cx(&0))) =
                  Cx c1 *
                  Cx(exp(--pi * sum (complex_embeddings k)
                                    (\e. norm(FST w e) pow 2))) *
                  (if !z. z IN integral_finite_adeles(ring_of_integers k)
                          ==> psi(ring_0(infinite_adele_ring k),
                                  ring_mul
                                   (finite_adele_ring(ring_of_integers k))
                                   (ring_mul
                                     (finite_adele_ring(ring_of_integers k))
                                     d (SND w)) z) = Cx(&1)
                   then psi(ring_0(infinite_adele_ring k),
                            ring_neg (finite_adele_ring(ring_of_integers k))
                             (SND w))
                   else Cx(&0)) /\
                  measure_integral m
                   (\v. psi(ring_neg (adele_ring k)
                              (ring_mul (adele_ring k) v w)) *
                        Cx(exp(--pi * sum (complex_embeddings k)
                                          (\e. norm(FST v e) pow 2))) *
                        (if !z. z IN integral_finite_adeles
                                      (ring_of_integers k)
                                ==> psi(ring_0(infinite_adele_ring k),
                                        ring_mul
                                         (finite_adele_ring
                                           (ring_of_integers k))
                                         (ring_mul
                                           (finite_adele_ring
                                             (ring_of_integers k))
                                           d (SND v)) z) = Cx(&1)
                         then psi(ring_0(infinite_adele_ring k),
                                  ring_neg
                                   (finite_adele_ring(ring_of_integers k))
                                   (SND v))
                         else Cx(&0))) =
                  Cx c2 *
                  Cx(exp(--pi * sum (complex_embeddings k)
                        (\e. norm(FST(ring_neg (adele_ring k) w) e)
                             pow 2))) *
                  (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                          SND(ring_neg (adele_ring k) w) =
                          ring_add (finite_adele_ring(ring_of_integers k))
                           (ring_1 (finite_adele_ring(ring_of_integers k)))
                           (ring_mul
                             (finite_adele_ring(ring_of_integers k)) d z)
                   then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:afe_ad measure_space`; `psi:afe_ad->complex`;
    `d:afe_fa`;
    `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`]
   FINITE_ADELE_COSET_INDICATOR_FOURIER) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c1:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c2:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "A") (LABEL_TAC "B")) THEN
  X_GEN_TAC `w:afe_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SND(w:afe_ad) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELE_RING_CARRIER_SND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "A" (MP_TAC o SPEC `w:afe_ad`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  REMOVE_THEN "B" (MP_TAC o SPEC `w:afe_ad`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[]
   `x' = x /\ y = y' ==> x = y ==> x' = (y':complex)`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `(!x:X. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = (measure_integral m g:complex)`) THEN
    MP_TAC(ISPECL [`k:A ring`; `m:afe_ad measure_space`]
      CBDRST_HAAR_MEASURE_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    X_GEN_TAC `v:afe_ad` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `SND(v:afe_ad) IN
      ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC ADELE_RING_CARRIER_SND THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg (adele_ring k) (w:afe_ad) =
    (ring_neg (infinite_adele_ring (k:A ring)) (FST w),
     ring_neg (finite_adele_ring(ring_of_integers k)) (SND w))`
  SUBST1_TAC THENL
   [SPEC_TAC(`w:afe_ad`,`w:afe_ad`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; PROD_RING];
    ALL_TAC] THEN
  REWRITE_TAC[FST; SND] THEN
  SUBGOAL_THEN
   `sum (complex_embeddings (k:A ring))
      (\e. norm(ring_neg (infinite_adele_ring k) (FST(w:afe_ad)) e)
           pow 2) =
    sum (complex_embeddings k) (\e. norm(FST w e) pow 2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[INFINITE_ADELE_RING] THEN
    SIMP_TAC[RESTRICTION_DEFINED; NORM_NEG];
    ALL_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `z:afe_fa` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `ring_neg (finite_adele_ring(ring_of_integers (k:A ring)))
             (z:afe_fa)` THEN
  (CONJ_TAC THENL [ASM_SMT_TAC[IN_SUBRING_NEG]; ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers (k:A ring))`;
    `SND(w:afe_ad)`;
    `ring_1(finite_adele_ring(ring_of_integers (k:A ring)))`;
    `d:afe_fa`; `z:afe_fa`] AFE_RING_1) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[RING_1] THEN
     ASM_SMT_TAC[SUBRING_OF_IMP_SUBSET; SUBSET];
     ASM_SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Both functions are Schwartz-Bruhat: f0 is a Gaussian tensor, and g0 is a  *)
(* multiple of the Fourier transform of f0.                                  *)
(* ------------------------------------------------------------------------- *)

let TATE_STANDARD_PAIR_SCHWARTZ_BRUHAT = prove
 (`!(k:A ring) (psi:afe_ad->complex) (d:afe_fa).
     number_field k /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> (\x. Cx(exp(--pi * sum (complex_embeddings k)
                                (\e. norm(FST x e) pow 2))) *
              (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                      SND x =
                      ring_add (finite_adele_ring(ring_of_integers k))
                       (ring_1 (finite_adele_ring(ring_of_integers k)))
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          d z)
               then Cx(&1) else Cx(&0))) IN adelic_schwartz_bruhat k /\
         (\x. Cx(exp(--pi * sum (complex_embeddings k)
                                (\e. norm(FST x e) pow 2))) *
              (if !z. z IN integral_finite_adeles (ring_of_integers k)
                      ==> psi(ring_0(infinite_adele_ring k),
                              ring_mul
                               (finite_adele_ring(ring_of_integers k))
                               (ring_mul
                                 (finite_adele_ring(ring_of_integers k))
                                 d (SND x)) z) = Cx(&1)
               then psi(ring_0(infinite_adele_ring k),
                        ring_neg (finite_adele_ring(ring_of_integers k))
                         (SND x))
               else Cx(&0))) IN adelic_schwartz_bruhat k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT THEN
    ASM_REWRITE_TAC[PI_POS; RING_1];
    DISCH_TAC] THEN
  MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:afe_ad measure_space`) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:afe_ad measure_space`; `psi:afe_ad->complex`;
    `d:afe_fa`] TATE_STANDARD_PAIR_FOURIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "F"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:afe_ad measure_space`; `psi:afe_ad->complex`;
    `\x:afe_ad.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST x e) pow 2))) *
        (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                SND x =
                ring_add (finite_adele_ring(ring_of_integers k))
                 (ring_1 (finite_adele_ring(ring_of_integers k)))
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                    (d:afe_fa) z)
         then Cx(&1) else Cx(&0))`]
   ADELIC_FOURIER_SCHWARTZ_BRUHAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\w:afe_ad.
        Cx c1 *
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST w e) pow 2))) *
        (if !z. z IN integral_finite_adeles (ring_of_integers k)
                ==> (psi:afe_ad->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul (finite_adele_ring(ring_of_integers k))
                      (ring_mul (finite_adele_ring(ring_of_integers k))
                        (d:afe_fa) (SND w)) z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg (finite_adele_ring(ring_of_integers k)) (SND w))
         else Cx(&0))) IN adelic_schwartz_bruhat k`
  MP_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] ADELIC_SCHWARTZ_BRUHAT_EQ_ON)) THEN
    X_GEN_TAC `w:afe_ad` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "F" (MP_TAC o SPEC `w:afe_ad`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REFL_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPEC `inv(Cx c1)`
   (el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))))) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:afe_ad` THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LINV; CX_INJ; REAL_LT_IMP_NZ;
               COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* One Gaussian majorant for both: exp(-pi sum |x_e|^2) times the sum of the *)
(* indicators of 1 + d O^ and of (e d)^-1 O^, e a finite idele with the      *)
(* valuations of the different (the support of the finite part of g0).       *)
(* ------------------------------------------------------------------------- *)

let TATE_STANDARD_PAIR_MAJORANT = prove
 (`!(k:A ring) (psi:afe_ad->complex) (d:afe_fa).
     number_field k /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> ?hh. (!y. &0 <= hh y) /\
              schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                              (\y. Cx(hh y)) /\
              !x. x IN ring_carrier(adele_ring k)
                  ==> norm(Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if ?z. z IN integral_finite_adeles
                                         (ring_of_integers k) /\
                                   SND x =
                                   ring_add
                                    (finite_adele_ring(ring_of_integers k))
                                    (ring_1
                                      (finite_adele_ring(ring_of_integers k)))
                                    (ring_mul
                                      (finite_adele_ring(ring_of_integers k))
                                      d z)
                            then Cx(&1) else Cx(&0))) <=
                      exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST x e) pow 2)) *
                      hh(SND x) /\
                      norm(Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if !z. z IN integral_finite_adeles
                                         (ring_of_integers k)
                                   ==> psi(ring_0(infinite_adele_ring k),
                                           ring_mul
                                            (finite_adele_ring
                                              (ring_of_integers k))
                                            (ring_mul
                                              (finite_adele_ring
                                                (ring_of_integers k))
                                              d (SND x)) z) = Cx(&1)
                            then psi(ring_0(infinite_adele_ring k),
                                     ring_neg
                                      (finite_adele_ring(ring_of_integers k))
                                      (SND x))
                            else Cx(&0))) <=
                      exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST x e) pow 2)) *
                      hh(SND x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` FINITE_IDELE_DIFFERENT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:afe_fa` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w:afe_fa.
       w IN ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))
       ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
                 ==> (psi:afe_ad->complex)
                     (ring_0(infinite_adele_ring k),
                      ring_mul (finite_adele_ring(ring_of_integers k)) w z) =
                     Cx(&1)) <=>
            ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
            integral_finite_adeles(ring_of_integers k))`
  (LABEL_TAC "dual") THENL
   [X_GEN_TAC `w:afe_fa` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_CHARACTER_DUAL_DIFFERENT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `u:afe_fa =
    ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
      (ring_mul (finite_adele_ring(ring_of_integers k)) e d)` THEN
  SUBGOAL_THEN
   `(e:afe_fa) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring))) /\
    (d:afe_fa) IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
    ring_unit (finite_adele_ring(ring_of_integers k)) (u:afe_fa) /\
    u IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
    ring_mul (finite_adele_ring(ring_of_integers k)) u
      (ring_mul (finite_adele_ring(ring_of_integers k)) e d) =
    ring_1(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_INV; RING_UNIT_MUL;
                 RING_MUL_LINV];
    ALL_TAC] THEN
  EXISTS_TAC
   `\y:afe_fa.
      (if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
              y = ring_add (finite_adele_ring(ring_of_integers k))
                    (ring_1 (finite_adele_ring(ring_of_integers k)))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
       then &1 else &0) +
      (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
              y = ring_add (finite_adele_ring(ring_of_integers k))
                    (ring_0 (finite_adele_ring(ring_of_integers k)))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) u z)
       then &1 else &0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `!p. Cx(if p then &1 else &0) = if p then Cx(&1) else Cx(&0)`
     (fun th -> REWRITE_TAC[CX_ADD; th])
    THENL [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC TBND_SCHWARTZ_BRUHAT_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR THEN
    ASM_REWRITE_TAC[RING_1; RING_0];
    ALL_TAC] THEN
  X_GEN_TAC `x:afe_ad` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `SND(x:afe_ad) IN
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ADELE_RING_CARRIER_SND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THENL
   [REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ n <= b ==> n <= a + b`) THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[COMPLEX_NORM_CX] THEN COND_CASES_TAC THEN
    REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) e
      (ring_mul (finite_adele_ring(ring_of_integers k)) d
         (SND(x:afe_ad))) IN
    integral_finite_adeles(ring_of_integers k)`
  ASSUME_TAC THENL
   [USE_THEN "dual" (MP_TAC o SPEC
     `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
        (d:afe_fa) (SND(x:afe_ad))`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
        SND(x:afe_ad) =
        ring_add (finite_adele_ring(ring_of_integers k))
          (ring_0 (finite_adele_ring(ring_of_integers k)))
          (ring_mul (finite_adele_ring(ring_of_integers k)) (u:afe_fa) z)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [EXISTS_TAC
     `ring_mul (finite_adele_ring(ring_of_integers (k:A ring))) e
        (ring_mul (finite_adele_ring(ring_of_integers k)) d
           (SND(x:afe_ad)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC AFE_RING_2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_NORM THEN
  EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
  MATCH_MP_TAC RING_NEG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum over k of a Schwartz-Bruhat function with values >= 0 that is not *)
(* 0 at some element of k is not 0; so for f0 (its value at 1 is not 0).     *)
(* ------------------------------------------------------------------------- *)

let ADELIC_SCHWARTZ_BRUHAT_PRINCIPAL_SUM_NONZERO = prove
 (`!(k:A ring) (f:afe_ad->complex) a.
     number_field k /\ f IN adelic_schwartz_bruhat k /\
     (!x. Cx(norm(f x)) = f x) /\
     a IN ring_carrier k /\ ~(f(adele_map k a) = Cx(&0))
     ==> ~(family_sum (ring_carrier k) (\b. f(adele_map k b)) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_carrier (k:A ring)`;
    `\b:A. (f:afe_ad->complex)(adele_map k b)`] THSM_USUM_NORM_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CBDRST_PRINCIPAL_SUMMABLE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `{a:A}` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[FINITE_SING; SING_SUBSET; SUM_SING; COMPLEX_NORM_0] THEN
  REWRITE_TAC[NORM_LE_0; COMPLEX_VEC_0] THEN ASM_REWRITE_TAC[]);;

let TATE_STANDARD_SUM_NONZERO = prove
 (`!(k:A ring) (d:afe_fa).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d
     ==> ~(family_sum (ring_carrier k)
            (\a. Cx(exp(--pi * sum (complex_embeddings k)
                              (\e. norm(FST(adele_map k a) e) pow 2))) *
                 (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                         SND(adele_map k a) =
                         ring_add (finite_adele_ring(ring_of_integers k))
                          (ring_1 (finite_adele_ring(ring_of_integers k)))
                          (ring_mul (finite_adele_ring(ring_of_integers k))
                             d z)
                  then Cx(&1) else Cx(&0))) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\x:afe_ad.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST x e) pow 2))) *
        (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                SND x =
                ring_add (finite_adele_ring(ring_of_integers k))
                 (ring_1 (finite_adele_ring(ring_of_integers k)))
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                    (d:afe_fa) z)
         then Cx(&1) else Cx(&0))`;
    `ring_1 (k:A ring)`]
   ADELIC_SCHWARTZ_BRUHAT_PRINCIPAL_SUM_NONZERO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[RING_1] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ADELIC_GAUSSIAN_TENSOR_SCHWARTZ_BRUHAT THEN
    ASM_REWRITE_TAC[PI_POS; RING_1];
    GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_NORM_CX;
                REAL_ABS_EXP; REAL_ABS_NUM];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
       (MATCH_MP RING_MONOMORPHISM_ADELE_MAP th))]) THEN
    SUBGOAL_THEN
     `?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
          SND(ring_1(adele_ring k)) =
          ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1 (finite_adele_ring(ring_of_integers k)))
            (ring_mul (finite_adele_ring(ring_of_integers k))
               (d:afe_fa) z)`
     (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `ring_0 (finite_adele_ring(ring_of_integers (k:A ring)))`
      THEN CONJ_TAC THENL
       [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
          INTEGRAL_FINITE_ADELES_SUBRING) THEN
        REWRITE_TAC[subring_of] THEN SIMP_TAC[];
        REWRITE_TAC[adele_ring; PROD_RING; SND] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1;
                     RING_UNIT_IN_CARRIER]];
      REWRITE_TAC[COMPLEX_MUL_RID; CX_INJ; REAL_EXP_NZ]]]);;

(* ========================================================================= *)
(* PART 3. The zeta integral of the standard function against a Hecke        *)
(* character of finite order, and the functional equation.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Tate's functional equation at the standard pair: for a nontrivial Hecke   *)
(* character om of finite order the integral of f0 om |.|^s over the ideles  *)
(* continues to an entire function Z, and Z(1 - s) is a nonzero constant     *)
(* times the integral of g0 om^-1 |.|^s (Re s > 1).                          *)
(* ------------------------------------------------------------------------- *)

let TATE_STANDARD_ZETA_FE =
  let f0 =
   `\x:afe_ad.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST x e) pow 2))) *
        (if ?z. z IN integral_finite_adeles (ring_of_integers k) /\
                SND x =
                ring_add (finite_adele_ring(ring_of_integers k))
                 (ring_1 (finite_adele_ring(ring_of_integers k)))
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                    (d:afe_fa) z)
         then Cx(&1) else Cx(&0))`
  and g0 =
   `\x:afe_ad.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST x e) pow 2))) *
        (if !z. z IN integral_finite_adeles (ring_of_integers k)
                ==> (psi:afe_ad->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul (finite_adele_ring(ring_of_integers k))
                      (ring_mul (finite_adele_ring(ring_of_integers k))
                        (d:afe_fa) (SND x)) z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg (finite_adele_ring(ring_of_integers k)) (SND x))
         else Cx(&0))` in
  prove
   (`!(k:A ring) mi (psi:afe_ad->complex) (om:afe_ad->complex) (d:afe_fa).
       number_field k /\
       haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
       adelic_additive_character k psi /\
       ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
       (!z. z IN ring_carrier(infinite_adele_ring k)
            ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
                cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
       finite_order_hecke_character k om /\
       ~(!x. ring_unit (adele_ring k) x ==> om x = Cx(&1)) /\
       ring_unit (finite_adele_ring(ring_of_integers k)) d
       ==> ?zf c.
            ~(c = Cx(&0)) /\ zf holomorphic_on (:complex) /\
            !s. &1 < Re s
                ==> measure_integrable mi
                     (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if ?z. z IN integral_finite_adeles
                                         (ring_of_integers k) /\
                                   SND x =
                                   ring_add
                                    (finite_adele_ring(ring_of_integers k))
                                    (ring_1
                                      (finite_adele_ring
                                        (ring_of_integers k)))
                                    (ring_mul
                                      (finite_adele_ring
                                        (ring_of_integers k)) d z)
                            then Cx(&1) else Cx(&0))) *
                          om x * Cx(idele_norm k x) cpow s) /\
                    measure_integrable mi
                     (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if !z. z IN integral_finite_adeles
                                         (ring_of_integers k)
                                   ==> psi(ring_0(infinite_adele_ring k),
                                           ring_mul
                                            (finite_adele_ring
                                              (ring_of_integers k))
                                            (ring_mul
                                              (finite_adele_ring
                                                (ring_of_integers k))
                                              d (SND x)) z) = Cx(&1)
                            then psi(ring_0(infinite_adele_ring k),
                                     ring_neg
                                      (finite_adele_ring
                                        (ring_of_integers k))
                                      (SND x))
                            else Cx(&0))) *
                          inv(om x) * Cx(idele_norm k x) cpow s) /\
                    zf s =
                    measure_integral mi
                     (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if ?z. z IN integral_finite_adeles
                                         (ring_of_integers k) /\
                                   SND x =
                                   ring_add
                                    (finite_adele_ring(ring_of_integers k))
                                    (ring_1
                                      (finite_adele_ring
                                        (ring_of_integers k)))
                                    (ring_mul
                                      (finite_adele_ring
                                        (ring_of_integers k)) d z)
                            then Cx(&1) else Cx(&0))) *
                          om x * Cx(idele_norm k x) cpow s) /\
                    zf(Cx(&1) - s) =
                    c *
                    measure_integral mi
                     (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST x e) pow 2))) *
                           (if !z. z IN integral_finite_adeles
                                         (ring_of_integers k)
                                   ==> psi(ring_0(infinite_adele_ring k),
                                           ring_mul
                                            (finite_adele_ring
                                              (ring_of_integers k))
                                            (ring_mul
                                              (finite_adele_ring
                                                (ring_of_integers k))
                                              d (SND x)) z) = Cx(&1)
                            then psi(ring_0(infinite_adele_ring k),
                                     ring_neg
                                      (finite_adele_ring
                                        (ring_of_integers k))
                                      (SND x))
                            else Cx(&0))) *
                          inv(om x) * Cx(idele_norm k x) cpow s)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `wb:num->A`) THEN
    MP_TAC(ISPEC `k:A ring` ADELE_RING_HAAR_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:afe_ad measure_space`) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `m:afe_ad measure_space`; `psi:afe_ad->complex`;
      `d:afe_fa`] TATE_STANDARD_PAIR_FOURIER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       ASSUME_TAC)))) THEN
    MP_TAC(ISPECL [`k:A ring`; `psi:afe_ad->complex`; `d:afe_fa`]
      TATE_STANDARD_PAIR_SCHWARTZ_BRUHAT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `psi:afe_ad->complex`; `d:afe_fa`]
      TATE_STANDARD_PAIR_MAJORANT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `hh:afe_fa->real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `d:afe_fa`] TATE_STANDARD_SUM_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `om:afe_ad->complex`]
      FINITE_ORDER_HECKE_CHARACTER_NONTRIVIAL_NORM_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP FINITE_ORDER_HECKE_CHARACTER_UNITARY) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `wb:num->A`; `m:afe_ad measure_space`;
      `mi:afe_ad measure_space`; `psi:afe_ad->complex`;
      `om:afe_ad->complex`; f0; g0; `Cx c1`; `Cx c2`; `pi`;
      `hh:afe_fa->real`] TATE_GLOBAL_ZETA_FE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PI_POS]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `zf:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zf"))) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `wb:num->A`; `m:afe_ad measure_space`;
      `psi:afe_ad->complex`; f0; g0; `Cx c1`; `Cx c2`]
      TATE_GLOBAL_FOURIER_CONSTANTS) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MAP_EVERY EXISTS_TAC
     [`zf:complex->complex`;
      `Cx c1 / Cx(measure_value m (adelic_box (k:A ring) wb))`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(COMPLEX_FIELD
       `~(a = Cx(&0)) /\ ~(v = Cx(&0)) ==> ~(a / v = Cx(&0))`) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[CX_INJ] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "zf" (MP_TAC o SPEC `s:complex`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(v = Cx(&0)) /\ v * z = c * i ==> z = c / v * i`) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The zeta integral of the dual standard function g0 against a Hecke        *)
(* character om of finite order tied to an Artin character psi: a constant   *)
(* times (|disc k| / |d|)^s times Gamma factors times the L-series of psi    *)
(* (the ratio TATE_ZETA_STANDARD_DUAL with TATE_ZETA_STANDARD_EQ_LSERIES).   *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_STANDARD_DUAL_EQ_LSERIES = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex) mi
   (pa:afe_ad->complex) (om:afe_ad->complex) (d:afe_fa).
     number_field k /\ real_embeddings k = {} /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k pa /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> pa(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     finite_order_hecke_character k om /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> (hecke_unramified_at k om P <=>
               artin_unramified_at (k,l) h psi P) /\
              (artin_unramified_at (k,l) h psi P
               ==> om(uniformizer_idele k P) =
                   artin_local_value (k,l) h psi P) /\
              finite_adele_valuation (ring_of_integers k) P d =
              &(local_character_conductor (ring_of_integers k) P
                  (hecke_local_character k om P)))
     ==> ?c. !s. &1 < Re s /\
                 measure_integrable mi
                  (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                          (\e. norm(FST x e) pow 2))) *
                        (if !z. z IN integral_finite_adeles
                                      (ring_of_integers k)
                                ==> pa(ring_0(infinite_adele_ring k),
                                       ring_mul
                                        (finite_adele_ring
                                          (ring_of_integers k))
                                        (ring_mul
                                          (finite_adele_ring
                                            (ring_of_integers k))
                                          d (SND x)) z) = Cx(&1)
                         then pa(ring_0(infinite_adele_ring k),
                                 ring_neg
                                  (finite_adele_ring(ring_of_integers k))
                                  (SND x))
                         else Cx(&0))) *
                       om x * Cx(idele_norm k x) cpow s)
                 ==> measure_integral mi
                      (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                              (\e. norm(FST x e) pow 2))) *
                            (if !z. z IN integral_finite_adeles
                                          (ring_of_integers k)
                                    ==> pa(ring_0(infinite_adele_ring k),
                                           ring_mul
                                            (finite_adele_ring
                                              (ring_of_integers k))
                                            (ring_mul
                                              (finite_adele_ring
                                                (ring_of_integers k))
                                              d (SND x)) z) = Cx(&1)
                             then pa(ring_0(infinite_adele_ring k),
                                     ring_neg
                                      (finite_adele_ring
                                        (ring_of_integers k))
                                      (SND x))
                             else Cx(&0))) *
                           om x * Cx(idele_norm k x) cpow s) =
                     c *
                     Cx(abs(real_of_int(number_field_discriminant k)) /
                        finite_idele_norm (ring_of_integers k) d) cpow s *
                     (Cx(&2 * pi) cpow (--s) * cgamma s) pow
                       CARD(infinite_places k) *
                     artin_abelian_lseries (k,l) h psi s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:afe_ad measure_space`; `pa:afe_ad->complex`;
    `om:afe_ad->complex`; `d:afe_fa`] TATE_ZETA_STANDARD_DUAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `finite_order_hecke_character (k:A ring) (om:afe_ad->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c6:complex` (LABEL_TAC "R")) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
    `mi:afe_ad measure_space`; `om:afe_ad->complex`; `d:afe_fa`]
    TATE_ZETA_STANDARD_EQ_LSERIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c5:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E"))) THEN
  EXISTS_TAC `c6 * c5:complex` THEN
  X_GEN_TAC `s:complex` THEN STRIP_TAC THEN
  REMOVE_THEN "R" (MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "E" (MP_TAC o SPEC `s:complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The entire function Z for a Hecke character om tied to psi, with 1 / om   *)
(* tied to cnj o psi and d carrying the conductor exponents of both: over a  *)
(* totally complex field Z(s) and Z(1 - s) are constants times Gamma factors *)
(* times the L-series of psi and of cnj o psi (Re s > 1).                    *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ABELIAN_LSERIES_TATE_ZETA = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex)
    (om:afe_ad->complex) (d:afe_fa).
     number_field k /\ real_embeddings k = {} /\
     finite_order_hecke_character k om /\
     finite_order_hecke_character k (\x. inv(om x)) /\
     ~(!x. ring_unit (adele_ring k) x ==> om x = Cx(&1)) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> (hecke_unramified_at k om P <=>
               artin_unramified_at (k,l) h psi P) /\
              (artin_unramified_at (k,l) h psi P
               ==> om(uniformizer_idele k P) =
                   artin_local_value (k,l) h psi P) /\
              finite_adele_valuation (ring_of_integers k) P d =
              &(local_character_conductor (ring_of_integers k) P
                  (hecke_local_character k om P))) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> (hecke_unramified_at k (\x. inv(om x)) P <=>
               artin_unramified_at (k,l) h (cnj o psi) P) /\
              (artin_unramified_at (k,l) h (cnj o psi) P
               ==> inv(om(uniformizer_idele k P)) =
                   artin_local_value (k,l) h (cnj o psi) P) /\
              finite_adele_valuation (ring_of_integers k) P d =
              &(local_character_conductor (ring_of_integers k) P
                  (hecke_local_character k (\x. inv(om x)) P)))
     ==> ?zf a b.
           zf holomorphic_on (:complex) /\ ~(a = Cx(&0)) /\
           !s. &1 < Re s
               ==> zf s =
                   a * (Cx(&2 * pi) cpow (--s) * cgamma s) pow
                       CARD(infinite_places k) *
                   artin_abelian_lseries (k,l) h psi s /\
                   zf(Cx(&1) - s) =
                   b * Cx(abs(real_of_int(number_field_discriminant k)) /
                          finite_idele_norm (ring_of_integers k) d) cpow s *
                   (Cx(&2 * pi) cpow (--s) * cgamma s) pow
                     CARD(infinite_places k) *
                   artin_abelian_lseries (k,l) h (cnj o psi) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:afe_ad measure_space`) THEN
  MP_TAC(ISPEC `k:A ring` ADELIC_ADDITIVE_CHARACTER_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x0:afe_ad` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(infinite_adele_ring (k:A ring))
        ==> standard_adelic_character k
             (z,ring_0 (finite_adele_ring (ring_of_integers k))) =
            cexp(Cx(&2 * pi) * ii *
                 Cx(sum (complex_embeddings k) (\e. Re(z e))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[STANDARD_ADELIC_CHARACTER_INFINITE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:afe_ad measure_space`;
    `standard_adelic_character (k:A ring)`; `om:afe_ad->complex`;
    `d:afe_fa`] TATE_STANDARD_ZETA_FE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x0:afe_ad`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zf:complex->complex`
   (X_CHOOSE_THEN `cz:complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zf"))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
    `mi:afe_ad measure_space`; `om:afe_ad->complex`; `d:afe_fa`]
    TATE_ZETA_STANDARD_EQ_LSERIES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c5:complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "E"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `(cnj:complex->complex) o (psi:(B->B)->complex)`;
    `mi:afe_ad measure_space`; `standard_adelic_character (k:A ring)`;
    `\x:afe_ad. inv((om:afe_ad->complex) x)`; `d:afe_fa`]
    TATE_ZETA_STANDARD_DUAL_EQ_LSERIES) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c6:complex` (LABEL_TAC "D")) THEN
  MAP_EVERY EXISTS_TAC
   [`zf:complex->complex`; `c5:complex`; `cz * c6:complex`] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "zf" (MP_TAC o SPEC `s:complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "E" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "D" (MP_TAC o SPEC `s:complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* From the zeta function to the completed L-functions. If Z is entire with  *)
(* Z(s) = a G(s)^n L(s) and Z(1 - s) = b A^s G(s)^n L'(s) for Re s > 1,      *)
(* G(s) = (2 pi)^-s Gamma(s), a and A not 0, and L(2) is not 0, then b is    *)
(* not 0 (otherwise Z vanishes on Re s < 0, hence everywhere), and           *)
(* lam = A^(s/2) 2^n Z / a and lam' = lam(1 - .) / W, W = A^(1/2) b / a,     *)
(* are entire, equal to A^(s/2) (2 G(s))^n L(s) and A^(s/2) (2 G(s))^n L'(s) *)
(* for Re s > 1, and lam(1 - s) = W lam'(s).                                 *)
(* ------------------------------------------------------------------------- *)

let COMPLETED_FE_OF_TATE_ZETA = prove
 (`!(zf:complex->complex) a b (q:real) n (L:complex->complex)
    (L':complex->complex).
     zf holomorphic_on (:complex) /\ ~(a = Cx(&0)) /\ ~(q = &0) /\
     ~(L(Cx(&2)) = Cx(&0)) /\
     (!s. &1 < Re s
          ==> zf s = a * (Cx(&2 * pi) cpow (--s) * cgamma s) pow n * L s /\
              zf(Cx(&1) - s) =
              b * Cx q cpow s *
              (Cx(&2 * pi) cpow (--s) * cgamma s) pow n * L' s)
     ==> ?W lam lam'.
           ~(W = Cx(&0)) /\
           lam holomorphic_on (:complex) /\
           lam' holomorphic_on (:complex) /\
           (!s. &1 < Re s
                ==> lam s =
                    Cx q cpow (s / Cx(&2)) *
                    (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow n *
                    L s /\
                    lam' s =
                    Cx q cpow (s / Cx(&2)) *
                    (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow n *
                    L' s) /\
           (!s. lam(Cx(&1) - s) = W * lam' s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "zf"))))) THEN
  SUBGOAL_THEN `cgamma(Cx(&2)) = Cx(&1)` ASSUME_TAC THENL
   [MP_TAC(SPEC `Cx(&1)` CGAMMA_RECURRENCE) THEN
    REWRITE_TAC[GSYM CX_ADD; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[CGAMMA_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((zf:complex->complex)(Cx(&2)) = Cx(&0))` ASSUME_TAC THENL
   [USE_THEN "zf" (MP_TAC o SPEC `Cx(&2)`) THEN REWRITE_TAC[RE_CX] THEN
    ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; CPOW_EQ_0; CX_INJ;
                    REAL_OF_NUM_EQ; ARITH_EQ] THEN
    MATCH_MP_TAC(TAUT `~p ==> ~(p /\ q)`) THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b = Cx(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`zf:complex->complex`; `(:complex)`; `{w:complex | Re w < &0}`;
      `Cx(-- &1)`] ANALYTIC_CONTINUATION) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; CONNECTED_UNIV; SUBSET_UNIV; IN_UNIV;
                    IN_ELIM_THM; NOT_IMP] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LIMPT_OF_OPEN THEN
      REWRITE_TAC[OPEN_HALFSPACE_RE_LT; IN_ELIM_THM; RE_CX] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      USE_THEN "zf" (MP_TAC o SPEC `Cx(&1) - w`) THEN
      REWRITE_TAC[RE_SUB; RE_CX;
                  COMPLEX_RING `Cx(&1) - (Cx(&1) - w) = w`] THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `Re w < &0` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO];
      DISCH_THEN(MP_TAC o SPEC `Cx(&2)`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `W = Cx q cpow (Cx(&1) / Cx(&2)) * b * inv a` THEN
  SUBGOAL_THEN `~(W = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ;
                    COMPLEX_INV_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. (zf:complex->complex)(Cx(&1) - s)) holomorphic_on (:complex)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\s:complex. Cx(&1) - s`; `zf:complex->complex`; `(:complex)`;
      `(:complex)`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
    ASM_REWRITE_TAC[IN_UNIV; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`W:complex`;
    `\s. Cx q cpow (s / Cx(&2)) * Cx(&2) pow n * inv a *
         (zf:complex->complex) s`;
    `\s. inv W * Cx q cpow ((Cx(&1) - s) / Cx(&2)) * Cx(&2) pow n *
         inv a * (zf:complex->complex)(Cx(&1) - s)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
      SIMP_TAC[complex_div; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
               HOLOMORPHIC_ON_ID];
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THEN
           REWRITE_TAC[HOLOMORPHIC_ON_CONST]) THEN
    ASM_REWRITE_TAC[ETA_AX];
    REPEAT(MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THEN
           REWRITE_TAC[HOLOMORPHIC_ON_CONST]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
    SIMP_TAC[complex_div; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_SUB;
             HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID];
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "zf" (MP_TAC o SPEC `s:complex`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
    REWRITE_TAC[COMPLEX_POW_MUL] THEN CONJ_TAC THENL
     [UNDISCH_TAC `~(a = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC(GEN_ALL(COMPLEX_FIELD
       `~(a = Cx(&0)) /\ ~(b = Cx(&0)) /\ ~(q1 = Cx(&0)) /\
        q1 * b * inv a = w /\ p1 * p2 = q1 * q2
        ==> inv w * p1 * t * inv a * (b * p2 * gm * l) =
            q2 * (t * gm) * l`)) THEN
      EXISTS_TAC `Cx q cpow (Cx(&1) / Cx(&2))` THEN
      ASM_REWRITE_TAC[CPOW_EQ_0; CX_INJ; GSYM CPOW_ADD] THEN
      AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD];
    GEN_TAC THEN
    MATCH_MP_TAC(COMPLEX_FIELD
     `~(w = Cx(&0)) ==> x = w * inv w * x`) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* PART 4. The functional equation of the completed abelian Artin L-series   *)
(* over a totally complex field.                                             *)
(* ========================================================================= *)

let ARTIN_ABELIAN_COMPLETED_LSERIES_FE_TOTALLY_COMPLEX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
     group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
     ~(!s. s IN group_carrier(galois_group(k,l) h) ==> psi s = Cx(&1)) /\
     (?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          ~artin_unramified_at (k,l) h psi P) /\
     real_embeddings k = {}
     ==> ?(f:A->bool) (W:complex) (lam:complex->complex)
          (lam':complex->complex).
           ring_ideal (ring_of_integers k) f /\ ~(f = {ring_0 k}) /\
           (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                ==> (f SUBSET P <=> ~artin_unramified_at (k,l) h psi P)) /\
           (!P p. prime p /\ prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\
                  ring_of_num (ring_of_integers k) p IN P /\
                  coprime(CARD(group_carrier(inertia_group(k,l) h
                                 (ring_of_integers l)
                                 (@Q. prime_ideal (ring_of_integers l) Q /\
                                      IMAGE h P SUBSET Q))),p)
                  ==> ~(f SUBSET ideal_pow (ring_of_integers k) P 2)) /\
           ~(W = Cx(&0)) /\
           lam holomorphic_on (:complex) /\
           lam' holomorphic_on (:complex) /\
           (!s. &1 < Re s
                ==> lam s =
                    Cx(abs(real_of_int(number_field_discriminant k)) *
                       &(ideal_norm (ring_of_integers k) f)) cpow
                      (s / Cx(&2)) *
                    (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                      (CARD(infinite_places k) - CARD(real_embeddings k)) *
                    artin_abelian_lseries (k,l) h psi s /\
                    lam' s =
                    Cx(abs(real_of_int(number_field_discriminant k)) *
                       &(ideal_norm (ring_of_integers k) f)) cpow
                      (s / Cx(&2)) *
                    (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                      (CARD(infinite_places k) - CARD(real_embeddings k)) *
                    artin_abelian_lseries (k,l) h (cnj o psi) s) /\
           (!s. lam(Cx(&1) - s) = W * lam' s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`]
    ARTIN_HECKE_CHARACTER_PAIR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `om:afe_ad->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "triv")
    (CONJUNCTS_THEN2 (LABEL_TAC "cl") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "cl'")
      (CONJUNCTS_THEN2 (LABEL_TAC "eqc") (K ALL_TAC))))))))) THEN
  SUBGOAL_THEN
   `~(!x. ring_unit (adele_ring (k:A ring)) x
          ==> (om:afe_ad->complex) x = Cx(&1))`
  ASSUME_TAC THENL
   [USE_THEN "triv" SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `hecke_character (k:A ring) (om:afe_ad->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `finite_order_hecke_character (k:A ring) (om:afe_ad->complex)` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `om:afe_ad->complex`]
    HECKE_CHARACTER_CONDUCTOR_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:afe_fa` (X_CHOOSE_THEN `f:A->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "val")
       ASSUME_TAC)))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
    `om:afe_ad->complex`; `d:afe_fa`] ARTIN_ABELIAN_LSERIES_TATE_ZETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN
    STRIP_TAC THENL
     [REMOVE_THEN "cl" (MP_TAC o SPEC `P:A->bool`) THEN
      REMOVE_THEN "val" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      REMOVE_THEN "cl'" (MP_TAC o SPEC `P:A->bool`) THEN
      REMOVE_THEN "val" (MP_TAC o SPEC `P:A->bool`) THEN
      REMOVE_THEN "eqc" (MP_TAC o SPEC `P:A->bool`) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zf:complex->complex` (X_CHOOSE_THEN `a:complex`
   (X_CHOOSE_THEN `b:complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zf")))))) THEN
  SUBGOAL_THEN
   `~(abs(real_of_int(number_field_discriminant (k:A ring))) *
      &(ideal_norm (ring_of_integers k) (f:A->bool)) = &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE; REAL_ABS_ZERO; REAL_OF_NUM_EQ;
                DE_MORGAN_THM] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `k:A ring` NUMBER_FIELD_DISCRIMINANT_NONZERO) THEN
      ASM_REWRITE_TAC[int_eq; int_of_num_th];
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `f:A->bool`]
        IDEAL_NORM_POS) THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT] THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`zf:complex->complex`; `a:complex`; `b:complex`;
    `abs(real_of_int(number_field_discriminant (k:A ring))) *
     &(ideal_norm (ring_of_integers k) (f:A->bool))`;
    `CARD(infinite_places (k:A ring))`;
    `artin_abelian_lseries (k:A ring,l:B ring) h psi`;
    `artin_abelian_lseries (k:A ring,l:B ring) h (cnj o psi)`]
    COMPLETED_FE_OF_TATE_ZETA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `psi:(B->B)->complex`;
        `Cx(&2)`] ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT) THEN
      ASM_REWRITE_TAC[RE_CX; REAL_OF_NUM_LT; ARITH] THEN SIMP_TAC[];
      X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "zf" (MP_TAC o SPEC `s:complex`) THEN
      ASM_REWRITE_TAC[real_div; REAL_INV_INV]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:complex`
   (X_CHOOSE_THEN `lam:complex->complex`
     (X_CHOOSE_THEN `lam':complex->complex` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`f:A->bool`; `W:complex`; `lam:complex->complex`;
    `lam':complex->complex`] THEN
  ASM_REWRITE_TAC[CARD_CLAUSES; SUB_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `f:A->bool`]
      IDEAL_VALUATION_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `om:afe_ad->complex`; `P:A->bool`]
      HECKE_LOCAL_CHARACTER_CONDUCTOR_EQ_0) THEN
    REMOVE_THEN "cl" (MP_TAC o SPEC `P:A->bool`) THEN
    REMOVE_THEN "val" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN CONV_TAC TAUT;
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `p:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_of_integers (k:A ring)`; `P:A->bool`; `f:A->bool`; `2`]
      DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
    ASM_REWRITE_TAC[CONJUNCT1 RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    REMOVE_THEN "val" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REMOVE_THEN "cl" (MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The same with the additional hypothesis 2 <= CARD(infinite_places k).     *)
(* ------------------------------------------------------------------------- *)

let ARTIN_ABELIAN_COMPLETED_LSERIES_FE_RAMIFIED = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (psi:(B->B)->complex).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
        group_homomorphism(galois_group(k,l) h,unit_group complex_ring) psi /\
        ~(!s. s IN group_carrier(galois_group(k,l) h) ==> psi s = Cx(&1)) /\
        (?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~artin_unramified_at (k,l) h psi P) /\
        real_embeddings k = {} /\ 2 <= CARD(infinite_places k)
        ==> ?(f:A->bool) (W:complex) (lam:complex->complex)
             (lam':complex->complex).
              ring_ideal (ring_of_integers k) f /\ ~(f = {ring_0 k}) /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                   ==> (f SUBSET P <=> ~artin_unramified_at (k,l) h psi P)) /\
              (!P p. prime p /\ prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     ring_of_num (ring_of_integers k) p IN P /\
                     coprime(CARD(group_carrier(inertia_group(k,l) h
                                    (ring_of_integers l)
                                    (@Q. prime_ideal (ring_of_integers l) Q /\
                                         IMAGE h P SUBSET Q))),p)
                     ==> ~(f SUBSET ideal_pow (ring_of_integers k) P 2)) /\
              ~(W = Cx(&0)) /\
              lam holomorphic_on (:complex) /\
              lam' holomorphic_on (:complex) /\
              (!s. &1 < Re s
                   ==> lam s =
                       Cx(abs(real_of_int(number_field_discriminant k)) *
                          &(ideal_norm (ring_of_integers k) f)) cpow
                         (s / Cx(&2)) *
                       (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                         (CARD(infinite_places k) - CARD(real_embeddings k)) *
                       artin_abelian_lseries (k,l) h psi s /\
                       lam' s =
                       Cx(abs(real_of_int(number_field_discriminant k)) *
                          &(ideal_norm (ring_of_integers k) f)) cpow
                         (s / Cx(&2)) *
                       (Cx(&2) * Cx(&2 * pi) cpow (--s) * cgamma s) pow
                         (CARD(infinite_places k) - CARD(real_embeddings k)) *
                       artin_abelian_lseries (k,l) h (cnj o psi) s) /\
              (!s. lam(Cx(&1) - s) = W * lam' s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC ARTIN_ABELIAN_COMPLETED_LSERIES_FE_TOTALLY_COMPLEX THEN
  ASM_REWRITE_TAC[]);;

remove_type_abbrev "afe_ad";;
remove_type_abbrev "afe_fa";;

the_interface := artinfe_saved_interface;;
type_invention_error := artinfe_saved_tie;;
