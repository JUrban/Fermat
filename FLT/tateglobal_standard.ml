(* ========================================================================= *)
(* Tate's global zeta integral for the standard functions of a Hecke         *)
(* character: the dual side.                                                 *)
(*                                                                           *)
(* k is a number field, psi an additive character of the adeles of k that is *)
(* trivial on k and has the standard infinite part x |-> e(sum of Re(x_e)),  *)
(* psi_fin its restriction to the finite adeles, O^ the integral finite      *)
(* adeles, d a finite idele. The standard function and its dual are          *)
(*                                                                           *)
(*   f0 x = exp(-pi sum_e |x_e|^2) * [x_fin IN 1 + d O^]                     *)
(*   g0 x = exp(-pi sum_e |x_e|^2) * psi_fin(-x_fin) *                       *)
(*          [psi_fin is trivial on (d x_fin) O^]                             *)
(*                                                                           *)
(* (the second bracket says that x_fin lies in the dual lattice of d O^).    *)
(*                                                                           *)
(* PART 1: integrals for a left invariant measure (a function that a         *)
(* translation multiplies by c <> 1 has integral 0; the integral over a      *)
(* finite disjoint union of translates), sets of ideles that are stable      *)
(* under an open set around 1 are open, and the norm of a finite idele whose *)
(* valuations are those of an ideal.                                         *)
(*                                                                           *)
(* PART 2: the dual lattice {w | psi_fin trivial on w O^} is e^-1 O^ for     *)
(* every finite idele e whose valuations are those of the different, and     *)
(* such an e has norm 1 / |disc k| (FINITE_ADELE_CHARACTER_DUAL_DIFFERENT,   *)
(* FINITE_IDELE_NORM_DIFFERENT).                                             *)
(*                                                                           *)
(* PART 3: for a Hecke character chi whose conductor exponents are the       *)
(* valuations of d, the zeta integral of g0 is a constant times              *)
(* (|disc k| / |d|)^s times the zeta integral of f0, at every s where the    *)
(* integrand of g0 is integrable (TATE_ZETA_STANDARD_DUAL). The proof        *)
(* translates by a generator of the dual lattice of d O^; the integral over  *)
(* the ideles that a prime of d divides vanishes, by a translation with a    *)
(* local unit on which chi is not trivial (HECKE_GAUSS_INTEGRAL_VANISH,      *)
(* IDELE_INTEGRAL_VANISH_PRIMES); the rest is a finite union of translates   *)
(* of the support of f0 (STANDARD_SUPPORT_COSETS, IDELE_INTEGRAL_UNIT_       *)
(* COSETS), and psi_fin is constant on each (TATE_DUAL_COSET_VALUE).         *)
(*                                                                           *)
(* PART 4: the Fourier transforms of the Gaussian tensor of a coset          *)
(* p0 + d O^ and of its dual (FINITE_ADELE_COSET_INDICATOR_FOURIER): the     *)
(* transform of a Gaussian tensor is the Gaussian times the finite           *)
(* transform (GAUSSIAN_TENSOR_FOURIER_FINITE), and the finite transforms are *)
(* integrals of a character over a lattice y O^                              *)
(* (FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL): the measure of the lattice or  *)
(* 0. No Fourier inversion is used.                                          *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)

let tateglobal_standard_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_rs_torusintegrals.ml";;
type_invention_error := false;;
needs "FLT/idele_haarexist.ml";;
type_invention_error := true;;

let tateglobal_standard_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The types of the adeles and of the finite adeles of a field of type A.    *)

new_type_abbrev("tgs_ad",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;
new_type_abbrev("tgs_fa",
 `:(A->bool)->(num->A->bool)#(num->A->bool)->bool`);;

(* ========================================================================= *)
(* PART 1. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function that a left translation multiplies by a constant other than 1  *)
(* has integral 0 for a left invariant measure.                              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_TRANSLATE_EIGEN_ZERO = prove
 (`!(G:A group) (m:A measure_space) a c (f:A->complex).
        left_invariant_measure G m /\ a IN group_carrier G /\
        ~(c = Cx(&1)) /\
        (!x. x IN group_carrier G ==> f(group_mul G a x) = c * f x)
        ==> measure_integral m f = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
  SUBGOAL_THEN
   `measure_integral m (f:A->complex) = c * measure_integral m f`
  MP_TAC THENL
   [ALL_TAC; UNDISCH_TAC `~(c = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `c:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `f:A->complex`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC APSB_INTEQ THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a left translate a c of a set c, as an integral over c. *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_SET = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (f:A->complex) a.
        left_invariant_measure G m /\ c SUBSET group_carrier G /\
        a IN group_carrier G
        ==> (measure_integrable m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) <=>
             measure_integrable m
               (\x. if x IN c then f(group_mul G a x) else Cx(&0))) /\
            measure_integral m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) =
            measure_integral m
               (\x. if x IN c then f(group_mul G a x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `m:A measure_space`; `a:A`;
    `\x:A. if x IN group_carrier G /\ group_mul G (group_inv G a) x IN c
           then (f:A->complex) x else Cx(&0)`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_mul G (a:A) x IN group_carrier G /\
    group_mul G (group_inv G a) (group_mul G a x) = x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_LID];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a set u that is the disjoint union of n left translates *)
(* r i c (i < n) of a set c: the sum of the integrals over c of the          *)
(* translated functions.                                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_FINITE_TRANSLATES_SUM = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (u:A->bool) (f:A->complex)
    (r:num->A) n.
        left_invariant_measure G m /\ c IN measure_sets m /\
        c SUBSET group_carrier G /\ u SUBSET group_carrier G /\
        (!i. i < n ==> r i IN group_carrier G) /\
        (!x. x IN u
             ==> ?i. i < n /\ group_mul G (group_inv G (r i)) x IN c) /\
        (!x i j. x IN group_carrier G /\ i < n /\ j < n /\
                 group_mul G (group_inv G (r i)) x IN c /\
                 group_mul G (group_inv G (r j)) x IN c
                 ==> i = j) /\
        (!x i. x IN group_carrier G /\ i < n /\
               group_mul G (group_inv G (r i)) x IN c
               ==> x IN u) /\
        measure_integrable m (\x. if x IN u then f x else Cx(&0))
        ==> measure_integral m (\x. if x IN u then f x else Cx(&0)) =
            vsum {i | i < n}
                 (\i. measure_integral m
                        (\x. if x IN c then f(group_mul G (r i) x)
                             else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ex")
       (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 (LABEL_TAC "in")
         (LABEL_TAC "int"))))))))) THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = group_carrier G`
  ASSUME_TAC THENL [ASM_SMT_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier m
          ==> (if x IN u then (f:A->complex) x else Cx(&0)) =
              vsum {i:num | i < n}
                   (\i. if x IN group_carrier G /\
                           group_mul G (group_inv G (r i)) x IN c
                        then f x else Cx(&0))`
  (LABEL_TAC "dec") THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `(x:A) IN u` THEN ASM_REWRITE_TAC[] THENL
     [USE_THEN "ex" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `vsum {i:num | i < n}
             (\i. if i = i0 then (f:A->complex) x else vec 0)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_CASES_TAC `i:num = i0` THEN ASM_REWRITE_TAC[] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN
        USE_THEN "un" (MP_TAC o SPECL [`x:A`; `i:num`; `i0:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "in" (MP_TAC o SPECL [`x:A`; `i:num`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < n
        ==> measure_integrable m
              (\x:A. if x IN group_carrier G /\
                        group_mul G (group_inv G (r i)) x IN c
                     then (f:A->complex) x else Cx(&0))`
  (LABEL_TAC "pi") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A->bool`;
                   `(\x. Cx(&0)):A->complex`; `(r:num->A) i`]
      LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_INDICATOR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `{x:A | x IN group_carrier G /\
              group_mul G (group_inv G (r (i:num))) x IN c}`;
      `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`]
      MEASURE_INTEGRABLE_ON_MEASURABLE_SET) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:A) IN u` (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "in" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`;
    `\x:A. vsum {i:num | i < n}
             (\i. if x IN group_carrier G /\
                     group_mul G (group_inv G (r i)) x IN c
                  then (f:A->complex) x else Cx(&0))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN USE_THEN "dec" ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(i:num) (x:A). if x IN group_carrier G /\
                        group_mul G (group_inv G (r i)) x IN c
                     then (f:A->complex) x else Cx(&0)`;
    `{i:num | i < n}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [USE_THEN "pi" ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A->bool`;
                 `f:A->complex`; `(r:num->A) i`]
    LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_SET) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A set of ideles that is stable under multiplication by the elements of an *)
(* open set v that contains 1 is open in the idele topology, hence           *)
(* measurable for a Haar measure of the ideles.                              *)
(* ------------------------------------------------------------------------- *)

let IDELE_STABLE_MEASURABLE = prove
 (`!(k:A ring) mi (v:tgs_ad->bool) (ee:tgs_ad->bool).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     open_in (idele_topology k) v /\ ring_1(adele_ring k) IN v /\
     (!x. x IN ee ==> ring_unit (adele_ring k) x) /\
     (!x u. x IN ee /\ u IN v ==> ring_mul (adele_ring k) u x IN ee)
     ==> open_in (idele_topology k) ee /\ ee IN measure_sets mi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    ASM_REWRITE_TAC[]] THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN X_GEN_TAC `x:tgs_ad` THEN
  DISCH_TAC THEN
  EXISTS_TAC
   `right_coset (unit_group(adele_ring (k:A ring))) v (x:tgs_ad)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`unit_group(adele_ring (k:A ring))`; `idele_topology (k:A ring)`;
      `x:tgs_ad`; `v:tgs_ad->bool`]
      OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE; UNIT_GROUP] THEN
    EXISTS_TAC `ring_1(adele_ring (k:A ring))` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    REWRITE_TAC[RIGHT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 1 is a unit idele.                                                        *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_RING_1 = prove
 (`!(k:A ring) s.
     number_field k ==> ring_1(adele_ring k) IN unit_ideles_outside k s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`]
    UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
  REWRITE_TAC[UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* For a nonzero ideal J of a Dedekind domain and x <> 0 in its field of     *)
(* fractions: x J is integral iff v_P(J) + v_P(x) >= 0 at every prime (the   *)
(* converse of DEDEKIND_IDEAL_MUL_INTEGRAL of ANT/dedekind_valuation.ml).    *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_IDEAL_MUL_INTEGRAL_EQ = prove
 (`!r k (h:A->B) J x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        ring_ideal r J /\ ~(J = {ring_0 r}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ((!c. c IN J
                  ==> ring_mul k (h c) x IN IMAGE h (ring_carrier r)) <=>
             (!P. prime_ideal r P /\ ~(P = {ring_0 r})
                  ==> &0 <= &(ideal_valuation r P J) +
                            dedekind_valuation (r,k) h P x))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_IDEAL_MUL_INTEGRAL THEN
    EXISTS_TAC `J:A->bool` THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `J:A->bool`;
                 `SUC(ideal_valuation r (P:A->bool) J)`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`; SUBSET; NOT_FORALL_THM;
                  NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `J:A->bool`;
                 `ideal_valuation r (P:A->bool) J`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[LE_REFL; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_0 r IN ideal_pow r (P:A->bool) (SUC(ideal_valuation r P J)))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_valuation r (P:A->bool) (ideal_generated r {c}) =
    ideal_valuation r P J`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `c:A`]
      DEDEKIND_IN_IDEAL_POW_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      MP_TAC(SPEC `ideal_valuation r (P:A->bool) J` th) THEN
      MP_TAC(SPEC `SUC(ideal_valuation r (P:A->bool) J)` th)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier k /\ ~(h c = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `ring_mul k ((h:A->B) c) x`] DEDEKIND_VALUATION_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`;
                 `(h:A->B) c`; `x:B`] DEDEKIND_VALUATION_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `P:A->bool`; `c:A`]
    DEDEKIND_VALUATION_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a finite idele whose valuations are those of a nonzero ideal  *)
(* J of the ring of integers: 1 / N(J).                                      *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_NORM_IDEAL = prove
 (`!(k:A ring) J (e:tgs_fa).
     number_field k /\
     ring_ideal (ring_of_integers k) J /\ ~(J = {ring_0 k}) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P J))
     ==> finite_idele_norm (ring_of_integers k) e =
         inv(&(ideal_norm (ring_of_integers k) J))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `J:A->bool`]
    IDEAL_NORM_FACTORIZATION) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
         ~(P = {ring_0 k}) /\ J SUBSET P} =
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(finite_adele_valuation (ring_of_integers k) P (e:tgs_fa) = &0)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal (ring_of_integers (k:A ring)) P` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `P = {ring_0 (k:A ring)}` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `J:A->bool`]
      IDEAL_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_idele_norm] THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                ~(P = {ring_0 k}) /\
                ~(finite_adele_valuation (ring_of_integers k) P
                    (e:tgs_fa) = &0)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `e:tgs_fa`]
      FINITE_ADELE_VALUATION_FINITE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_NPRODUCT; GSYM PRODUCT_INV] THEN
  MATCH_MP_TAC PRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; GSYM REAL_OF_NUM_POW]);;

(* ========================================================================= *)
(* PART 2. The dual lattice of the integral finite adeles.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The finite part of an adelic character is additive.                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_CHARACTER_FINITE_ADDITIVE = prove
 (`!(k:A ring) (psi:tgs_ad->complex) a b.
     adelic_additive_character k psi /\
     a IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     b IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> psi(ring_0(infinite_adele_ring k),
             ring_add (finite_adele_ring(ring_of_integers k)) a b) =
         psi(ring_0(infinite_adele_ring k),a) *
         psi(ring_0(infinite_adele_ring k),b)`,
  REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(ring_0(infinite_adele_ring (k:A ring)),a):tgs_ad`;
    `(ring_0(infinite_adele_ring (k:A ring)),b):tgs_ad`]) THEN
  ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* For a finite idele e and q <> 0 in k: e q is integral iff                 *)
(* v_P(e) + v_P(q) >= 0 at every prime P.                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_MAP_MUL_INTEGRAL = prove
 (`!(k:A ring) (e:tgs_fa) q.
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     q IN ring_carrier k /\ ~(q = ring_0 k)
     ==> (ring_mul (finite_adele_ring(ring_of_integers k)) e
            (finite_adele_map (ring_of_integers k,k) I q) IN
          integral_finite_adeles(ring_of_integers k) <=>
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> &0 <= finite_adele_valuation (ring_of_integers k) P e +
                        dedekind_valuation (ring_of_integers k,k) I P q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC `a:tgs_fa = finite_adele_map (ring_of_integers k,k) I (q:A)` THEN
  SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers k)) (a:tgs_fa)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      GROUP_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                    UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `q:A` o CONJUNCT1) THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers k))
      (ring_mul (finite_adele_ring(ring_of_integers k)) (e:tgs_fa) a)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_UNIT_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> ~(ring_mul (finite_adele_ring(ring_of_integers k))
                (e:tgs_fa) a P =
              ring_0(fraction_ring(adic_completion_ring
                                    (ring_of_integers k) P))) /\
            finite_adele_valuation (ring_of_integers k) P
              (ring_mul (finite_adele_ring(ring_of_integers k)) e a) =
            finite_adele_valuation (ring_of_integers k) P e +
            dedekind_valuation (ring_of_integers k,k) I P q`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
      ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `e:tgs_fa`; `a:tgs_fa`] FINITE_ADELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "a" THEN
    MATCH_MP_TAC FINITE_ADELE_VALUATION_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
      `ring_mul (finite_adele_ring(ring_of_integers k)) (e:tgs_fa) a`]
      FINITE_ADELE_VALUATION_INTEGRAL) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC
     `ring_mul (finite_adele_ring(ring_of_integers k)) (e:tgs_fa) a IN
      integral_finite_adeles(ring_of_integers (k:A ring))` THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]]);;

(* ------------------------------------------------------------------------- *)
(* For q in k and a finite idele e with the valuations of the different:     *)
(* e q is integral iff q lies in the codifferent.                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_MAP_MUL_DIFFERENT = prove
 (`!(k:A ring) (e:tgs_fa) q.
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I))) /\
     q IN ring_carrier k
     ==> (ring_mul (finite_adele_ring(ring_of_integers k)) e
            (finite_adele_map (ring_of_integers k,k) I q) IN
          integral_finite_adeles(ring_of_integers k) <=>
          q IN number_field_codifferent (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field(subfield_generated (k:A ring) {}) /\
    ring_homomorphism(subfield_generated k {},k) (I:A->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`]
    NUMBER_FIELD_CODIFFERENT_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  ABBREV_TAC
   `D = number_field_different (subfield_generated (k:A ring) {},k) I` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers (k:A ring)) D /\ ~(D = {ring_0 k})`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[RING_IDEAL_NUMBER_FIELD_DIFFERENT] THEN
    MATCH_MP_TAC NUMBER_FIELD_DIFFERENT_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `q:A = ring_0 k` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_UNIT_IN_CARRIER; RING_MUL_LZERO] THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    SIMP_TAC[subring_of] THEN DISCH_TAC THEN
    X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET;
                    RING_OF_INTEGERS_SUBSET];
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN
      ASM_SMT_TAC[RING_0; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:tgs_fa`; `q:A`]
    FINITE_ADELE_MAP_MUL_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
         ==> &0 <= finite_adele_valuation (ring_of_integers k) P (e:tgs_fa) +
                   dedekind_valuation (ring_of_integers k,k) I P q) <=>
    (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
         ==> &0 <= &(ideal_valuation (ring_of_integers k) P D) +
                   dedekind_valuation (ring_of_integers k,k) I P q)`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `D:A->bool`; `q:A`] DEDEKIND_IDEAL_MUL_INTEGRAL_EQ) THEN
  ASM_REWRITE_TAC[I_THM; IMAGE_I] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:A`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; RING_OF_INTEGERS_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Four ring identities for the approximation argument.                      *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_1 = prove
 (`!r (e:A) w z q.
        e IN ring_carrier r /\ w IN ring_carrier r /\
        z IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_mul r e q =
            ring_sub r (ring_mul r (ring_mul r e w) z)
                       (ring_mul r e (ring_sub r (ring_mul r w z) q))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_2 = prove
 (`!r (a:A) q.
        a IN ring_carrier r /\ q IN ring_carrier r
        ==> a = ring_add r q (ring_sub r a q)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_3 = prove
 (`!r (w:A) q z.
        w IN ring_carrier r /\ q IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r q z =
            ring_add r (ring_mul r w z)
                       (ring_neg r (ring_mul r (ring_sub r w q) z))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_4 = prove
 (`!r (e:A) w q.
        e IN ring_carrier r /\ w IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_mul r e w =
            ring_add r (ring_mul r e q) (ring_mul r e (ring_sub r w q))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The dual lattice of the integral finite adeles under a character with     *)
(* standard infinite part is e^-1 O^ for every finite idele e with the       *)
(* valuations of the different: w O^ lies in the kernel of psi_fin iff e w   *)
(* is integral. (Approximate w, or w z, by q in k modulo O^, on which        *)
(* psi_fin is trivial; for q in k the statement is                           *)
(* ADELIC_CHARACTER_FINITE_PART_CODIFFERENT of FLT/adelicdual.ml.)           *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CHARACTER_DUAL_DIFFERENT = prove
 (`!(k:A ring) (psi:tgs_ad->complex) (e:tgs_fa) (w:tgs_fa).
     number_field k /\ adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I))) /\
     w IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
               ==> psi(ring_0(infinite_adele_ring k),
                       ring_mul (finite_adele_ring(ring_of_integers k)) w z) =
                   Cx(&1)) <=>
          ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
          integral_finite_adeles(ring_of_integers k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC
   `io:A->tgs_fa = finite_adele_map (ring_of_integers k,k) I` THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,fa:tgs_fa ring) io`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["io"; "fa"] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_FINITE_ADELE_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(oo:tgs_fa->bool) subring_of fa` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oo"; "fa"] THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:tgs_fa. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  (* cod: the statement for q in k *)
  SUBGOAL_THEN
   `!q. q IN ring_carrier k
        ==> ((!z. z IN oo
                  ==> (psi:tgs_ad->complex)
                      (ring_0(infinite_adele_ring k),
                       ring_mul fa ((io:A->tgs_fa) q) z) = Cx(&1)) <=>
             q IN number_field_codifferent (subfield_generated k {},k) I)`
  (LABEL_TAC "cod") THENL
   [X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["oo"; "fa"; "io"] THEN
    MATCH_MP_TAC ADELIC_CHARACTER_FINITE_PART_CODIFFERENT THEN
    ASM_SIMP_TAC[MIXED_SPACE_TRACE_EMBEDDING_SUM];
    ALL_TAC] THEN
  (* gen: the statement of the idele e for q in k *)
  SUBGOAL_THEN
   `!q. q IN ring_carrier k
        ==> (ring_mul fa (e:tgs_fa) ((io:A->tgs_fa) q) IN oo <=>
             q IN number_field_codifferent (subfield_generated k {},k) I)`
  (LABEL_TAC "gen") THENL
   [X_GEN_TAC `q:A` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["oo"; "fa"; "io"] THEN
    MATCH_MP_TAC FINITE_ADELE_MAP_MUL_DIFFERENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* add: additivity of the finite part *)
  SUBGOAL_THEN
   `!a b. a IN ring_carrier fa /\ b IN ring_carrier fa
          ==> (psi:tgs_ad->complex)
              (ring_0(infinite_adele_ring k),ring_add fa a b) =
              psi(ring_0(infinite_adele_ring k),a) *
              psi(ring_0(infinite_adele_ring k),b)`
  (LABEL_TAC "add") THENL
   [EXPAND_TAC "fa" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ADELIC_CHARACTER_FINITE_ADDITIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* int: psi_fin is trivial on the integral adeles *)
  SUBGOAL_THEN
   `!z. z IN oo
        ==> (psi:tgs_ad->complex)(ring_0(infinite_adele_ring k),z) = Cx(&1)`
  (LABEL_TAC "int") THENL
   [X_GEN_TAC `z:tgs_fa` THEN DISCH_TAC THEN
    REMOVE_THEN "cod" (MP_TAC o SPEC `ring_1 k:A`) THEN
    REWRITE_TAC[RING_1] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                     `I:A->A`] RING_OF_INTEGERS_SUBSET_CODIFFERENT) THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
                   RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                   RING_HOMOMORPHISM_I; SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MESON_TAC[RING_1; RING_OF_INTEGERS];
      DISCH_THEN(MP_TAC o SPEC `z:tgs_fa`) THEN ASM_SIMP_TAC[RING_MUL_LID]];
    ALL_TAC] THEN
  (* e is integral *)
  SUBGOAL_THEN `(e:tgs_fa) IN oo` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oo"] THEN
    MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS;
                 INT_POS] THEN
    EXPAND_TAC "fa" THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  (* apx: approximation by elements of k modulo the integral adeles *)
  SUBGOAL_THEN
   `!a:tgs_fa. a IN ring_carrier fa
        ==> ?q. q IN ring_carrier k /\ ring_sub fa a ((io:A->tgs_fa) q) IN oo`
  (LABEL_TAC "apx") THENL
   [MAP_EVERY EXPAND_TAC ["oo"; "fa"; "io"] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FINITE_ADELE_APPROXIMATION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:A. q IN ring_carrier k ==> (io:A->tgs_fa) q IN ring_carrier fa`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [(* w in the dual lattice ==> e w integral *)
    USE_THEN "apx" (MP_TAC o SPEC `w:tgs_fa`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `q IN number_field_codifferent (subfield_generated (k:A ring) {},k) I`
    ASSUME_TAC THENL
     [REMOVE_THEN "cod" (MP_TAC o SPEC `q:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      X_GEN_TAC `z:tgs_fa` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul fa ((io:A->tgs_fa) q) z =
        ring_add fa (ring_mul fa w z)
          (ring_neg fa (ring_mul fa (ring_sub fa w (io q)) z))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC TGS_RING_3 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_neg fa (ring_mul fa (ring_sub fa w ((io:A->tgs_fa) q)) z) IN oo`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_NEG; IN_SUBRING_MUL]; ALL_TAC] THEN
      USE_THEN "add" (fun th -> ASM_SIMP_TAC[th; RING_MUL]) THEN
      REWRITE_TAC[COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul fa (e:tgs_fa) w =
      ring_add fa (ring_mul fa e ((io:A->tgs_fa) q))
                  (ring_mul fa e (ring_sub fa w (io q)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TGS_RING_4 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL];
    (* e w integral ==> w in the dual lattice *)
    X_GEN_TAC `z:tgs_fa` THEN DISCH_TAC THEN
    USE_THEN "apx" (MP_TAC o SPEC `ring_mul fa w z:tgs_fa`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `q IN number_field_codifferent (subfield_generated (k:A ring) {},k) I`
    ASSUME_TAC THENL
     [REMOVE_THEN "gen" (MP_TAC o SPEC `q:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_mul fa (e:tgs_fa) ((io:A->tgs_fa) q) =
        ring_sub fa (ring_mul fa (ring_mul fa e w) z)
                    (ring_mul fa e (ring_sub fa (ring_mul fa w z) (io q)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC TGS_RING_1 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul fa (w:tgs_fa) z =
      ring_add fa ((io:A->tgs_fa) q) (ring_sub fa (ring_mul fa w z) (io q))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TGS_RING_2 THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    USE_THEN "add" (fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[COMPLEX_MUL_RID] THEN
    USE_THEN "cod" (MP_TAC o SPEC `q:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 fa:tgs_fa`) THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[IN_SUBRING_1]]);;

(* ------------------------------------------------------------------------- *)
(* A finite idele with the valuations of the different exists, and its norm  *)
(* is 1 / |disc k|.                                                          *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_DIFFERENT_EXISTS = prove
 (`!k:A ring.
     number_field k
     ==> ?e:tgs_fa.
           ring_unit (finite_adele_ring(ring_of_integers k)) e /\
           !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
               ==> finite_adele_valuation (ring_of_integers k) P e =
                   &(ideal_valuation (ring_of_integers k) P
                      (number_field_different (subfield_generated k {},k) I))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `\P. ideal_valuation (ring_of_integers (k:A ring)) P
           (number_field_different (subfield_generated k {},k) I)`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `number_field_different (subfield_generated (k:A ring) {},k) I`]
    IDEAL_VALUATION_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS;
                  RING_IDEAL_NUMBER_FIELD_DIFFERENT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC NUMBER_FIELD_DIFFERENT_NONZERO THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
               RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_I]);;

let FINITE_IDELE_NORM_DIFFERENT = prove
 (`!(k:A ring) (e:tgs_fa).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I)))
     ==> finite_idele_norm (ring_of_integers k) e =
         inv(abs(real_of_int(number_field_discriminant k)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `number_field_different (subfield_generated (k:A ring) {},k) I`;
    `e:tgs_fa`] FINITE_IDELE_NORM_IDEAL) THEN
  ASM_REWRITE_TAC[RING_IDEAL_NUMBER_FIELD_DIFFERENT] THEN ANTS_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_DIFFERENT_NONZERO THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; NUMBER_FIELD_IMP_FIELD;
                 RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_I];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IDEAL_NORM_DIFFERENT] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM int_abs_th] THEN
  MP_TAC(SPEC `abs(number_field_discriminant (k:A ring))`
    INT_OF_NUM_OF_INT) THEN
  REWRITE_TAC[INT_ABS_POS] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[int_of_num_th]);;

(* ========================================================================= *)
(* PART 3. The dual side of the zeta integral of the standard function.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The components of products and differences of finite adeles.              *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_RING_COMPONENTS = prove
 (`!(r:A ring) P (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) b.
     prime_ideal r P /\ ~(P = {ring_0 r})
     ==> ring_mul (finite_adele_ring r) a b P =
         ring_mul (fraction_ring(adic_completion_ring r P)) (a P) (b P) /\
         ring_sub (finite_adele_ring r) a b P =
         ring_sub (fraction_ring(adic_completion_ring r P)) (a P) (b P) /\
         ring_1 (finite_adele_ring r) P =
         ring_1 (fraction_ring(adic_completion_ring r P)) /\
         ring_0 (finite_adele_ring r) P =
         ring_0 (fraction_ring(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FINITE_ADELE_RING; FINITE_ADELE_RING_SUB; RESTRICTION;
              IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The idele that is a unit t of U_P^(n) at P and 1 elsewhere is a unit      *)
(* idele.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_HIGHER_UNIT_IDELE = prove
 (`!(k:A ring) P n (t:(num->A->bool)#(num->A->bool)->bool).
     number_field k /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     t IN higher_units_at (ring_of_integers k) P n
     ==> (ring_1(infinite_adele_ring k),
          RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                           ~(Q = {ring_0 k})}
           (\Q. if Q = P then t
                else ring_1(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) Q))))
         IN unit_ideles_outside k {}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:(num->A->bool)#(num->A->bool)->bool) IN
    higher_units_at (ring_of_integers k) P 0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `0`; `n:num`]
      HIGHER_UNITS_AT_ANTIMONO) THEN
    REWRITE_TAC[LE_0; SUBSET] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    HCA_LOCAL_IDELE_HIGHER_UNITS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tt:tgs_fa =
    RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                     ~(Q = {ring_0 k})}
     (\Q. if Q = P then t
          else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    LOCAL_IDELES_UNIT) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_EMPTY] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SND]) THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `tt:tgs_fa`]
    FINITE_ADELE_VALUATION_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
    FINITE_ADELE_VALUATION_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
  EXPAND_TAC "tt" THEN
  REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For a unit t of U_P^(n) at P, d of valuation n + 1 at P and a finite      *)
(* idele y of positive valuation at P: (t - 1) y / d is integral (t the      *)
(* finite idele that is t at P and 1 elsewhere).                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_GAUSS_SHIFT_INTEGRAL = prove
 (`!(k:A ring) (d:tgs_fa) P n t (y:tgs_fa).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     finite_adele_valuation (ring_of_integers k) P d = &(SUC n) /\
     t IN higher_units_at (ring_of_integers k) P n /\
     ring_unit (finite_adele_ring(ring_of_integers k)) y /\
     &0 < finite_adele_valuation (ring_of_integers k) P y
     ==> ring_mul (finite_adele_ring(ring_of_integers k))
           (ring_inv (finite_adele_ring(ring_of_integers k)) d)
           (ring_mul (finite_adele_ring(ring_of_integers k))
              (ring_sub (finite_adele_ring(ring_of_integers k))
                 (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                   ~(Q = {ring_0 k})}
                   (\Q. if Q = P then t
                        else ring_1(fraction_ring(adic_completion_ring
                                                   (ring_of_integers k) Q))))
                 (ring_1(finite_adele_ring(ring_of_integers k))))
              y) IN
         integral_finite_adeles(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `n:num`;
                 `t:(num->A->bool)#(num->A->bool)->bool`]
    LOCAL_HIGHER_UNIT_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tt:tgs_fa =
    RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                     ~(Q = {ring_0 k})}
     (\Q. if Q = P then t
          else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))` THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_EMPTY] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND o CONJUNCT1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SND]) THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `m:tgs_fa = ring_sub fa tt (ring_1 fa)` THEN
  SUBGOAL_THEN
   `(m:tgs_fa) IN ring_carrier fa /\ y IN ring_carrier fa /\
    ring_inv fa (d:tgs_fa) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa d)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_UNIT_IN_CARRIER; RING_INV;
                 RING_UNIT_INV];
    ALL_TAC] THEN
  EXPAND_TAC "fa" THEN
  MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  ABBREV_TAC
   `kq = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                         Q)` THEN
  SUBGOAL_THEN
   `(m:tgs_fa) Q IN ring_carrier kq /\ (y:tgs_fa) Q IN ring_carrier kq /\
    ring_inv fa (d:tgs_fa) Q IN ring_carrier kq`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY (fun t -> MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; t]
        ADELICGL2_FINITE_ADELE_CARTESIAN))
     [`m:tgs_fa`; `y:tgs_fa`; `ring_inv fa (d:tgs_fa):tgs_fa`] THEN
    ASM_REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    REPEAT(DISCH_THEN(MP_TAC o SPEC `Q:A->bool` o CONJUNCT2) THEN
           ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
    FINITE_ADELE_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
    ASSUME_TAC th) THEN
  ASM_CASES_TAC `(m:tgs_fa) Q = ring_0 kq` THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]; ALL_TAC] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `Q:A->bool = P` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((m:tgs_fa) Q = ring_0 kq)` THEN
    EXPAND_TAC "m" THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "tt" THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((y:tgs_fa) P = ring_0 kq) /\ ~(ring_inv fa (d:tgs_fa) P = ring_0 kq)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["kq"; "fa"] THEN CONJ_TAC THEN
    MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
      ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers (k:A ring)) P
      (ring_mul fa (ring_inv fa (d:tgs_fa)) (ring_mul fa m y)) =
    --(&(SUC n)) +
    finite_adele_valuation (ring_of_integers k) P m +
    finite_adele_valuation (ring_of_integers k) P y`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `m:tgs_fa`;
                   `y:tgs_fa`] FINITE_ADELE_VALUATION_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `ring_inv fa (d:tgs_fa):tgs_fa`;
                   `ring_mul fa (m:tgs_fa) y`] FINITE_ADELE_VALUATION_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `d:tgs_fa`]
      FINITE_ADELE_VALUATION_INV) THEN
    ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `n:num`;
                 `tt:tgs_fa`] HIGHER_UNITS_AT_FINITE_ADELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `(tt:tgs_fa) P = (t:(num->A->bool)#(num->A->bool)->bool)`
  SUBST1_TAC THENL
   [EXPAND_TAC "tt" THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_TAC o CONJUNCT2) THENL
   [UNDISCH_TAC `~((m:tgs_fa) P = ring_0 kq)` THEN
    EXPAND_TAC "m" THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "tt" THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MATCH_MP_TAC RING_SUB_REFL THEN REWRITE_TAC[RING_1];
    REPEAT(POP_ASSUM MP_TAC) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Two ring identities for the translation by a local unit.                  *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_5 = prove
 (`!r (y:A) t x.
        y IN ring_carrier r /\ t IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_neg r (ring_mul r y (ring_mul r t x)) =
            ring_add r (ring_neg r (ring_mul r y x))
              (ring_neg r (ring_mul r y
                 (ring_mul r (ring_sub r t (ring_1 r)) x)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_6 = prove
 (`!r (e:A) d y di m.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ di IN ring_carrier r /\
        m IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r /\
        ring_mul r d di = ring_1 r
        ==> ring_mul r e (ring_neg r (ring_mul r y m)) =
            ring_neg r (ring_mul r di m)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A character of K_P^* whose conductor exponent is n + 1 is not trivial on  *)
(* U_P^(n).                                                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CHARACTER_CONDUCTOR_NONTRIVIAL = prove
 (`!(r:A ring) P (chi:((num->A->bool)#(num->A->bool)->bool)->complex) n.
     local_character_conductor r P chi = SUC n
     ==> ?t. t IN higher_units_at r P n /\ ~(chi t = Cx(&1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[local_character_conductor] THEN
  DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
  MP_TAC(ISPEC
   `\c. !t:(num->A->bool)#(num->A->bool)->bool.
          t IN higher_units_at r P c ==> chi t = Cx(&1)` MINIMAL) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ARITH_RULE `n < SUC n`]]);;

(* ------------------------------------------------------------------------- *)
(* The vanishing of the Gauss integral. e generates the inverse of the dual  *)
(* lattice (psi_fin is trivial on e^-1 O^), the conductor exponent of chi at *)
(* P is the valuation of d and is positive, and E is a set of ideles of      *)
(* positive valuation at P that is stable under the unit ideles: then        *)
(* x |-> exp(-pi |x|^2) psi_fin(-(x / (e d))) chi(x) |x|^s has integral 0    *)
(* over E. (Translate by a unit t of U_P^(n), n + 1 the conductor exponent,  *)
(* with chi_P(t) <> 1: the character psi_fin does not change, by             *)
(* HECKE_GAUSS_SHIFT_INTEGRAL, and chi is multiplied by chi_P(t).)           *)
(* ------------------------------------------------------------------------- *)

let HECKE_GAUSS_INTEGRAL_VANISH = prove
 (`!(k:A ring) mi (psi:tgs_ad->complex) (chi:tgs_ad->complex) (d:tgs_fa)
    (e:tgs_fa) P (ee:tgs_ad->bool) s.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!w. w IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
          ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
          integral_finite_adeles(ring_of_integers k)
          ==> psi(ring_0(infinite_adele_ring k),w) = Cx(&1)) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     finite_adele_valuation (ring_of_integers k) P d =
     &(local_character_conductor (ring_of_integers k) P
         (hecke_local_character k chi P)) /\
     &0 < finite_adele_valuation (ring_of_integers k) P d /\
     (!x. x IN ee
          ==> ring_unit (adele_ring k) x /\
              &0 < finite_adele_valuation (ring_of_integers k) P (SND x)) /\
     (!x u. x IN ee /\ u IN unit_ideles_outside k {}
            ==> ring_mul (adele_ring k) u x IN ee)
     ==> measure_integral mi
          (\x. if x IN ee
               then Cx(exp(--pi * sum (complex_embeddings k)
                                      (\e. norm(FST x e) pow 2))) *
                    psi(ring_0(infinite_adele_ring k),
                        ring_neg (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                           (ring_inv (finite_adele_ring(ring_of_integers k))
                             (ring_mul
                               (finite_adele_ring(ring_of_integers k)) e d))
                           (SND x))) *
                    chi x * Cx(idele_norm k x) cpow s
               else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the local unit *)
  SUBGOAL_THEN
   `?n. local_character_conductor (ring_of_integers (k:A ring)) P
          (hecke_local_character k (chi:tgs_ad->complex) P) = SUC n`
  (X_CHOOSE_TAC `n:num`) THENL
   [MATCH_MP_TAC(MESON[num_CASES] `~(m = 0) ==> ?n. m = SUC n`) THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `&0 < finite_adele_valuation (ring_of_integers (k:A ring)) P
             (d:tgs_fa)` THEN
    ASM_REWRITE_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t:(num->A->bool)#(num->A->bool)->bool`
    STRIP_ASSUME_TAC o MATCH_MP LOCAL_CHARACTER_CONDUCTOR_NONTRIVIAL) THEN
  ABBREV_TAC
   `tt:tgs_fa =
    RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                     ~(Q = {ring_0 k})}
     (\Q. if Q = P then t
          else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))` THEN
  ABBREV_TAC
   `a:tgs_ad = (ring_1(infinite_adele_ring (k:A ring)),tt:tgs_fa)` THEN
  SUBGOAL_THEN `(a:tgs_ad) IN unit_ideles_outside k {}` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "tt"] THEN
    MATCH_MP_TAC LOCAL_HIGHER_UNIT_IDELE THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:tgs_ad->complex) a = hecke_local_character k chi P t`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "tt"] THEN REWRITE_TAC[hecke_local_character];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:tgs_ad`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `idele_norm k (a:tgs_ad) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_INTEGRAL_UNITS THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "a" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(a:tgs_ad) = ring_1(infinite_adele_ring (k:A ring)) /\
    SND a = (tt:tgs_fa)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "a" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers (k:A ring))) (tt:tgs_fa)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:tgs_ad`] ADELE_RING_UNIT_SND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_TRANSLATE_EIGEN_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring (k:A ring))`; `a:tgs_ad`;
    `(chi:tgs_ad->complex) a`] THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
                   (mi:tgs_ad measure_space)` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  X_GEN_TAC `x:tgs_ad` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:tgs_ad) IN ee` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(ring_mul (adele_ring k) (a:tgs_ad) x IN ee)`
     (fun th -> ASM_REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((x:tgs_ad) IN ee)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `x = ring_mul (adele_ring k) (ring_inv (adele_ring k) (a:tgs_ad))
                   (ring_mul (adele_ring k) a x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                   RING_MUL_LINV; RING_MUL_LID];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
        UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `a:tgs_ad` o MATCH_MP
        (REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM] IN_SUBGROUP_INV)) THEN
      ASM_REWRITE_TAC[UNIT_GROUP]]] THEN
  SUBGOAL_THEN `ring_mul (adele_ring k) (a:tgs_ad) x IN ee` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (x:tgs_ad) /\
    &0 < finite_adele_valuation (ring_of_integers (k:A ring)) P (SND x)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID] THEN
  ASM_SIMP_TAC[CBDRST_ADELE_PARTS; RING_MUL_LID] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:tgs_fa) d) IN ring_carrier fa /\
    tt IN ring_carrier fa /\
    ring_inv fa (d:tgs_fa) IN ring_carrier fa /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa /\
    ring_mul fa d (ring_inv fa d) = ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `y1:tgs_fa = ring_inv fa (ring_mul fa e d)` THEN
  MP_TAC(ISPECL [`fa:tgs_fa ring`; `y1:tgs_fa`; `tt:tgs_fa`; `SND(x:tgs_ad)`]
    TGS_RING_5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `mm:tgs_fa = ring_mul fa (ring_sub fa tt (ring_1 fa)) (SND(x:tgs_ad))` THEN
  SUBGOAL_THEN `(mm:tgs_fa) IN ring_carrier fa` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `psi:tgs_ad->complex`;
    `ring_neg fa (ring_mul fa (y1:tgs_fa) (SND(x:tgs_ad)))`;
    `ring_neg fa (ring_mul fa (y1:tgs_fa) mm)`]
    ADELIC_CHARACTER_FINITE_ADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(psi:tgs_ad->complex)
     (ring_0(infinite_adele_ring k),
      ring_neg fa (ring_mul fa (y1:tgs_fa) mm)) = Cx(&1)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`fa:tgs_fa ring`; `e:tgs_fa`; `d:tgs_fa`; `y1:tgs_fa`;
      `ring_inv fa (d:tgs_fa)`; `mm:tgs_fa`] TGS_RING_6) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] IN_SUBRING_NEG)) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `d:tgs_fa`; `P:A->bool`; `n:num`;
      `t:(num->A->bool)#(num->A->bool)->bool`; `SND(x:tgs_ad)`]
      HECKE_GAUSS_SHIFT_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `gx = Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e'. norm(FST(x:tgs_ad) e') pow 2)))` THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The valuation of a product of two finite ideles.                          *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_VALUATION_MUL = prove
 (`!(r:A ring) P (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) b.
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     ring_unit (finite_adele_ring r) a /\ ring_unit (finite_adele_ring r) b
     ==> finite_adele_valuation r P (ring_mul (finite_adele_ring r) a b) =
         finite_adele_valuation r P a + finite_adele_valuation r P b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_VALUATION_MUL THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN CONJ_TAC THEN
  MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* An integral finite idele has valuations >= 0.                             *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FINITE_IDELE_VALUATION_POS = prove
 (`!(r:A ring) P (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     ring_unit (finite_adele_ring r) y /\ y IN integral_finite_adeles r
     ==> &0 <= finite_adele_valuation r P y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`;
    `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_ADELE_VALUATION_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; FINITE_IDELE_COMPONENT_NONZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC
   `(y:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
    integral_finite_adeles r` THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a unit idele keeps the valuations of the finite part    *)
(* and its integrality.                                                      *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELE_MUL_VALUATION = prove
 (`!(k:A ring) (u:tgs_ad) (x:tgs_ad).
     number_field k /\ u IN unit_ideles_outside k {} /\
     ring_unit (adele_ring k) x
     ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) u x) /\
         (SND x IN integral_finite_adeles(ring_of_integers k)
          ==> SND(ring_mul (adele_ring k) u x) IN
              integral_finite_adeles(ring_of_integers k)) /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> finite_adele_valuation (ring_of_integers k) P
                    (SND(ring_mul (adele_ring k) u x)) =
                  finite_adele_valuation (ring_of_integers k) P (SND x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `u:tgs_ad`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_UNIT_MUL] THEN REWRITE_TAC[CBDRST_ADELE_PARTS] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND o
    check (fun th -> concl th = `ring_unit (adele_ring k) (x:tgs_ad)`)) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `SND(u:tgs_ad)`; `SND(x:tgs_ad)`]
      FINITE_IDELE_VALUATION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `SND(u:tgs_ad)`]
      FINITE_ADELE_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN
    DISCH_THEN(MP_TAC o SPEC `P:A->bool`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* If the integral of hh vanishes over every unit-stable set of ideles of    *)
(* positive valuation at P, for each prime P of a finite set t, then it      *)
(* vanishes over every unit-stable set E of ideles with integral finite part *)
(* that some prime of t divides. (Induction on t: E splits by the valuation  *)
(* at one prime.)                                                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_INTEGRAL_VANISH_PRIMES = prove
 (`!(k:A ring) mi (hh:tgs_ad->complex).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     measure_integrable mi
      (\x. if ring_unit (adele_ring k) x /\
              SND x IN integral_finite_adeles(ring_of_integers k)
           then hh x else Cx(&0))
     ==> !t. FINITE t
             ==> (!P. P IN t
                      ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})) /\
                 (!P ee. P IN t /\
                        (!x. x IN ee
                             ==> ring_unit (adele_ring k) x /\
                                 &0 < finite_adele_valuation
                                        (ring_of_integers k) P (SND x)) /\
                        (!x u. x IN ee /\ u IN unit_ideles_outside k {}
                               ==> ring_mul (adele_ring k) u x IN ee)
                        ==> measure_integral mi
                              (\x. if x IN ee then hh x else Cx(&0)) = Cx(&0))
                 ==> !ee. (!x. x IN ee
                              ==> ring_unit (adele_ring k) x /\
                                  SND x IN integral_finite_adeles
                                            (ring_of_integers k)) /\
                         (!x u. x IN ee /\ u IN unit_ideles_outside k {}
                                ==> ring_mul (adele_ring k) u x IN ee)
                         ==> measure_integral mi
                              (\x. if x IN ee /\
                                      (?P. P IN t /\
                                           ~(finite_adele_valuation
                                              (ring_of_integers k) P
                                              (SND x) = &0))
                                   then hh x else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:A->bool`; `t:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pr") (LABEL_TAC "van")) THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN USE_THEN "van" MATCH_MP_TAC THEN
    EXISTS_TAC `P':A->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `ee:tgs_ad->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eint") (LABEL_TAC "estab")) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `E1 = {x:tgs_ad | x IN ee /\
                     ~(finite_adele_valuation (ring_of_integers (k:A ring)) P
                         (SND x) = &0)}` THEN
  ABBREV_TAC
   `E0 = {x:tgs_ad | x IN ee /\
                     finite_adele_valuation (ring_of_integers (k:A ring)) P
                         (SND x) = &0}` THEN
  ABBREV_TAC
   `E2 = {x:tgs_ad | x IN E0 /\
                     ?Q. Q IN t /\
                         ~(finite_adele_valuation (ring_of_integers (k:A ring))
                             Q (SND x) = &0)}` THEN
  (* stability of the three sets under the unit ideles *)
  SUBGOAL_THEN
   `!xx. xx = E1 \/ xx = E0 \/ xx = E2
        ==> (!x:tgs_ad. x IN xx
                 ==> x IN ee) /\
            (!x u. x IN xx /\ u IN unit_ideles_outside k {}
                   ==> ring_mul (adele_ring (k:A ring)) u x IN xx)`
  (LABEL_TAC "stab") THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["E2"; "E0"; "E1"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[] THEN
    REPEAT STRIP_TAC THEN
    ASM_SMT_TAC[UNIT_IDELE_MUL_VALUATION];
    ALL_TAC] THEN
  (* measurability, and the integrability of hh on the three sets *)
  SUBGOAL_THEN
   `!xx. xx = E1 \/ xx = E0 \/ xx = E2
        ==> measure_integrable mi
              (\x:tgs_ad. if x IN xx then (hh:tgs_ad->complex) x else Cx(&0))`
  (LABEL_TAC "integ") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "stab" (MP_TAC o SPEC `xx:tgs_ad->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `mi:tgs_ad measure_space`;
                   `unit_ideles_outside (k:A ring) {}`; `xx:tgs_ad->bool`]
      IDELE_STABLE_MEASURABLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE;
                   UNIT_IDELES_OUTSIDE_RING_1] THEN
      ASM_MESON_TAC[];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL
     [`mi:tgs_ad measure_space`; `xx:tgs_ad->bool`;
      `\x:tgs_ad. if ring_unit (adele_ring k) x /\
                     SND x IN integral_finite_adeles(ring_of_integers k)
                  then (hh:tgs_ad->complex) x else Cx(&0)`]
      MEASURE_INTEGRABLE_ON_MEASURABLE_SET) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:tgs_ad` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (x:tgs_ad) /\
      SND x IN integral_finite_adeles(ring_of_integers (k:A ring))`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the decomposition *)
  SUBGOAL_THEN
   `(\x:tgs_ad. if x IN ee /\
                   (?Q. (Q = P \/ Q IN t) /\
                        ~(finite_adele_valuation (ring_of_integers (k:A ring))
                            Q (SND x) = &0))
                then (hh:tgs_ad->complex) x else Cx(&0)) =
    (\x. (if x IN E1 then hh x else Cx(&0)) +
         (if x IN E2 then hh x else Cx(&0)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:tgs_ad` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["E2"; "E0"; "E1"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REWRITE_TAC[TAUT `(p \/ q) /\ r <=> p /\ r \/ q /\ r`; EXISTS_OR_THM;
                UNWIND_THM2] THEN
    ASM_CASES_TAC `(x:tgs_ad) IN ee` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
    ASM_CASES_TAC
     `finite_adele_valuation (ring_of_integers (k:A ring)) P
        (SND(x:tgs_ad)) = &0` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mi:tgs_ad measure_space`;
    `\x:tgs_ad. if x IN E1 then (hh:tgs_ad->complex) x else Cx(&0)`;
    `\x:tgs_ad. if x IN E2 then (hh:tgs_ad->complex) x else Cx(&0)`]
    MEASURE_INTEGRAL_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "integ" MATCH_MP_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a = Cx(&0) /\ b = Cx(&0) ==> a + b = Cx(&0)`) THEN
  CONJ_TAC THENL
   [USE_THEN "van" MATCH_MP_TAC THEN EXISTS_TAC `P:A->bool` THEN
    REWRITE_TAC[] THEN
    USE_THEN "stab" (MP_TAC o SPEC `E1:tgs_ad->bool`) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:tgs_ad` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (x:tgs_ad) /\
      SND x IN integral_finite_adeles(ring_of_integers (k:A ring))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `SND(x:tgs_ad)`] INTEGRAL_FINITE_IDELE_VALUATION_POS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:tgs_ad) IN E1` THEN EXPAND_TAC "E1" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN INT_ARITH_TAC;
    USE_THEN "ih" (MP_TAC o SPEC `E0:tgs_ad->bool`) THEN ANTS_TAC THENL
     [USE_THEN "stab" (MP_TAC o SPEC `E0:tgs_ad->bool`) THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `x:tgs_ad` THEN EXPAND_TAC "E2" THEN
      REWRITE_TAC[IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* An idele with integral finite part that is a unit at the primes of d (an  *)
(* integral finite idele) lies in r (1 + d O^) for a unit idele r.           *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_IDELE_UNIT_CONGRUENCE = prove
 (`!(k:A ring) (d:tgs_fa) (x:tgs_ad).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P d) /\
     ring_unit (adele_ring k) x /\
     SND x IN integral_finite_adeles(ring_of_integers k) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          &0 < finite_adele_valuation (ring_of_integers k) P d
          ==> finite_adele_valuation (ring_of_integers k) P (SND x) = &0)
     ==> ?r. r IN unit_ideles_outside k {} /\
             ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                 SND(ring_mul (adele_ring k) (ring_inv (adele_ring k) r) x) =
                 ring_add (finite_adele_ring(ring_of_integers k))
                  (ring_1(finite_adele_ring(ring_of_integers k)))
                  (ring_mul (finite_adele_ring(ring_of_integers k)) d z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `sb = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              &0 < finite_adele_valuation (ring_of_integers k) P
                     (d:tgs_fa)}` THEN
  ABBREV_TAC `r:tgs_ad = idele_part_at k sb (x:tgs_ad)` THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `x:tgs_ad`]
    RSZT_PART_AT_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP ADELE_RING_UNIT_SND (ASSUME t)))
   [`ring_unit (adele_ring k) (r:tgs_ad)`;
    `ring_unit (adele_ring k) (x:tgs_ad)`] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P (SND(r:tgs_ad)) =
            &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(P:A->bool) IN sb` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `finite_adele_valuation (ring_of_integers (k:A ring)) P
        (SND(x:tgs_ad))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[finite_adele_valuation] THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(P:A->bool) IN sb` THEN EXPAND_TAC "sb" THEN
      SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:tgs_ad) IN unit_ideles_outside k {}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_EMPTY] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `SND(r:tgs_ad)`]
      FINITE_ADELE_VALUATION_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `r:tgs_ad` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u:tgs_ad = ring_mul (adele_ring k) (ring_inv (adele_ring k) r) x` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (u:tgs_ad) /\
    ring_mul (adele_ring k) (r:tgs_ad) u = x`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC; RING_INV;
                 RING_UNIT_IN_CARRIER; RING_MUL_RINV; RING_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
      (SND(r:tgs_ad)) (SND(u:tgs_ad)) = SND(x:tgs_ad)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[CBDRST_ADELE_PARTS];
    ALL_TAC] THEN
  MATCH_MP_TAC RSZT_CONG_IMP_INDICATOR THEN
  EXISTS_TAC `sb:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN EXPAND_TAC "sb" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC(INT_ARITH `&0 <= x /\ ~(&0 < x) ==> x:int = &0`) THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM];
    EXISTS_TAC
     `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
      SIMP_TAC[IN_SUBRING_0];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(P:A->bool) IN sb` THEN EXPAND_TAC "sb" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1;
                 RING_UNIT_IN_CARRIER] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      FINITE_ADELE_RING_COMPONENTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
      MP_TAC(CONJUNCT1(ISPECL [`SND(r:tgs_ad)`; `SND(u:tgs_ad)`] th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `SND(r:tgs_ad) P IN
      ring_carrier(fraction_ring(adic_completion_ring
                                  (ring_of_integers (k:A ring)) P)) /\
      SND(u:tgs_ad) P IN
      ring_carrier(fraction_ring(adic_completion_ring
                                  (ring_of_integers k) P)) /\
      ~(SND(r:tgs_ad) P =
        ring_0(fraction_ring(adic_completion_ring (ring_of_integers k) P)))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `SND(r:tgs_ad)`]
          ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; IN_CARTESIAN_PRODUCT;
                     IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `SND(u:tgs_ad)`]
          ADELICGL2_FINITE_ADELE_CARTESIAN) THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; IN_CARTESIAN_PRODUCT;
                     IN_ELIM_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_IDELE_COMPONENT_NONZERO THEN
        ASM_REWRITE_TAC[ETA_AX]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    FIRST_X_ASSUM(fun th ->
      SUBST1_TAC(SYM(MATCH_MP th (ASSUME `(P:A->bool) IN sb`)))) THEN
    DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `SND(r:tgs_ad) (P:A->bool)`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL_RID];
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `SND(r:tgs_ad)`; `SND(u:tgs_ad)`]
      FINITE_IDELE_VALUATION_MUL) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[INT_ADD_LID] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_FINITE_IDELE_VALUATION_POS THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two more ring identities.                                                 *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_7 = prove
 (`!r (a:A) b bi x.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        bi IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r b bi = ring_1 r
        ==> ring_mul r (ring_mul r a b) (ring_mul r bi x) = ring_mul r a x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_8 = prove
 (`!r (u:A) d z z'.
        u IN ring_carrier r /\ d IN ring_carrier r /\
        z IN ring_carrier r /\ z' IN ring_carrier r /\
        ring_mul r u (ring_add r (ring_1 r) (ring_mul r d z')) =
        ring_add r (ring_1 r) (ring_mul r d z)
        ==> u = ring_add r (ring_1 r)
                  (ring_mul r d (ring_sub r z (ring_mul r u z')))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The ideles with integral finite part that are units at the primes of an   *)
(* integral finite idele d are the disjoint union of finitely many           *)
(* translates, by unit ideles r i with infinite part 1, of the ideles with   *)
(* finite part in 1 + d O^.                                                  *)
(* ------------------------------------------------------------------------- *)

let STANDARD_SUPPORT_COSETS = prove
 (`!(k:A ring) (d:tgs_fa).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P d)
     ==> ?n (r:num->tgs_ad).
          (!i. i < n
               ==> r i IN unit_ideles_outside k {} /\
                   FST(r i) = ring_1(infinite_adele_ring k)) /\
          (!x. ring_unit (adele_ring k) x /\
               SND x IN integral_finite_adeles(ring_of_integers k) /\
               (!P. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\
                    &0 < finite_adele_valuation (ring_of_integers k) P d
                    ==> finite_adele_valuation (ring_of_integers k) P
                          (SND x) = &0)
               ==> ?i. i < n /\
                       ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                           SND(ring_mul (adele_ring k)
                                 (ring_inv (adele_ring k) (r i)) x) =
                           ring_add (finite_adele_ring(ring_of_integers k))
                            (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul
                              (finite_adele_ring(ring_of_integers k)) d z)) /\
          (!x i j z z'.
               ring_unit (adele_ring k) x /\ i < n /\ j < n /\
               z IN integral_finite_adeles(ring_of_integers k) /\
               z' IN integral_finite_adeles(ring_of_integers k) /\
               SND(ring_mul (adele_ring k)
                     (ring_inv (adele_ring k) (r i)) x) =
               ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k)))
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z) /\
               SND(ring_mul (adele_ring k)
                     (ring_inv (adele_ring k) (r j)) x) =
               ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k)))
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z')
               ==> i = j) /\
          (!x i z.
               ring_unit (adele_ring k) x /\ i < n /\
               z IN integral_finite_adeles(ring_of_integers k) /\
               SND(ring_mul (adele_ring k)
                     (ring_inv (adele_ring k) (r i)) x) =
               ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k)))
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
               ==> SND x IN integral_finite_adeles(ring_of_integers k) /\
                   !P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\
                       &0 < finite_adele_valuation (ring_of_integers k) P d
                       ==> finite_adele_valuation (ring_of_integers k) P
                             (SND x) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `(oo:tgs_fa->bool) subring_of fa` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oo"; "fa"] THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:tgs_fa. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:tgs_fa) IN oo` ASSUME_TAC THENL
   [EXPAND_TAC "oo" THEN
    MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "fa" THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:tgs_fa`] RSZT_CD_COSETS) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num->tgs_ad` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ru")
    (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
    UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sg") THEN
  (* facts on the members of the unit ideles *)
  SUBGOAL_THEN
   `!u:tgs_ad. u IN unit_ideles_outside k {}
        ==> ring_unit (adele_ring k) u /\
            u IN ring_carrier(adele_ring k) /\
            ring_inv (adele_ring k) u IN ring_carrier(adele_ring k) /\
            ring_unit (adele_ring k) (ring_inv (adele_ring k) u) /\
            ring_inv (adele_ring k) u IN unit_ideles_outside k {} /\
            ring_mul (adele_ring k) u (ring_inv (adele_ring k) u) =
            ring_1(adele_ring k) /\
            SND u IN oo /\ SND u IN ring_carrier fa`
  (LABEL_TAC "wf") THENL
   [X_GEN_TAC `u:tgs_ad` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `u:tgs_ad`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
    ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_UNIT_INV;
                 RING_MUL_RINV] THEN
    USE_THEN "sg" (MP_TAC o SPEC `u:tgs_ad` o MATCH_MP
      (REWRITE_RULE[IMP_CONJ; RIGHT_FORALL_IMP_THM] IN_SUBGROUP_INV)) THEN
    ASM_REWRITE_TAC[UNIT_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    (* existence *)
    X_GEN_TAC `x:tgs_ad` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `d:tgs_fa`; `x:tgs_ad`]
      INTEGRAL_IDELE_UNIT_CONGRUENCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r0:tgs_ad` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC))) THEN
    USE_THEN "ex" (MP_TAC o SPEC `r0:tgs_ad`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z':tgs_fa` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(r:num->tgs_ad) i IN unit_ideles_outside k {}`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
      check (fun th -> concl th = `ring_unit (adele_ring k) (x:tgs_ad)`)) THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (ring_inv (adele_ring k) ((r:num->tgs_ad) i)) x =
      ring_mul (adele_ring k)
        (ring_mul (adele_ring k) (ring_inv (adele_ring k) (r i)) r0)
        (ring_mul (adele_ring k) (ring_inv (adele_ring k) r0) x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC TGS_RING_7 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[CBDRST_ADELE_PARTS] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `ring_add fa (ring_add fa z' z)
                  (ring_mul fa d (ring_mul fa (z':tgs_fa) z))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC RING_CONGRUENCE_ONE_MUL THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    (* uniqueness *)
    MAP_EVERY X_GEN_TAC
     [`x:tgs_ad`; `i:num`; `j:num`; `z:tgs_fa`; `z':tgs_fa`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(r:num->tgs_ad) i IN unit_ideles_outside k {} /\
      r j IN unit_ideles_outside k {}`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
      check (fun th -> concl th = `ring_unit (adele_ring k) (x:tgs_ad)`)) THEN
    USE_THEN "un" (MATCH_MP_TAC o SPEC `(r:num->tgs_ad) j`) THEN
    ASM_SIMP_TAC[] THEN
    ABBREV_TAC
     `w:tgs_ad = ring_mul (adele_ring k)
                   (ring_inv (adele_ring k) ((r:num->tgs_ad) i)) (r j)` THEN
    SUBGOAL_THEN `(w:tgs_ad) IN unit_ideles_outside k {}` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN
      MP_TAC(ISPECL
       [`unit_group(adele_ring (k:A ring))`;
        `unit_ideles_outside (k:A ring) {}`;
        `ring_inv (adele_ring k) ((r:num->tgs_ad) i)`;
        `(r:num->tgs_ad) j`] IN_SUBGROUP_MUL) THEN
      ASM_SIMP_TAC[UNIT_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[RING_MUL_LINV] THEN CONJ_TAC THENL
       [USE_THEN "sg" (MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
        REWRITE_TAC[UNIT_GROUP];
        EXISTS_TAC `ring_0 fa:tgs_fa` THEN
        REWRITE_TAC[adele_ring; PROD_RING] THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1; IN_SUBRING_0]]]
    THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (w:tgs_ad)
        (ring_mul (adele_ring k) (ring_inv (adele_ring k) (r (j:num))) x) =
      ring_mul (adele_ring k) (ring_inv (adele_ring k) (r (i:num))) x`
    MP_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC TGS_RING_7 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `SND:tgs_ad->tgs_fa`) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [CBDRST_ADELE_PARTS] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `ring_sub fa z (ring_mul fa (SND(w:tgs_ad)) z'):tgs_fa` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC TGS_RING_8 THEN ASM_SIMP_TAC[];
    (* the translates lie in the set *)
    MAP_EVERY X_GEN_TAC [`x:tgs_ad`; `i:num`; `z:tgs_fa`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(r:num->tgs_ad) i IN unit_ideles_outside k {}`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
      check (fun th -> concl th = `ring_unit (adele_ring k) (x:tgs_ad)`)) THEN
    ABBREV_TAC
     `a:tgs_ad = ring_mul (adele_ring k)
                   (ring_inv (adele_ring k) ((r:num->tgs_ad) i)) x` THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (a:tgs_ad) /\
      x = ring_mul (adele_ring k) ((r:num->tgs_ad) i) a`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL_ASSOC; RING_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `SND(a:tgs_ad) IN (oo:tgs_fa->bool)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_1];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `(r:num->tgs_ad) i`; `a:tgs_ad`]
      UNIT_IDELE_MUL_VALUATION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "val"))) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `SND(a:tgs_ad) IN (oo:tgs_fa->bool)` THEN
      EXPAND_TAC "oo" THEN REWRITE_TAC[];
      DISCH_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "oo" THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    USE_THEN "val" (MP_TAC o SPEC `P:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "fa" THEN
    MATCH_MP_TAC FINITE_ADELE_VALUATION_ONE_ADD_MUL THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Three more ring identities.                                               *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_9 = prove
 (`!r (e:A) d y x.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r
        ==> ring_mul r e (ring_mul r d (ring_mul r y x)) = x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_10 = prove
 (`!r (y:A) t d z.
        y IN ring_carrier r /\ t IN ring_carrier r /\
        d IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_neg r (ring_mul r y
              (ring_mul r t (ring_add r (ring_1 r) (ring_mul r d z)))) =
            ring_add r (ring_neg r (ring_mul r y t))
              (ring_neg r (ring_mul r y (ring_mul r t (ring_mul r d z))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_11 = prove
 (`!r (e:A) d y t z.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ t IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r
        ==> ring_mul r e (ring_neg r (ring_mul r y
              (ring_mul r t (ring_mul r d z)))) =
            ring_neg r (ring_mul r t z)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral over the ideles with integral finite part of a function hh   *)
(* whose integral vanishes over the unit-stable sets of ideles divisible by  *)
(* a prime of d, and which on the translates r i (1 + d O^) is tau i times a *)
(* function ff supported on 1 + d O^: the sum of the tau i times the         *)
(* integral of ff. (n, r as in STANDARD_SUPPORT_COSETS.)                     *)
(* ------------------------------------------------------------------------- *)

let IDELE_INTEGRAL_UNIT_COSETS = prove
 (`!(k:A ring) mi (d:tgs_fa) (hh:tgs_ad->complex) (fz:tgs_ad->complex)
    n (r:num->tgs_ad) (tw:num->complex).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P d) /\
     (!i. i < n
          ==> r i IN unit_ideles_outside k {} /\
              FST(r i) = ring_1(infinite_adele_ring k)) /\
     (!x. ring_unit (adele_ring k) x /\
          SND x IN integral_finite_adeles(ring_of_integers k) /\
          (!P. prime_ideal (ring_of_integers k) P /\
               ~(P = {ring_0 k}) /\
               &0 < finite_adele_valuation (ring_of_integers k) P d
               ==> finite_adele_valuation (ring_of_integers k) P
                     (SND x) = &0)
          ==> ?i. i < n /\
                  ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      SND(ring_mul (adele_ring k)
                            (ring_inv (adele_ring k) (r i)) x) =
                      ring_add (finite_adele_ring(ring_of_integers k))
                       (ring_1(finite_adele_ring(ring_of_integers k)))
                       (ring_mul
                         (finite_adele_ring(ring_of_integers k)) d z)) /\
     (!x i j z z'.
          ring_unit (adele_ring k) x /\ i < n /\ j < n /\
          z IN integral_finite_adeles(ring_of_integers k) /\
          z' IN integral_finite_adeles(ring_of_integers k) /\
          SND(ring_mul (adele_ring k)
                (ring_inv (adele_ring k) (r i)) x) =
          ring_add (finite_adele_ring(ring_of_integers k))
           (ring_1(finite_adele_ring(ring_of_integers k)))
           (ring_mul (finite_adele_ring(ring_of_integers k)) d z) /\
          SND(ring_mul (adele_ring k)
                (ring_inv (adele_ring k) (r j)) x) =
          ring_add (finite_adele_ring(ring_of_integers k))
           (ring_1(finite_adele_ring(ring_of_integers k)))
           (ring_mul (finite_adele_ring(ring_of_integers k)) d z')
          ==> i = j) /\
     (!x i z.
          ring_unit (adele_ring k) x /\ i < n /\
          z IN integral_finite_adeles(ring_of_integers k) /\
          SND(ring_mul (adele_ring k)
                (ring_inv (adele_ring k) (r i)) x) =
          ring_add (finite_adele_ring(ring_of_integers k))
           (ring_1(finite_adele_ring(ring_of_integers k)))
           (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
          ==> SND x IN integral_finite_adeles(ring_of_integers k) /\
              !P. prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\
                  &0 < finite_adele_valuation (ring_of_integers k) P d
                  ==> finite_adele_valuation (ring_of_integers k) P
                        (SND x) = &0) /\
     (!P ee. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            &0 < finite_adele_valuation (ring_of_integers k) P d /\
            (!x. x IN ee
                 ==> ring_unit (adele_ring k) x /\
                     &0 < finite_adele_valuation (ring_of_integers k) P
                            (SND x)) /\
            (!x u. x IN ee /\ u IN unit_ideles_outside k {}
                   ==> ring_mul (adele_ring k) u x IN ee)
            ==> measure_integral mi (\x. if x IN ee then hh x else Cx(&0)) =
                Cx(&0)) /\
     (!i x z. i < n /\ ring_unit (adele_ring k) x /\
              z IN integral_finite_adeles(ring_of_integers k) /\
              SND x =
              ring_add (finite_adele_ring(ring_of_integers k))
               (ring_1(finite_adele_ring(ring_of_integers k)))
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
              ==> hh(ring_mul (adele_ring k) (r i) x) = tw i * fz x) /\
     (!x. ring_unit (adele_ring k) x /\
          ~(?z. z IN integral_finite_adeles(ring_of_integers k) /\
                SND x =
                ring_add (finite_adele_ring(ring_of_integers k))
                 (ring_1(finite_adele_ring(ring_of_integers k)))
                 (ring_mul (finite_adele_ring(ring_of_integers k)) d z))
          ==> fz x = Cx(&0)) /\
     measure_integrable mi
      (\x. if ring_unit (adele_ring k) x /\
              SND x IN integral_finite_adeles(ring_of_integers k)
           then hh x else Cx(&0))
     ==> measure_integral mi
          (\x. if ring_unit (adele_ring k) x /\
                  SND x IN integral_finite_adeles(ring_of_integers k)
               then hh x else Cx(&0)) =
         vsum {i | i < n} tw * measure_integral mi fz`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dpos")
    (CONJUNCTS_THEN2 (LABEL_TAC "ru") (CONJUNCTS_THEN2 (LABEL_TAC "ex")
     (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 (LABEL_TAC "in")
      (CONJUNCTS_THEN2 (LABEL_TAC "van") (CONJUNCTS_THEN2 (LABEL_TAC "tr")
       (CONJUNCTS_THEN2 (LABEL_TAC "ff0") (LABEL_TAC "int")))))))))))) THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN
   `left_invariant_measure (unit_group(adele_ring (k:A ring)))
      (mi:tgs_ad measure_space) /\
    measure_carrier mi = {x | ring_unit (adele_ring k) x}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
                   (mi:tgs_ad measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `sb = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              &0 < finite_adele_valuation (ring_of_integers k) P
                     (d:tgs_fa)}` THEN
  ABBREV_TAC
   `D0 = {x:tgs_ad | ring_unit (adele_ring (k:A ring)) x /\ SND x IN oo}` THEN
  ABBREV_TAC
   `DB = {x:tgs_ad | x IN D0 /\
                     ?P. P IN sb /\
                         ~(finite_adele_valuation (ring_of_integers (k:A ring))
                             P (SND x) = &0)}` THEN
  ABBREV_TAC
   `DA = {x:tgs_ad | x IN D0 /\
                     ~(?P. P IN sb /\
                           ~(finite_adele_valuation
                               (ring_of_integers (k:A ring)) P (SND x) =
                             &0))}` THEN
  ABBREV_TAC
   `A1 = {x:tgs_ad | ring_unit (adele_ring (k:A ring)) x /\
                     ?z. z IN oo /\
                         SND x = ring_add fa (ring_1 fa)
                                   (ring_mul fa (d:tgs_fa) z)}` THEN
  SUBGOAL_THEN `FINITE(sb:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
           ~(P = {ring_0 (ring_of_integers k)}) /\
           ~(finite_adele_valuation (ring_of_integers k) P (d:tgs_fa) =
             &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_VALUATION_FINITE THEN
      EXPAND_TAC "fa" THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      EXPAND_TAC "sb" THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[INT_LT_REFL]];
    ALL_TAC] THEN
  (* stability under the unit ideles, and measurability *)
  SUBGOAL_THEN
   `!xx. xx = D0 \/ xx = DB \/ xx = DA
        ==> (!x:tgs_ad. x IN xx ==> x IN D0) /\
            (!x u. x IN xx /\ u IN unit_ideles_outside k {}
                   ==> ring_mul (adele_ring (k:A ring)) u x IN xx)`
  (LABEL_TAC "stab") THENL
   [SUBGOAL_THEN
     `!x:tgs_ad u. x IN D0 /\ u IN unit_ideles_outside k {}
          ==> ring_mul (adele_ring (k:A ring)) u x IN D0 /\
              !P. P IN sb
                  ==> finite_adele_valuation (ring_of_integers k) P
                        (SND(ring_mul (adele_ring k) u x)) =
                      finite_adele_valuation (ring_of_integers k) P (SND x)`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["D0"; "sb"; "oo"] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `u:tgs_ad`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      ASM_SMT_TAC[UNIT_IDELE_MUL_VALUATION];
      ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["DA"; "DB"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!xx. xx = D0 \/ xx = DB \/ xx = DA
        ==> measure_integrable mi
              (\x:tgs_ad. if x IN xx then (hh:tgs_ad->complex) x else Cx(&0))`
  (LABEL_TAC "integ") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "stab" (MP_TAC o SPEC `xx:tgs_ad->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `mi:tgs_ad measure_space`;
                   `unit_ideles_outside (k:A ring) {}`; `xx:tgs_ad->bool`]
      IDELE_STABLE_MEASURABLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE;
                   UNIT_IDELES_OUTSIDE_RING_1] THEN
      X_GEN_TAC `x:tgs_ad` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:tgs_ad) IN D0` MP_TAC THENL
       [ASM_SMT_TAC[]; EXPAND_TAC "D0" THEN SIMP_TAC[IN_ELIM_THM]];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL
     [`mi:tgs_ad measure_space`; `xx:tgs_ad->bool`;
      `\x:tgs_ad. if ring_unit (adele_ring k) x /\ SND x IN oo
                  then (hh:tgs_ad->complex) x else Cx(&0)`]
      MEASURE_INTEGRABLE_ON_MEASURABLE_SET) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:tgs_ad` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:tgs_ad) IN D0` MP_TAC THENL
     [ASM_SMT_TAC[];
      EXPAND_TAC "D0" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  (* the decomposition into the part without and with a prime of d *)
  SUBGOAL_THEN
   `(\x:tgs_ad. if ring_unit (adele_ring (k:A ring)) x /\ SND x IN oo
                then (hh:tgs_ad->complex) x else Cx(&0)) =
    (\x. (if x IN DA then hh x else Cx(&0)) +
         (if x IN DB then hh x else Cx(&0)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:tgs_ad` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["DA"; "DB"; "D0"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `ring_unit (adele_ring (k:A ring)) (x:tgs_ad) /\ SND x IN oo` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
    ASM_CASES_TAC
     `?P. P IN sb /\
          ~(finite_adele_valuation (ring_of_integers (k:A ring)) P
              (SND(x:tgs_ad)) = &0)` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mi:tgs_ad measure_space`;
    `\x:tgs_ad. if x IN DA then (hh:tgs_ad->complex) x else Cx(&0)`;
    `\x:tgs_ad. if x IN DB then (hh:tgs_ad->complex) x else Cx(&0)`]
    MEASURE_INTEGRAL_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "integ" MATCH_MP_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `measure_integral mi
     (\x:tgs_ad. if x IN DB then (hh:tgs_ad->complex) x else Cx(&0)) =
    Cx(&0)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mi:tgs_ad measure_space`;
                   `hh:tgs_ad->complex`] IDELE_INTEGRAL_VANISH_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `sb:(A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`P:A->bool`; `ee:tgs_ad->bool`] THEN STRIP_TAC THEN
      USE_THEN "van" MATCH_MP_TAC THEN EXISTS_TAC `P:A->bool` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(P:A->bool) IN sb` THEN
      EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN(MP_TAC o SPEC `D0:tgs_ad->bool`) THEN ANTS_TAC THENL
       [USE_THEN "stab" (MP_TAC o SPEC `D0:tgs_ad->bool`) THEN
        REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "D0" THEN SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
        EXPAND_TAC "DB" THEN REWRITE_TAC[IN_ELIM_THM]]];
    REWRITE_TAC[COMPLEX_ADD_RID]] THEN
  (* facts on the representatives *)
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_unit (adele_ring (k:A ring)) ((r:num->tgs_ad) i) /\
            ring_unit (adele_ring k) (ring_inv (adele_ring k) (r i))`
  (LABEL_TAC "runit") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(r:num->tgs_ad) i`]
      UNIT_IDELES_OUTSIDE_EMPTY) THEN
    ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A1:tgs_ad->bool) IN measure_sets mi` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `mi:tgs_ad measure_space`;
      `{u:tgs_ad | u IN unit_ideles_outside k {} /\
                   ?z. z IN oo /\
                       SND u = ring_add fa (ring_1 fa)
                                 (ring_mul fa (d:tgs_fa) z)}`;
      `A1:tgs_ad->bool`] IDELE_STABLE_MEASURABLE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `d:tgs_fa`] RSZT_CD_OPEN) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
          UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
        REWRITE_TAC[UNIT_GROUP];
        EXISTS_TAC `ring_0 fa:tgs_fa` THEN
        REWRITE_TAC[adele_ring; PROD_RING] THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "oo" THEN
        MP_TAC(ISPEC `ring_of_integers (k:A ring)`
          INTEGRAL_FINITE_ADELES_SUBRING) THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO; RING_ADD_RZERO; RING_1;
                     RING_UNIT_IN_CARRIER]];
      EXPAND_TAC "A1" THEN SIMP_TAC[IN_ELIM_THM];
      EXPAND_TAC "A1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:tgs_ad`; `u:tgs_ad`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z':tgs_fa` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`k:A ring`; `u:tgs_ad`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      REWRITE_TAC[CBDRST_ADELE_PARTS] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `ring_of_integers (k:A ring)`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(d:tgs_fa) IN ring_carrier fa /\ z IN ring_carrier fa /\
        z' IN ring_carrier fa`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "fa" THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
        ASM_MESON_TAC[subring_of; SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN `(d:tgs_fa) IN oo` ASSUME_TAC THENL
       [EXPAND_TAC "oo" THEN
        MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
        ASM_SIMP_TAC[] THEN EXPAND_TAC "fa" THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        ALL_TAC] THEN
      EXISTS_TAC
       `ring_add fa (ring_add fa z' z)
                    (ring_mul fa d (ring_mul fa (z':tgs_fa) z))` THEN
      CONJ_TAC THENL
       [ASM_MESON_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC RING_CONGRUENCE_ONE_MUL THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1]];
    ALL_TAC] THEN
  (* the part without a prime of d: the translates of 1 + d O^ *)
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `mi:tgs_ad measure_space`;
    `A1:tgs_ad->bool`; `DA:tgs_ad->bool`; `hh:tgs_ad->complex`;
    `r:num->tgs_ad`; `n:num`] MEASURE_INTEGRAL_FINITE_TRANSLATES_SUM) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "A1" THEN SIMP_TAC[IN_ELIM_THM];
      MAP_EVERY EXPAND_TAC ["DA"; "D0"] THEN SIMP_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:tgs_ad` THEN MAP_EVERY EXPAND_TAC ["DA"; "D0"; "sb"] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "ex" (MP_TAC o SPEC `x:tgs_ad`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "A1" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_MUL];
        EXISTS_TAC `z:tgs_fa` THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "A1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN USE_THEN "un" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:tgs_ad`; `z:tgs_fa`; `z':tgs_fa`] THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:tgs_ad`; `i:num`] THEN EXPAND_TAC "A1" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC)))) THEN
      USE_THEN "in" (MP_TAC o SPECL [`x:tgs_ad`; `i:num`; `z:tgs_fa`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MAP_EVERY EXPAND_TAC ["DA"; "D0"; "sb"] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      USE_THEN "integ" MATCH_MP_TAC THEN REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < n
        ==> measure_integral mi
             (\x:tgs_ad. if x IN A1
                         then (hh:tgs_ad->complex)
                              (ring_mul (adele_ring (k:A ring))
                                 ((r:num->tgs_ad) i) x)
                         else Cx(&0)) =
            (tw:num->complex) i * measure_integral mi (fz:tgs_ad->complex)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `measure_integral mi (\x:tgs_ad. (tw:num->complex) i * fz x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:tgs_ad` THEN DISCH_TAC THEN EXPAND_TAC "A1" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC) THEN
        USE_THEN "tr" MATCH_MP_TAC THEN EXISTS_TAC `z:tgs_fa` THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
        USE_THEN "ff0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {i:num | i < n}
         (\i. tw i * measure_integral mi (fz:tgs_ad->complex))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN REWRITE_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the dual side on a translate r (1 + d O^), r a unit      *)
(* idele with infinite part 1: psi_fin(-(r x / (e d))) = psi_fin(-(r / (e    *)
(* d))) there, since e generates the inverse of the dual lattice.            *)
(* ------------------------------------------------------------------------- *)

let TATE_DUAL_COSET_VALUE = prove
 (`!(k:A ring) (psi:tgs_ad->complex) (chi:tgs_ad->complex) (d:tgs_fa)
    (e:tgs_fa) (r:tgs_ad) (x:tgs_ad) z s.
     number_field k /\ adelic_additive_character k psi /\
     hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!w. w IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
          ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
          integral_finite_adeles(ring_of_integers k)
          ==> psi(ring_0(infinite_adele_ring k),w) = Cx(&1)) /\
     r IN unit_ideles_outside k {} /\
     FST r = ring_1(infinite_adele_ring k) /\
     ring_unit (adele_ring k) x /\
     z IN integral_finite_adeles(ring_of_integers k) /\
     SND x = ring_add (finite_adele_ring(ring_of_integers k))
               (ring_1(finite_adele_ring(ring_of_integers k)))
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
     ==> Cx(exp(--pi * sum (complex_embeddings k)
                 (\e. norm(FST(ring_mul (adele_ring k) r x) e) pow 2))) *
         psi(ring_0(infinite_adele_ring k),
             ring_neg (finite_adele_ring(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                (ring_inv (finite_adele_ring(ring_of_integers k))
                  (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
                (SND(ring_mul (adele_ring k) r x)))) *
         chi(ring_mul (adele_ring k) r x) *
         Cx(idele_norm k (ring_mul (adele_ring k) r x)) cpow s =
         (chi r *
          psi(ring_0(infinite_adele_ring k),
              ring_neg (finite_adele_ring(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k))
                 (ring_inv (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
                 (SND r)))) *
         (Cx(exp(--pi * sum (complex_embeddings k)
                              (\e. norm(FST x e) pow 2))) * Cx(&1)) *
         chi x * Cx(idele_norm k x) cpow s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:tgs_ad`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  SUBGOAL_THEN `idele_norm k (r:tgs_ad) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_INTEGRAL_UNITS THEN
    ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
    check (fun th -> concl th = `ring_unit (adele_ring k) (x:tgs_ad)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID] THEN
  ASM_SIMP_TAC[CBDRST_ADELE_PARTS; RING_MUL_LID] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `(oo:tgs_fa->bool) subring_of fa` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oo"; "fa"] THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:tgs_fa) d) IN ring_carrier fa /\
    SND(r:tgs_ad) IN ring_carrier fa /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\ z IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL] THEN
    ASM_SMT_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `y1:tgs_fa = ring_inv fa (ring_mul fa e d)` THEN
  MP_TAC(ISPECL [`fa:tgs_fa ring`; `y1:tgs_fa`; `SND(r:tgs_ad)`; `d:tgs_fa`;
                 `z:tgs_fa`] TGS_RING_10) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_mul fa (SND(r:tgs_ad)) (ring_mul fa (d:tgs_fa) z) IN ring_carrier fa`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `psi:tgs_ad->complex`;
    `ring_neg fa (ring_mul fa (y1:tgs_fa) (SND(r:tgs_ad)))`;
    `ring_neg fa (ring_mul fa (y1:tgs_fa)
       (ring_mul fa (SND(r:tgs_ad)) (ring_mul fa d z)))`]
    ADELIC_CHARACTER_FINITE_ADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(psi:tgs_ad->complex)
     (ring_0(infinite_adele_ring k),
      ring_neg fa (ring_mul fa (y1:tgs_fa)
        (ring_mul fa (SND(r:tgs_ad)) (ring_mul fa d z)))) = Cx(&1)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`fa:tgs_fa ring`; `e:tgs_fa`; `d:tgs_fa`; `y1:tgs_fa`;
                   `SND(r:tgs_ad)`; `z:tgs_fa`] TGS_RING_11) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC IN_SUBRING_NEG THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `gx = Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e'. norm(FST(x:tgs_ad) e') pow 2)))` THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the dual side after the translation by the idele         *)
(* (1,1/(e d)): the dual lattice of d O^ becomes O^.                         *)
(* ------------------------------------------------------------------------- *)

let TATE_DUAL_TRANSLATE_VALUE = prove
 (`!(k:A ring) (psi:tgs_ad->complex) (chi:tgs_ad->complex) (d:tgs_fa)
    (e:tgs_fa) (x:tgs_ad) s.
     number_field k /\ hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!w. w IN ring_carrier(finite_adele_ring(ring_of_integers k))
          ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
                    ==> psi(ring_0(infinite_adele_ring k),
                            ring_mul (finite_adele_ring(ring_of_integers k))
                              w z) = Cx(&1)) <=>
               ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
               integral_finite_adeles(ring_of_integers k))) /\
     ring_unit (adele_ring k) x
     ==> (Cx(exp(--pi * sum (complex_embeddings k)
           (\e'. norm(FST(ring_mul (adele_ring k)
                  (ring_1(infinite_adele_ring k),
                   ring_inv (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
                  x) e') pow 2))) *
          (if !z. z IN integral_finite_adeles(ring_of_integers k)
                  ==> psi(ring_0(infinite_adele_ring k),
                          ring_mul (finite_adele_ring(ring_of_integers k))
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                             d
                             (SND(ring_mul (adele_ring k)
                               (ring_1(infinite_adele_ring k),
                                ring_inv
                                 (finite_adele_ring(ring_of_integers k))
                                 (ring_mul
                                   (finite_adele_ring(ring_of_integers k))
                                   e d))
                               x))) z) = Cx(&1)
           then psi(ring_0(infinite_adele_ring k),
                    ring_neg (finite_adele_ring(ring_of_integers k))
                     (SND(ring_mul (adele_ring k)
                       (ring_1(infinite_adele_ring k),
                        ring_inv (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                           e d))
                       x)))
           else Cx(&0))) *
         chi(ring_mul (adele_ring k)
              (ring_1(infinite_adele_ring k),
               ring_inv (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
              x) *
         Cx(idele_norm k
             (ring_mul (adele_ring k)
               (ring_1(infinite_adele_ring k),
                ring_inv (finite_adele_ring(ring_of_integers k))
                 (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
               x)) cpow s =
         (chi(ring_1(infinite_adele_ring k),
              ring_inv (finite_adele_ring(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k)) e d)) *
          Cx(idele_norm k
              (ring_1(infinite_adele_ring k),
               ring_inv (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) e d)))
          cpow s) *
         (if ring_unit (adele_ring k) x /\
             SND x IN integral_finite_adeles(ring_of_integers k)
          then Cx(exp(--pi * sum (complex_embeddings k)
                                 (\e'. norm(FST x e') pow 2))) *
               psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k))
                      (ring_inv (finite_adele_ring(ring_of_integers k))
                        (ring_mul (finite_adele_ring(ring_of_integers k))
                          e d))
                      (SND x))) *
               chi x * Cx(idele_norm k x) cpow s
          else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:tgs_fa) d) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa (ring_mul fa e d)) /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  ABBREV_TAC `y1:tgs_fa = ring_inv fa (ring_mul fa e d)` THEN
  ABBREV_TAC
   `a1:tgs_ad = (ring_1(infinite_adele_ring (k:A ring)),y1:tgs_fa)` THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (a1:tgs_ad)` ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(a1:tgs_ad) = ring_1(infinite_adele_ring (k:A ring)) /\
    SND a1 = (y1:tgs_fa)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "a1" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o
    check (fun th -> concl th = `ring_unit (adele_ring k) (x:tgs_ad)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  SUBGOAL_THEN `SND(x:tgs_ad) IN ring_carrier fa` ASSUME_TAC THENL
   [EXPAND_TAC "fa" THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; CX_MUL] THEN
  MP_TAC(ISPECL [`Cx(idele_norm k (a1:tgs_ad))`;
                 `Cx(idele_norm k (x:tgs_ad))`; `s:complex`]
    CPOW_MUL_REAL) THEN
  ASM_SIMP_TAC[REAL_CX; RE_CX; REAL_LT_IMP_LE; IDELE_NORM_POS] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CBDRST_ADELE_PARTS; RING_MUL_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mul fa (d:tgs_fa) (ring_mul fa y1 (SND(x:tgs_ad)))`) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`fa:tgs_fa ring`; `e:tgs_fa`; `d:tgs_fa`; `y1:tgs_fa`;
                 `SND(x:tgs_ad)`] TGS_RING_9) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `gx = Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e'. norm(FST(x:tgs_ad) e') pow 2)))` THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The dual side: for a Hecke character chi whose conductor exponents are    *)
(* the valuations of the finite idele d, the zeta integral of the dual       *)
(* standard function is a constant times (|disc k| / |d|)^s times the zeta   *)
(* integral of the standard function, at every s where the dual integrand is *)
(* integrable.                                                               *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_STANDARD_DUAL = prove
 (`!(k:A ring) mi (psi:tgs_ad->complex) (chi:tgs_ad->complex) (d:tgs_fa).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P d =
              &(local_character_conductor (ring_of_integers k) P
                  (hecke_local_character k chi P)))
     ==> ?c. !s. measure_integrable mi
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
                                   (finite_adele_ring(ring_of_integers k))
                                   (SND x))
                         else Cx(&0))) *
                       chi x * Cx(idele_norm k x) cpow s)
                 ==> measure_integral mi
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
                           chi x * Cx(idele_norm k x) cpow s) =
                     c *
                     Cx(abs(real_of_int(number_field_discriminant k)) /
                        finite_idele_norm (ring_of_integers k) d) cpow s *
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
                           chi x * Cx(idele_norm k x) cpow s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_0(ring_of_integers (k:A ring)) = ring_0 k`
  ASSUME_TAC THENL [REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:tgs_fa` STRIP_ASSUME_TAC o
    MATCH_MP FINITE_IDELE_DIFFERENT_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:tgs_ad->complex`; `e:tgs_fa`]
    FINITE_ADELE_CHARACTER_DUAL_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dual") THEN
  MP_TAC(ISPECL [`k:A ring`; `e:tgs_fa`] FINITE_IDELE_NORM_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> &0 <= finite_adele_valuation (ring_of_integers k) P (d:tgs_fa)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `d:tgs_fa`] STANDARD_SUPPORT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `r:num->tgs_ad`
   (CONJUNCTS_THEN2 (LABEL_TAC "ru") (CONJUNCTS_THEN2 (LABEL_TAC "ex")
     (CONJUNCTS_THEN2 (LABEL_TAC "un") (LABEL_TAC "in")))))) THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:tgs_fa) d) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa (ring_mul fa e d)) /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_unit fa (ring_mul fa e d) /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  ABBREV_TAC `y1:tgs_fa = ring_inv fa (ring_mul fa e d)` THEN
  ABBREV_TAC
   `a1:tgs_ad = (ring_1(infinite_adele_ring (k:A ring)),y1:tgs_fa)` THEN
  EXISTS_TAC
   `(chi:tgs_ad->complex) a1 *
    vsum {i:num | i < n}
         (\i. chi((r:num->tgs_ad) i) *
              (psi:tgs_ad->complex)
              (ring_0(infinite_adele_ring k),
               ring_neg fa (ring_mul fa y1 (SND(r i)))))` THEN
  X_GEN_TAC `s:complex` THEN DISCH_THEN(LABEL_TAC "gint") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  SUBGOAL_THEN
   `left_invariant_measure (unit_group(adele_ring (k:A ring)))
      (mi:tgs_ad measure_space) /\
    measure_carrier mi = {x | ring_unit (adele_ring k) x}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
                   (mi:tgs_ad measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (a1:tgs_ad)` ASSUME_TAC THENL
   [EXPAND_TAC "a1" THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the norm of the translating idele *)
  SUBGOAL_THEN
   `idele_norm k (a1:tgs_ad) =
    abs(real_of_int(number_field_discriminant (k:A ring))) /
    finite_idele_norm (ring_of_integers k) (d:tgs_fa)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!P. prime_ideal (ring_of_integers (k:A ring)) P /\
          ~(P = {ring_0 (ring_of_integers k)})
          ==> FINITE(ring_carrier(quotient_ring (ring_of_integers k) P))`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `infinite_idele_norm k (ring_1(infinite_adele_ring (k:A ring))) = &1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`;
        `(ring_1(infinite_adele_ring (k:A ring)),ring_1 fa):tgs_ad`]
        IDELE_NORM_INTEGRAL_UNITS) THEN
      MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_1 fa:tgs_fa`]
        FINITE_IDELE_NORM_INTEGRAL_UNITS) THEN
      MP_TAC(ISPEC `ring_of_integers (k:A ring)`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
      ASM_REWRITE_TAC[idele_norm; RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN
      DISCH_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_1; RING_UNIT_1; RING_INV_1; REAL_MUL_RID];
      ALL_TAC] THEN
    EXPAND_TAC "a1" THEN ASM_REWRITE_TAC[idele_norm; REAL_MUL_LID] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
                   `ring_mul fa (e:tgs_fa) d`; `y1:tgs_fa`]
      FINITE_IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `e:tgs_fa`; `d:tgs_fa`]
      FINITE_IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_1 fa:tgs_fa`]
      FINITE_IDELE_NORM_INTEGRAL_UNITS) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `d:tgs_fa`]
      FINITE_IDELE_NORM_POS) THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_UNIT_1; RING_INV_1] THEN
    DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `&0 < finite_idele_norm (ring_of_integers (k:A ring)) (d:tgs_fa)` THEN
    ASM_CASES_TAC
     `abs(real_of_int(number_field_discriminant (k:A ring))) = &0`
    THENL
     [ASM_REWRITE_TAC[REAL_INV_0; REAL_MUL_LZERO; REAL_OF_NUM_EQ; ARITH_EQ];
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  (* the translation by a1 *)
  ABBREV_TAC
   `rr = \x:tgs_ad.
      if ring_unit (adele_ring (k:A ring)) x /\ SND x IN oo
      then Cx(exp(--pi * sum (complex_embeddings k)
                             (\e'. norm(FST x e') pow 2))) *
           (psi:tgs_ad->complex)
           (ring_0(infinite_adele_ring k),
            ring_neg fa (ring_mul fa y1 (SND x))) *
           (chi:tgs_ad->complex) x * Cx(idele_norm k x) cpow s
      else Cx(&0)` THEN
  ABBREV_TAC
   `q1 = (chi:tgs_ad->complex) a1 * Cx(idele_norm k a1) cpow s` THEN
  SUBGOAL_THEN `~(q1 = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "q1" THEN
    ASM_SIMP_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ; REAL_LT_IMP_NZ;
                 IDELE_NORM_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring (k:A ring))`; `mi:tgs_ad measure_space`;
    `a1:tgs_ad`;
    `\x:tgs_ad.
       (Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST x e) pow 2))) *
        (if !z. z IN oo
                ==> (psi:tgs_ad->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul fa (ring_mul fa d (SND x)) z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),ring_neg fa (SND x))
         else Cx(&0))) *
       (chi:tgs_ad->complex) x * Cx(idele_norm k x) cpow s`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL
   [`mi:tgs_ad measure_space`;
    `\x:tgs_ad.
       (Cx(exp(--pi * sum (complex_embeddings (k:A ring))
            (\e. norm(FST(ring_mul (adele_ring k) a1 x) e) pow 2))) *
        (if !z. z IN oo
                ==> (psi:tgs_ad->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul fa
                      (ring_mul fa d (SND(ring_mul (adele_ring k) a1 x)))
                      z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg fa (SND(ring_mul (adele_ring k) a1 x)))
         else Cx(&0))) *
       (chi:tgs_ad->complex) (ring_mul (adele_ring k) a1 x) *
       Cx(idele_norm k (ring_mul (adele_ring k) a1 x)) cpow s`;
    `\x:tgs_ad. q1 * (rr:tgs_ad->complex) x`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:tgs_ad` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["rr"; "q1"; "a1"; "y1"; "oo"; "fa"] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC TATE_DUAL_TRANSLATE_VALUE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRABLE_COMPLEX_LMUL_EQ] THEN
  REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  (* psi_fin is trivial on e^-1 O^ *)
  SUBGOAL_THEN
   `!w:tgs_fa. w IN ring_carrier fa /\ ring_mul fa e w IN oo
        ==> (psi:tgs_ad->complex)(ring_0(infinite_adele_ring k),w) = Cx(&1)`
  (LABEL_TAC "eprop") THENL
   [X_GEN_TAC `w:tgs_fa` THEN STRIP_TAC THEN
    USE_THEN "dual" (MP_TAC o SPEC `w:tgs_fa`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 fa:tgs_fa`) THEN
    ASM_SIMP_TAC[RING_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_SUBRING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:tgs_ad measure_space`; `d:tgs_fa`;
    `\x:tgs_ad.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e'. norm(FST x e') pow 2))) *
        (psi:tgs_ad->complex)
        (ring_0(infinite_adele_ring k),
         ring_neg fa (ring_mul fa y1 (SND x))) *
        (chi:tgs_ad->complex) x * Cx(idele_norm k x) cpow s`;
    `\x:tgs_ad.
        (Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e. norm(FST x e) pow 2))) *
         (if ?z. z IN oo /\
                 SND x = ring_add fa (ring_1 fa) (ring_mul fa (d:tgs_fa) z)
          then Cx(&1) else Cx(&0))) *
        (chi:tgs_ad->complex) x * Cx(idele_norm k x) cpow s`;
    `n:num`; `r:num->tgs_ad`;
    `\i. (chi:tgs_ad->complex)((r:num->tgs_ad) i) *
         (psi:tgs_ad->complex)
         (ring_0(infinite_adele_ring (k:A ring)),
          ring_neg fa (ring_mul fa y1 (SND(r i))))`]
    IDELE_INTEGRAL_UNIT_COSETS) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P:A->bool`; `ee:tgs_ad->bool`] THEN STRIP_TAC THEN
      MAP_EVERY EXPAND_TAC ["y1"; "fa"] THEN
      MATCH_MP_TAC HECKE_GAUSS_INTEGRAL_VANISH THEN
      EXISTS_TAC `P:A->bool` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`i:num`; `x:tgs_ad`; `z:tgs_fa`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `?z. z IN oo /\
            SND(x:tgs_ad) =
            ring_add fa (ring_1 fa) (ring_mul fa (d:tgs_fa) z)`
       (fun th -> REWRITE_TAC[th])
      THENL [EXISTS_TAC `z:tgs_fa` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXPAND_TAC ["y1"; "fa"] THEN
      MATCH_MP_TAC TATE_DUAL_COSET_VALUE THEN EXISTS_TAC `z:tgs_fa` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:tgs_ad` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]];
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "q1" THEN
    CONV_TAC COMPLEX_RING]);;

(* ========================================================================= *)
(* PART 4. The Fourier transforms of the standard functions.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The transform of the tensor of the Gaussian with parameter pi and a       *)
(* Schwartz-Bruhat function h of the finite adeles, for a character with     *)
(* standard infinite part: a constant times the same Gaussian times the      *)
(* finite transform of h for a Haar measure nu of the finite adeles (the     *)
(* proof of CBDRST_GAUSSIAN_TENSOR_FOURIER_STANDARD of FLT/                  *)
(* cbd_rs_lattice.ml, for every h and with the finite transform written      *)
(* out).                                                                     *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_TENSOR_FOURIER_FINITE = prove
 (`!(k:A ring) m (psi:tgs_ad->complex).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e)))))
     ==> ?cm nu.
           &0 < cm /\
           haar_measure
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k)) nu /\
           !h w. schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                                 h /\
                 w IN ring_carrier(adele_ring k)
                 ==> measure_integral m
                      (\v. psi(ring_neg (adele_ring k)
                                 (ring_mul (adele_ring k) v w)) *
                           Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST v e) pow 2))) *
                           h(SND v)) =
                     Cx cm *
                     Cx(exp(--pi * sum (complex_embeddings k)
                                       (\e. norm(FST w e) pow 2))) *
                     measure_integral nu
                      (\v. psi(ring_0 (infinite_adele_ring k),
                               ring_neg (finite_adele_ring(ring_of_integers k))
                                (ring_mul
                                  (finite_adele_ring(ring_of_integers k))
                                  v (SND w))) *
                           h v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `mi:((A->complex)->complex)measure_space` o
    MATCH_MP INFINITE_ADELE_RING_HAAR) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `nu:(tgs_fa)measure_space`
    (ASSUME_TAC o CONJUNCT1) o MATCH_MP FINITE_ADELE_RING_HAAR) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:(tgs_ad)measure_space`;
    `mi:((A->complex)->complex)measure_space`; `nu:(tgs_fa)measure_space`;
    `psi:tgs_ad->complex`] APSB_MSI_PT_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt"))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mi:((A->complex)->complex)measure_space`]
   APSB_MSI_MU_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `mq = pushforward_measure (mixed_space_map (k:A ring))
           (ring_carrier(mixed_space_ring k))
           (mi:((A->complex)->complex)measure_space)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`real_infinite_places (k:A ring)`; `complex_infinite_places (k:A ring)`;
    `mq:(((A->real)->real)#((A->real)->complex))measure_space`]
   CBDRST_MSI_FT_GAU_C) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE; GSYM MIXED_SPACE_RING_SHAPE;
                 GSYM MIXED_SPACE_TOPOLOGY_SHAPE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MIXED_SPACE_RING_SHAPE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ga"))) THEN
  MAP_EVERY EXISTS_TAC [`c0 * c1:real`; `nu:(tgs_fa)measure_space`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:tgs_fa->complex`; `w:tgs_ad`] THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `measure_integral m
     (\v:tgs_ad.
        (psi:tgs_ad->complex)
        (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
        (\x:((A->real)->real)#((A->real)->complex).
           Cx(exp(--(pi * (sum (real_infinite_places k)
                               (\v. FST x v pow 2) +
                           sum (complex_infinite_places k)
                               (\v. &2 * norm(SND x v) pow 2))))))
        (mixed_space_map k (FST v)) *
        (h:tgs_fa->complex)(SND v))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN X_GEN_TAC `v:tgs_ad` THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CBDRST_HAAR_MEASURE_CARRIER th]) THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[REAL_MUL_LNEG] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INFINITE_ADELE_NORM_SUM_MIXED THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL
   [`\x:((A->real)->real)#((A->real)->complex).
       Cx(exp(--(pi * (sum (real_infinite_places (k:A ring))
                           (\v. FST x v pow 2) +
                       sum (complex_infinite_places k)
                           (\v. &2 * norm(SND x v) pow 2)))))`;
    `h:tgs_fa->complex`; `w:tgs_ad`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `pi`; `&2 * pi`] MIXED_SCHWARTZ_GAUSSIAN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PI_POS] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  USE_THEN "ga" (MP_TAC o SPEC `mixed_space_map k (FST(w:tgs_ad))`) THEN
  SUBGOAL_THEN
   `FST(w:tgs_ad) IN ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(w:tgs_ad) IN ring_carrier(adele_ring k)` THEN
    GEN_REWRITE_TAC LAND_CONV [CBDRST_ADELE_PARTS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `FST(w:tgs_ad)`]
    INFINITE_ADELE_NORM_SUM_MIXED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[REAL_MUL_LNEG; CX_MUL; COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The lattice y O^ of the finite adeles, y a finite idele: it is open and   *)
(* has finite positive Haar measure.                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_LATTICE_MEASURE = prove
 (`!(k:A ring) nu (y:tgs_fa).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     ring_unit (finite_adele_ring(ring_of_integers k)) y
     ==> {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                  v = ring_mul (finite_adele_ring(ring_of_integers k)) y z}
         IN measure_finite nu /\
         &0 < measure_value nu
               {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                        v = ring_mul (finite_adele_ring(ring_of_integers k))
                              y z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `fat = finite_adele_topology(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  MP_TAC(ISPECL [`fa:tgs_fa ring`; `fat:tgs_fa topology`; `y:tgs_fa`]
    CBDRST_TOPOLOGICAL_RING_MUL_UNIT) THEN
  ASM_REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC
   `lam = {v:tgs_fa | ?z. z IN oo /\ v = ring_mul fa (y:tgs_fa) z}` THEN
  SUBGOAL_THEN `compact_in fat (lam:tgs_fa->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `lam = IMAGE (\a:tgs_fa. ring_mul fa (y:tgs_fa) a) oo`
    SUBST1_TAC THENL
     [EXPAND_TAC "lam" THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[];
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `fat:tgs_fa topology` THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["fat"; "oo"] THEN
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in fat (lam:tgs_fa->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `lam = {v:tgs_fa | v IN topspace fat /\
                        (\a. ring_mul fa (ring_inv fa (y:tgs_fa)) a) v IN oo}`
    SUBST1_TAC THENL
     [EXPAND_TAC "lam" THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      X_GEN_TAC `v:tgs_fa` THEN EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC) THEN
        SUBGOAL_THEN `(z:tgs_fa) IN ring_carrier fa` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL; RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                     RING_MUL_LID];
        STRIP_TAC THEN
        EXISTS_TAC `ring_mul fa (ring_inv fa (y:tgs_fa)) v` THEN
        ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_RINV; RING_MUL_LID]];
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `fat:tgs_fa topology` THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXPAND_TAC ["fat"; "oo"] THEN
      MATCH_MP_TAC OPEN_IN_INTEGRAL_FINITE_ADELES THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `(lam:tgs_fa->bool) IN measure_finite nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (fa:tgs_fa ring)`; `fat:tgs_fa topology`;
    `nu:tgs_fa measure_space`; `lam:tgs_fa->bool`] HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[haar_measure; measure_null] THEN
  MP_TAC(ISPECL [`nu:tgs_fa measure_space`; `lam:tgs_fa->bool`]
    MEASURE_VALUE_POS) THEN
  MATCH_MP_TAC(TAUT
   `p /\ (a /\ b ==> c) ==> a ==> (p ==> b) ==> c`) THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `ring_0 fa:tgs_fa` THEN EXPAND_TAC "lam" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `ring_0 fa:tgs_fa` THEN
  ASM_SIMP_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for the integral of a character over a lattice.           *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_12 = prove
 (`!r (y:A) z u.
        y IN ring_carrier r /\ z IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_neg r (ring_mul r (ring_mul r y z) u) =
            ring_mul r (ring_mul r y u) (ring_neg r z) /\
            ring_mul r (ring_mul r y z) u = ring_mul r (ring_mul r y u) z`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_13 = prove
 (`!r (y:A) z0 z x u.
        y IN ring_carrier r /\ z0 IN ring_carrier r /\ z IN ring_carrier r /\
        x IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_add r (ring_mul r y z0) (ring_mul r y z) =
            ring_mul r y (ring_add r z0 z) /\
            (ring_add r (ring_mul r y z0) x = ring_mul r y z
             ==> x = ring_mul r y (ring_sub r z z0)) /\
            ring_neg r (ring_mul r (ring_add r (ring_mul r y z0) x) u) =
            ring_add r (ring_neg r (ring_mul r (ring_mul r y z0) u))
                       (ring_neg r (ring_mul r x u))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral of the character v |-> psi_fin(-(v u)) over the lattice y O^ *)
(* is the measure of the lattice if psi_fin is trivial on (y u) O^, and 0    *)
(* otherwise.                                                                *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL = prove
 (`!(k:A ring) nu (psi:tgs_ad->complex) (y:tgs_fa) (u:tgs_fa).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) y /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> measure_integral nu
          (\v. if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_mul (finite_adele_ring(ring_of_integers k)) y z
               then psi(ring_0(infinite_adele_ring k),
                        ring_neg (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                            v u))
               else Cx(&0)) =
         if !z. z IN integral_finite_adeles(ring_of_integers k)
                ==> psi(ring_0(infinite_adele_ring k),
                        ring_mul (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                            y u) z) = Cx(&1)
         then Cx(measure_value nu
                  {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                           v = ring_mul
                                (finite_adele_ring(ring_of_integers k)) y z})
         else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:tgs_fa measure_space`; `y:tgs_fa`]
    FINITE_ADELE_LATTICE_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `!z:tgs_fa. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier fa /\ b IN ring_carrier fa
          ==> (psi:tgs_ad->complex)
              (ring_0(infinite_adele_ring k),ring_add fa a b) =
              psi(ring_0(infinite_adele_ring k),a) *
              psi(ring_0(infinite_adele_ring k),b)`
  (LABEL_TAC "add") THENL
   [EXPAND_TAC "fa" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ADELIC_CHARACTER_FINITE_ADDITIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:tgs_ad->complex)(ring_0(infinite_adele_ring k),ring_0 fa) = Cx(&1)`
  (LABEL_TAC "zero") THENL
   [UNDISCH_TAC `adelic_additive_character k (psi:tgs_ad->complex)` THEN
    REWRITE_TAC[adelic_additive_character; adele_ring; PROD_RING] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `(\v:tgs_fa.
         if ?z. z IN oo /\ v = ring_mul fa (y:tgs_fa) z
         then (psi:tgs_ad->complex)
              (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa v u))
         else Cx(&0)) =
      (\v. if v IN {v | ?z. z IN oo /\ v = ring_mul fa y z}
           then Cx(&1) else Cx(&0))`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `v:tgs_fa` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`fa:tgs_fa ring`; `y:tgs_fa`; `z:tgs_fa`; `u:tgs_fa`]
        TGS_RING_12) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SMT_TAC[IN_SUBRING_NEG];
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      ASM_SIMP_TAC[MEASURE_INTEGRAL_INDICATOR_CONST] THEN
      REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:tgs_fa` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(z0:tgs_fa) IN ring_carrier fa` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `a:tgs_fa = ring_mul fa y z0` THEN
  SUBGOAL_THEN `(a:tgs_fa) IN ring_carrier fa` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_TRANSLATE_EIGEN_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`ring_additive_group (fa:tgs_fa ring)`; `a:tgs_fa`;
    `(psi:tgs_ad->complex)
     (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa a u))`] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC
     `haar_measure (ring_additive_group (fa:tgs_fa ring))
        (finite_adele_topology(ring_of_integers (k:A ring)))
        (nu:tgs_fa measure_space)` THEN
    SIMP_TAC[haar_measure];
    DISCH_TAC THEN
    USE_THEN "add" (MP_TAC o SPECL
     [`ring_neg fa (ring_mul fa (a:tgs_fa) u)`; `ring_mul fa (a:tgs_fa) u`])
    THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add fa (ring_neg fa (ring_mul fa (a:tgs_fa) u)) (ring_mul fa a u) =
      ring_0 fa`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_ADD_LNEG THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    DISCH_THEN(MP_TAC o SYM) THEN EXPAND_TAC "a" THEN
    MP_TAC(ISPECL [`fa:tgs_fa ring`; `y:tgs_fa`; `z0:tgs_fa`; `u:tgs_fa`]
      TGS_RING_12) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:tgs_fa` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(?z. z IN oo /\ ring_add fa (a:tgs_fa) x = ring_mul fa y z) <=>
    (?z. z IN oo /\ x = ring_mul fa (y:tgs_fa) z)`
  SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_sub fa z z0:tgs_fa` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
      MP_TAC(ISPECL [`fa:tgs_fa ring`; `y:tgs_fa`; `z0:tgs_fa`; `z:tgs_fa`;
                     `x:tgs_fa`; `u:tgs_fa`] TGS_RING_13) THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `ring_add fa z0 z:tgs_fa` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
      MP_TAC(ISPECL [`fa:tgs_fa ring`; `y:tgs_fa`; `z0:tgs_fa`; `z:tgs_fa`;
                     `x:tgs_fa`; `u:tgs_fa`] TGS_RING_13) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MP_TAC(ISPECL [`fa:tgs_fa ring`; `y:tgs_fa`; `z0:tgs_fa`; `z0:tgs_fa`;
                 `x:tgs_fa`; `u:tgs_fa`] TGS_RING_13) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "add" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for the two finite transforms.                            *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_14 = prove
 (`!r (p:A) v u.
        p IN ring_carrier r /\ v IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_neg r (ring_mul r (ring_add r p v) u) =
            ring_add r (ring_neg r (ring_mul r p u))
                       (ring_neg r (ring_mul r v u)) /\
            ring_add r (ring_neg r (ring_mul r v u))
                       (ring_neg r (ring_mul r p v)) =
            ring_neg r (ring_mul r v (ring_add r u p)) /\
            u = ring_add r (ring_neg r p) (ring_add r u p)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_15 = prove
 (`!r (e:A) d y v.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r
        ==> ring_mul r y (ring_mul r e (ring_mul r d v)) = v /\
            ring_mul r d (ring_mul r e (ring_mul r y v)) = v /\
            ring_mul r e (ring_mul r y (ring_mul r d v)) = v`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_16 = prove
 (`!r (p:A) t.
        p IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_add r (ring_add r (ring_neg r p) t) p = t`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The finite transform of the indicator of the coset p0 + d O^.             *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_COSET_INDICATOR_FINITE_FOURIER = prove
 (`!(k:A ring) nu (psi:tgs_ad->complex) (d:tgs_fa) (p0:tgs_fa) (u:tgs_fa).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> measure_integral nu
          (\v. psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) v u)) *
               (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                       v = ring_add (finite_adele_ring(ring_of_integers k))
                             p0
                             (ring_mul
                               (finite_adele_ring(ring_of_integers k)) d z)
                then Cx(&1) else Cx(&0))) =
         Cx(measure_value nu
             {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_mul (finite_adele_ring(ring_of_integers k))
                            d z}) *
         (if !z. z IN integral_finite_adeles(ring_of_integers k)
                 ==> psi(ring_0(infinite_adele_ring k),
                         ring_mul (finite_adele_ring(ring_of_integers k))
                          (ring_mul (finite_adele_ring(ring_of_integers k))
                             d u) z) = Cx(&1)
          then psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) p0 u))
          else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:tgs_fa measure_space`;
                 `psi:tgs_ad->complex`; `d:tgs_fa`; `u:tgs_fa`]
    FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `left_invariant_measure
      (ring_additive_group(finite_adele_ring(ring_of_integers (k:A ring))))
      (nu:tgs_fa measure_space) /\
    measure_carrier nu =
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure
        (ring_additive_group(finite_adele_ring(ring_of_integers (k:A ring))))
        (finite_adele_topology(ring_of_integers k))
        (nu:tgs_fa measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `!z:tgs_fa. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  DISCH_THEN(LABEL_TAC "ch") THEN
  MP_TAC(ISPECL
   [`ring_additive_group (fa:tgs_fa ring)`; `nu:tgs_fa measure_space`;
    `p0:tgs_fa`;
    `\v:tgs_fa.
        (psi:tgs_ad->complex)
        (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa v u)) *
        (if ?z. z IN oo /\ v = ring_add fa p0 (ring_mul fa (d:tgs_fa) z)
         then Cx(&1) else Cx(&0))`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  TRANS_TAC EQ_TRANS
   `measure_integral nu
     (\v:tgs_fa.
        (psi:tgs_ad->complex)
        (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa p0 u)) *
        (if ?z. z IN oo /\ v = ring_mul fa (d:tgs_fa) z
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg fa (ring_mul fa v u))
         else Cx(&0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:tgs_fa` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(?z. z IN oo /\
           ring_add fa p0 v = ring_add fa p0 (ring_mul fa (d:tgs_fa) z)) <=>
      (?z. z IN oo /\ (v:tgs_fa) = ring_mul fa d z)`
    SUBST1_TAC THENL
     [AP_TERM_TAC THEN ABS_TAC THEN
      ASM_CASES_TAC `(z:tgs_fa) IN oo` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_ADD_LCANCEL THEN ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fa:tgs_fa ring`; `p0:tgs_fa`; `v:tgs_fa`; `u:tgs_fa`]
      TGS_RING_14) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `psi:tgs_ad->complex`;
      `ring_neg fa (ring_mul fa (p0:tgs_fa) u)`;
      `ring_neg fa (ring_mul fa (v:tgs_fa) u)`]
      ADELIC_CHARACTER_FINITE_ADDITIVE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    USE_THEN "ch" SUBST1_TAC THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The finite transform of the dual function y |-> psi_fin(-(p0 y)) on the   *)
(* dual lattice of d O^ (which is (e d)^-1 O^, e a finite idele with the     *)
(* valuations of the different).                                             *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_DUAL_INDICATOR_FINITE_FOURIER = prove
 (`!(k:A ring) nu (psi:tgs_ad->complex) (d:tgs_fa) (e:tgs_fa) (p0:tgs_fa)
    (u:tgs_fa).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I))) /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> measure_integral nu
          (\v. psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) v u)) *
               (if !z. z IN integral_finite_adeles(ring_of_integers k)
                       ==> psi(ring_0(infinite_adele_ring k),
                               ring_mul
                                (finite_adele_ring(ring_of_integers k))
                                (ring_mul
                                  (finite_adele_ring(ring_of_integers k))
                                  d v) z) = Cx(&1)
                then psi(ring_0(infinite_adele_ring k),
                         ring_neg (finite_adele_ring(ring_of_integers k))
                          (ring_mul (finite_adele_ring(ring_of_integers k))
                             p0 v))
                else Cx(&0))) =
         Cx(measure_value nu
             {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_mul (finite_adele_ring(ring_of_integers k))
                           (ring_inv (finite_adele_ring(ring_of_integers k))
                             (ring_mul
                               (finite_adele_ring(ring_of_integers k)) e d))
                           z}) *
         (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                 u = ring_add (finite_adele_ring(ring_of_integers k))
                      (ring_neg (finite_adele_ring(ring_of_integers k)) p0)
                      (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
          then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:tgs_ad->complex`; `e:tgs_fa`]
    FINITE_ADELE_CHARACTER_DUAL_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dual") THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (nu:tgs_fa measure_space) =
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure
        (ring_additive_group(finite_adele_ring(ring_of_integers (k:A ring))))
        (finite_adele_topology(ring_of_integers k))
        (nu:tgs_fa measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `!z:tgs_fa. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:tgs_fa) d) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa (ring_mul fa e d)) /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_add fa u p0 IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL; RING_UNIT_INV; RING_ADD];
    ALL_TAC] THEN
  ABBREV_TAC `y1:tgs_fa = ring_inv fa (ring_mul fa e d)` THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:tgs_fa measure_space`;
                 `psi:tgs_ad->complex`; `y1:tgs_fa`;
                 `ring_add fa u p0:tgs_fa`]
    FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ch") THEN
  TRANS_TAC EQ_TRANS
   `measure_integral nu
     (\v:tgs_fa.
        if ?z. z IN oo /\ v = ring_mul fa (y1:tgs_fa) z
        then (psi:tgs_ad->complex)
             (ring_0(infinite_adele_ring k),
              ring_neg fa (ring_mul fa v (ring_add fa u p0)))
        else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:tgs_fa` THEN DISCH_TAC THEN
    USE_THEN "dual" (MP_TAC o SPEC `ring_mul fa (d:tgs_fa) v`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `ring_mul fa (e:tgs_fa) (ring_mul fa d v) IN oo <=>
      (?z. z IN oo /\ v = ring_mul fa (y1:tgs_fa) z)`
    SUBST1_TAC THENL
     [EQ_TAC THENL
       [DISCH_TAC THEN
        EXISTS_TAC `ring_mul fa (e:tgs_fa) (ring_mul fa d v)` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`fa:tgs_fa ring`; `e:tgs_fa`; `d:tgs_fa`;
                       `y1:tgs_fa`; `v:tgs_fa`] TGS_RING_15) THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC) THEN
        MP_TAC(ISPECL [`fa:tgs_fa ring`; `e:tgs_fa`; `d:tgs_fa`;
                       `y1:tgs_fa`; `z:tgs_fa`] TGS_RING_9) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    MP_TAC(ISPECL [`fa:tgs_fa ring`; `p0:tgs_fa`; `v:tgs_fa`; `u:tgs_fa`]
      TGS_RING_14) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`k:A ring`; `psi:tgs_ad->complex`;
      `ring_neg fa (ring_mul fa (v:tgs_fa) u)`;
      `ring_neg fa (ring_mul fa (p0:tgs_fa) v)`]
      ADELIC_CHARACTER_FINITE_ADDITIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL];
    ALL_TAC] THEN
  USE_THEN "ch" SUBST1_TAC THEN
  USE_THEN "dual" (MP_TAC o SPEC
   `ring_mul fa (y1:tgs_fa) (ring_add fa u p0)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fa (e:tgs_fa) (ring_mul fa y1 (ring_add fa u p0)) IN oo <=>
    (?z. z IN oo /\
         u = ring_add fa (ring_neg fa p0) (ring_mul fa (d:tgs_fa) z))`
  SUBST1_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN
      EXISTS_TAC
       `ring_mul fa (e:tgs_fa) (ring_mul fa y1 (ring_add fa u p0))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`fa:tgs_fa ring`; `e:tgs_fa`; `d:tgs_fa`;
                     `y1:tgs_fa`; `ring_add fa u p0:tgs_fa`] TGS_RING_15) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MP_TAC(ISPECL [`fa:tgs_fa ring`; `p0:tgs_fa`; `u:tgs_fa`; `u:tgs_fa`]
        TGS_RING_14) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)];
      DISCH_THEN(X_CHOOSE_THEN `z:tgs_fa` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `ring_add fa u p0 = ring_mul fa (d:tgs_fa) z`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
          [th]) THEN
        MATCH_MP_TAC TGS_RING_16 THEN ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`fa:tgs_fa ring`; `e:tgs_fa`; `d:tgs_fa`;
                     `y1:tgs_fa`; `z:tgs_fa`] TGS_RING_15) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transforms of the Gaussian tensor of the coset p0 + d O^ and  *)
(* of its dual, for a character with standard infinite part: the transform   *)
(* of the first is c1 times the second, and the transform of the second is   *)
(* c2 times the Gaussian tensor of the coset -p0 + d O^ (c1, c2 > 0; no      *)
(* Fourier inversion is used).                                               *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_COSET_INDICATOR_FOURIER = prove
 (`!(k:A ring) m (psi:tgs_ad->complex) d (p0:tgs_fa).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?c1 c2.
          &0 < c1 /\ &0 < c2 /\
          (!w. w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         Cx(exp(--pi * sum (complex_embeddings k)
                                           (\e. norm(FST v e) pow 2))) *
                         (if ?z. z IN integral_finite_adeles
                                       (ring_of_integers k) /\
                                 SND v =
                                 ring_add
                                  (finite_adele_ring(ring_of_integers k)) p0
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
                              (ring_mul
                                (finite_adele_ring(ring_of_integers k))
                                p0 (SND w)))
                    else Cx(&0))) /\
          (!w. w IN ring_carrier(adele_ring k)
               ==> measure_integral m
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
                                    (ring_mul
                                      (finite_adele_ring(ring_of_integers k))
                                      p0 (SND v)))
                          else Cx(&0))) =
                   Cx c2 *
                   Cx(exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST w e) pow 2))) *
                   (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                           SND w =
                           ring_add (finite_adele_ring(ring_of_integers k))
                            (ring_neg
                              (finite_adele_ring(ring_of_integers k)) p0)
                            (ring_mul
                              (finite_adele_ring(ring_of_integers k)) d z)
                    then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:tgs_ad measure_space`; `psi:tgs_ad->complex`]
    GAUSSIAN_TENSOR_FOURIER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` (X_CHOOSE_THEN `nu:tgs_fa measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "g3"))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `dd:tgs_fa` STRIP_ASSUME_TAC o
    MATCH_MP FINITE_IDELE_DIFFERENT_EXISTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:tgs_fa measure_space`; `d:tgs_fa`]
    FINITE_ADELE_LATTICE_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n1 = measure_value (nu:tgs_fa measure_space)
          {v | ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
                   v = ring_mul (finite_adele_ring(ring_of_integers k))
                         (d:tgs_fa) z}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nu:tgs_fa measure_space`;
    `ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
       (ring_mul (finite_adele_ring(ring_of_integers k)) (dd:tgs_fa) d)`]
    FINITE_ADELE_LATTICE_MEASURE) THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_UNIT_MUL] THEN
  ABBREV_TAC
   `n2 = measure_value (nu:tgs_fa measure_space)
          {v | ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
                   v = ring_mul (finite_adele_ring(ring_of_integers k))
                         (ring_inv (finite_adele_ring(ring_of_integers k))
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                              (dd:tgs_fa) d)) z}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`cm * n1:real`; `cm * n2:real`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  SUBGOAL_THEN
   `schwartz_bruhat (finite_adele_topology (ring_of_integers (k:A ring)))
     (\y:tgs_fa.
        if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
               y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                     (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        then Cx(&1) else Cx(&0))`
  (LABEL_TAC "sb1") THENL
   [MATCH_MP_TAC SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `schwartz_bruhat (finite_adele_topology (ring_of_integers (k:A ring)))
     (\y:tgs_fa.
        if !z. z IN integral_finite_adeles(ring_of_integers k)
               ==> (psi:tgs_ad->complex)
                   (ring_0(infinite_adele_ring k),
                    ring_mul (finite_adele_ring(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k)) d y)
                     z) = Cx(&1)
        then psi(ring_0(infinite_adele_ring k),
                 ring_neg (finite_adele_ring(ring_of_integers k))
                  (ring_mul (finite_adele_ring(ring_of_integers k)) p0 y))
        else Cx(&0))`
  (LABEL_TAC "sb2") THENL
   [MATCH_MP_TAC SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC
     `\y:tgs_fa.
        inv(Cx n1) *
        measure_integral (nu:tgs_fa measure_space)
         (\v. (psi:tgs_ad->complex)
              (ring_0(infinite_adele_ring (k:A ring)),
               ring_neg (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) v y)) *
              (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_add (finite_adele_ring(ring_of_integers k))
                            p0
                            (ring_mul
                              (finite_adele_ring(ring_of_integers k)) d z)
               then Cx(&1) else Cx(&0)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN
      X_GEN_TAC `y:tgs_fa` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `nu:tgs_fa measure_space`;
                     `psi:tgs_ad->complex`; `d:tgs_fa`; `p0:tgs_fa`;
                     `y:tgs_fa`]
        FINITE_ADELE_COSET_INDICATOR_FINITE_FOURIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(COMPLEX_FIELD
       `~(a = Cx(&0)) ==> inv a * a * x = x`) THEN
      ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ];
      MP_TAC(ISPECL
       [`finite_adele_topology (ring_of_integers (k:A ring))`;
        `\y:tgs_fa.
           measure_integral (nu:tgs_fa measure_space)
            (\v. (psi:tgs_ad->complex)
                 (ring_0(infinite_adele_ring (k:A ring)),
                  ring_neg (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k)) v y)) *
                 (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                         v = ring_add (finite_adele_ring(ring_of_integers k))
                               p0
                               (ring_mul
                                 (finite_adele_ring(ring_of_integers k))
                                 d z)
                  then Cx(&1) else Cx(&0)))`;
        `\c:complex. inv(Cx n1) * c`] SCHWARTZ_BRUHAT_POSTCOMPOSE) THEN
      REWRITE_TAC[COMPLEX_MUL_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `w:tgs_ad` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THENL
   [USE_THEN "g3" (MP_TAC o SPECL
     [`\y:tgs_fa.
         if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
                y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                      (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
         then Cx(&1) else Cx(&0)`;
      `w:tgs_ad`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nu:tgs_fa measure_space`;
                   `psi:tgs_ad->complex`; `d:tgs_fa`; `p0:tgs_fa`;
                   `SND(w:tgs_ad)`]
      FINITE_ADELE_COSET_INDICATOR_FINITE_FOURIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC];
    USE_THEN "g3" (MP_TAC o SPECL
     [`\y:tgs_fa.
         if !z. z IN integral_finite_adeles(ring_of_integers (k:A ring))
                ==> (psi:tgs_ad->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul (finite_adele_ring(ring_of_integers k))
                      (ring_mul (finite_adele_ring(ring_of_integers k)) d y)
                      z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k)) p0 y))
         else Cx(&0)`;
      `w:tgs_ad`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nu:tgs_fa measure_space`;
                   `psi:tgs_ad->complex`; `d:tgs_fa`; `dd:tgs_fa`;
                   `p0:tgs_fa`; `SND(w:tgs_ad)`]
      FINITE_ADELE_DUAL_INDICATOR_FINITE_FOURIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

remove_type_abbrev "tgs_ad";;
remove_type_abbrev "tgs_fa";;
the_interface := tateglobal_standard_saved_interface;;
type_invention_error := tateglobal_standard_saved_tie;;
