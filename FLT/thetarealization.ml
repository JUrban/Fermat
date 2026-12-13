(* ========================================================================= *)
(* Langlands-Tunnell at 3, the dihedral form by a theta series: the          *)
(* assembly. The theta level lift of a theta kernel datum is a bounded       *)
(* genuine cuspidal realization of the dihedral eigensystem at every pins of *)
(* every Siegel union, and the theta theorem follows from the existence of a *)
(* datum (two main theorems).                                                *)
(*                                                                           *)
(* Setting and notation as in FLT/thetadatum.ml: k and m number fields       *)
(* on one type, m of degree 2 over k (the inclusion is I), k without real    *)
(* embedding, chi a Hecke character of m of finite order, s the conjugation  *)
(* of m over k, mu a Haar measure of the ideles of m, d a fundamental domain *)
(* of the principal ideles of m, (S,act,ev,eps,v0,N,s0) a theta kernel datum *)
(* and R a transversal of the unit ideles of k modulo norms; F stands for    *)
(* theta_level_lift (k,m) chi s mu d (act,ev) v0 R and ce for                *)
(* theta_central_character (k,m) chi eps; chi(Q) = chi(uniformizer_idele m   *)
(* Q) for a prime Q of m.                                                    *)
(*                                                                           *)
(* THETA_LEVEL_LIFT_REALIZATION                                              *)
(*     Let chi be not fixed by the conjugation (chi(s y) <> chi(y) for some  *)
(*     idele y of m), let (m0,d0,z,uu,gen,n) be a pins of production_pins k  *)
(*     (siegel_union k t c u d1 d2) with t a finite set of elements of GL2   *)
(*     of the adeles of k, 0 < c, 0 < d1, and let a, b be functions on the   *)
(*     primes of k with a P = chi(P1) + chi(P2), b P = chi(P1) chi(P2) at    *)
(*     the primes P outside s0 with two primes P1, P2 of m over P, and a P = *)
(*     0, b P = -chi(Q) at those with a prime Q of residue degree 2 over P.  *)
(*     Then (F,ce,s0) is a smooth cuspidal realization of to_raw_central k   *)
(*     (N,a,b) at the pins, F is continuous, bounded on every finite union   *)
(*     of right translates of a centre cut Siegel set, its Whittaker         *)
(*     integrands are integrable for n and its Whittaker coefficients over k *)
(*     are absolutely summable: the clauses of                               *)
(*     arith_bounded_genuine_cusp_realizable (FLT/cusprealization.ml)        *)
(*     for f = F, xi = ce, s = s0.                                           *)
(* DIHEDRAL_THETA_CUSP_REALIZABLE_OF_DATUM                                   *)
(*     The theta theorem DIHEDRAL_THETA_CUSP_REALIZABLE under the additional *)
(*     hypothesis that a theta kernel datum                                  *)
(*     for k, m, chi exists on some type X: if moreover one prime of k has   *)
(*     two primes P1, P2 of m over it with chi unramified at both and        *)
(*     chi(P1) <> chi(P2), then there are a nonzero ideal N, a finite set s  *)
(*     of primes of k and functions a, b with the values above at the primes *)
(*     outside s such that (N,a,b) is arith_bounded_genuine_cusp_realizable  *)
(*     at production_pins k (siegel_union k t c u d1 d2) for all finite t in *)
(*     GL2 of the adeles of k, 0 < c, 0 < d1.                                *)
(*                                                                           *)
(* Route. The nine clauses of smooth_cusp_realization_at and the four        *)
(* further ones are taken one by one from the theorems on the lift:          *)
(*   (1) F is not 0: THETA_LEVEL_LIFT_NONZERO (FLT/thetawhittaker.ml);       *)
(*   (2), (3) ce is multiplicative and has no zero on the ideles of k:       *)
(*       THRZ_CENTRAL_CHARACTER, from THRZ_SCALAR_CHARACTER (a function on   *)
(*       GL_n of a ring with a nonzero value that transforms under the       *)
(*       scalar matrices by xi: xi is a character of the units) applied to   *)
(*       THETA_LEVEL_LIFT_CENTRAL and THETA_LEVEL_LIFT_NONZERO; the direct   *)
(*       proof from the three factors of ce is                               *)
(*       THRZ_CENTRAL_CHARACTER_BASECHANGE, under the hypothesis that the    *)
(*       base change of adeles is a ring homomorphism (ADELE_BASECHANGE of   *)
(*       FLT/first_inequality.ml, outside the closure of this file);         *)
(*   (4) adelic_cusp_form: THRZ_ADELIC_CUSP_FORM, from                       *)
(*       THETA_LEVEL_LIFT_LEFT_INVARIANT, _CENTRAL (FLT/thetalift.ml),       *)
(*       _SQUARE_INTEGRABLE (thetasiegel.ml), _CONSTANT_TERM                 *)
(*       (thetawhittaker.ml);                                                *)
(*   (5) invariance under an open neighbourhood of 1 in the finite part:     *)
(*       THRZ_SMOOTH, the level group with OPEN_IN_ADELIC_LEVEL_ONE          *)
(*       (FLT/convlevelcore.ml) and THETA_LEVEL_LIFT_INVARIANT;              *)
(*   (6) invariance under the level group: THETA_LEVEL_LIFT_INVARIANT, the   *)
(*       finite part in the form of the pins being finite_adelic_gl_subgroup *)
(*       k (THRZ_FINITE_ADELIC_GL_SUBGROUP);                                 *)
(*   (7) s0 is finite: K9 of the datum (THRZ_DATUM_LEVEL);                   *)
(*   (8) the Hecke sums: THRZ_HECKE_SUM, from THETA_LEVEL_LIFT_HECKE_SPLIT   *)
(*       and _INERT (FLT/thetahecke.ml) by the splitting type of a           *)
(*       prime outside s0 (THRZ_SPLIT_OR_INERT: K13 and                      *)
(*       QUADRATIC_UNRAMIFIED_PRIME_SPLIT_OR_INERT);                         *)
(*   (9) the scalar det(hecke_generator k P): THRZ_HECKE_DET, from           *)
(*       THETA_LEVEL_LIFT_HECKE_DET_SPLIT and _DET_INERT (to_raw_central     *)
(*       divides b P by the norm of P);                                      *)
(*   continuity: THETA_LEVEL_LIFT_CONTINUOUS; bounds on Siegel unions:       *)
(*   THETA_LEVEL_LIFT_BOUNDED_SIEGEL (thetasiegel.ml); Whittaker integrands  *)
(*   and sums: THETA_LEVEL_LIFT_WHITTAKER_INTEGRABLE, _SUMMABLE              *)
(*   (thetawhittaker.ml).                                                    *)
(* For the theta theorem: s by NUMBER_FIELD_QUADRATIC_GALOIS                 *)
(* (FLT/quadideles.ml), mu                                                   *)
(* by EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD (FLT/idele_haarexist.ml),       *)
(* d by EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE (FLT/          *)
(* idelefundomain.ml), R by THETA_UNIT_TRANSVERSAL_EXISTS (thetalift.ml), a  *)
(* and b by THRZ_EIGENVALUES_EXIST, and chi is not fixed by the conjugation  *)
(* by THRZ_SPLIT_PRIME_NOT_FIXED: s maps P1 to P2 (NUMBER_FIELD_GALOIS_      *)
(* GROUP_TRANSITIVE, ANT/nf_decomposition.ml), the conjugate of the          *)
(* uniformizer idele of P1 is 1 outside P2 and has valuation 1 at P2         *)
(* (ADELE_GALOIS_COMPONENTS and FINITE_ADELE_VALUATION_GALOIS_TRANSPORT,     *)
(* FLT/adele_galois.ml), and chi takes the value chi(P2) at it, being        *)
(* unramified at P2 (HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE, FLT/        *)
(* heckechar.ml): THRZ_UNIFORMIZER_IDELE_CONJ.                               *)
(*                                                                           *)
(* The first section has the general lemmas (matrix groups, ideles, Hecke    *)
(* characters); they do not mention the theta notions. The proofs use the    *)
(* theorems of the files of the lift: FLT/quadideles.ml, thetalift.ml,       *)
(* thetahecke.ml, thetawhittaker.ml, thetasiegel.ml.                         *)
(*                                                                           *)
(* Loading: the five needs lines below in this order. The file sets its      *)
(* numeral priorities and restores the interface at its end; thrz_adele is   *)
(* a type abbreviation (the adeles of a field on the type A) for this file   *)
(* only.                                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 15 of the 16 theorems of this file are kept.  *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetahecke.ml comes     *)
(* first (it needs thetalift.ml first: 100/fourier.ml).                      *)
(* ------------------------------------------------------------------------- *)

let thetarealization_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetahecke.ml";;
type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/thetasiegel.ml";;
type_invention_error := false;;
needs "FLT/idele_haarexist.ml";;
type_invention_error := false;;
needs "FLT/convlevelcore.ml";;
type_invention_error := thetarealization_saved_tie;;

let thetarealization_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The type of an adele of a field on the type A (an abbreviation for this   *)
(* file only: it is removed at the end).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("thrz_adele",
 `:((A->complex)->complex)#((A->bool)->(num->A->bool)#(num->A->bool)->bool)`);;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The finite adelic subgroup of GL2 in the form of the pins (the matrices   *)
(* with infinite part 1). Same statement as LTST_FINITE_ADELIC_GL_SUBGROUP   *)
(* of FLT/ltstar.ml, which is outside the closure of this file.              *)
(* ------------------------------------------------------------------------- *)

let THRZ_FINITE_ADELIC_GL_SUBGROUP = prove
 (`!k:A ring.
        finite_adelic_gl_subgroup k =
        {g:thrz_adele^2^2 |
         g IN group_carrier(general_linear_group(adele_ring k)) /\
         ((lambda i j. FST(g$i$j)):((A->complex)->complex)^2^2) =
         ring_mat2 (ring_1(infinite_adele_ring k))
                   (ring_0(infinite_adele_ring k))
                   (ring_0(infinite_adele_ring k))
                   (ring_1(infinite_adele_ring k))}`,
  GEN_TAC THEN
  REWRITE_TAC[finite_adelic_gl_subgroup; EXTENSION; IN_ELIM_THM] THEN
  GEN_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; ring_mat2; DIMINDEX_2] THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c /\ d ==> e`;
              RIGHT_FORALL_IMP_THM] THEN
  REWRITE_TAC[FORALL_2; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A function on GL_n(r) with a nonzero value that transforms under the      *)
(* scalar matrices by xi: then xi is multiplicative and without zero on the  *)
(* units of r (the central character of a nonzero function is a character).  *)
(* ------------------------------------------------------------------------- *)

let THRZ_SCALAR_CHARACTER = prove
 (`!(r:B ring) (f:B^N^N->complex) xi.
        (?g. g IN group_carrier(general_linear_group r) /\
             ~(f g = Cx(&0))) /\
        (!z g. ring_unit r z /\ g IN group_carrier(general_linear_group r)
               ==> f(ring_matrix_mul r (ring_matrix_scalar r z) g) =
                   xi z * f g)
        ==> (!x y. ring_unit r x /\ ring_unit r y
                   ==> xi(ring_mul r x y) = xi x * xi y) /\
            (!x. ring_unit r x ==> ~(xi x = Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g0:B^N^N` STRIP_ASSUME_TAC) (LABEL_TAC "cen")) THEN
  SUBGOAL_THEN `ring_matrix r (g0:B^N^N)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g0:B^N^N) IN group_carrier(general_linear_group r)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ring_unit r x /\ ring_unit r y
          ==> (xi:B->complex)(ring_mul r x y) = xi x * xi y`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul r (ring_matrix_scalar r (y:B)) (g0:B^N^N) IN
      group_carrier(general_linear_group r)`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
      MATCH_MP_TAC GROUP_MUL THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
      ALL_TAC] THEN
    USE_THEN "cen" (MP_TAC o SPECL [`ring_mul r x y:B`; `g0:B^N^N`]) THEN
    USE_THEN "cen" (MP_TAC o SPECL
     [`x:B`; `ring_matrix_mul r (ring_matrix_scalar r (y:B)) (g0:B^N^N)`]) THEN
    REMOVE_THEN "cen" (MP_TAC o SPECL [`y:B`; `g0:B^N^N`]) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                 RING_UNIT_IN_CARRIER; RING_MATRIX_SCALAR_MUL] THEN
    UNDISCH_TAC `~((f:B^N^N->complex) g0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(xi:B->complex)(ring_1 r) = Cx(&1)` ASSUME_TAC THENL
   [REMOVE_THEN "cen" (MP_TAC o SPECL [`ring_1 r:B`; `g0:B^N^N`]) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID] THEN
    UNDISCH_TAC `~((f:B^N^N->complex) g0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REMOVE_THEN "mul" (MP_TAC o SPECL [`x:B`; `ring_inv r x:B`]) THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The uniformizer idele at a nonzero prime P is an idele with infinite part *)
(* 1 and valuation 1 at P, 0 at the other nonzero primes. Same statement as  *)
(* UNIFORMIZER_IDELE_VALUATION of FLT/idelespart3.ml (outside the            *)
(* closure of this file; the proof is that one).                             *)
(* ------------------------------------------------------------------------- *)

let THRZ_UNIFORMIZER_IDELE_VALUATION = prove
 (`!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P) /\
            FST(uniformizer_idele k P) = ring_1(infinite_adele_ring k) /\
            !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                ==> finite_adele_valuation (ring_of_integers k) Q
                      (SND(uniformizer_idele k P)) =
                    if Q = P then &1 else &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(P = {ring_0(ring_of_integers(k:A ring))})` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  REWRITE_TAC[uniformizer_idele] THEN
  SUBGOAL_THEN
   `?w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
          dedekind_valuation (ring_of_integers k,k) I P w = &1`
  MP_TAC THENL
   [SUBGOAL_THEN `ring_ideal (ring_of_integers k) (P:A->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
      DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(t = ring_0(ring_of_integers(k:A ring)))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((t:A) IN ideal_pow (ring_of_integers k) P 2)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `P:A->bool`; `t:A`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_OF_NUM_EQ] THEN
    MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
      REWRITE_TAC[ARITH_RULE `SUC 1 = 2`] THEN
      DISCH_THEN(MP_TAC o SPEC `t:A` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[IN_SING; SING_SUBSET]];
    DISCH_THEN(MP_TAC o SELECT_RULE)] THEN
  ABBREV_TAC
   `w = @w:A. w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
              dedekind_valuation (ring_of_integers k,k) I P w = &1` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `adele_map k (w:A)`; `{P:A->bool}`]
      UNIT_IDELE_SPLIT_AT_PLACES) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_UNIT_ADELE_MAP THEN
      ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[adele_map; IN_SING; SND] THEN
      MATCH_MP_TAC EQ_IMP THEN REPEAT AP_TERM_TAC THEN ABS_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[SND] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers k) P
          (finite_adele_map (ring_of_integers k,k) I (w:A))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
        ASM_SIMP_TAC[FINITE_ADELE_VALUATION_MAP]];
      TRANS_TAC EQ_TRANS
       `finite_adele_valuation (ring_of_integers k) Q
          (ring_1(finite_adele_ring(ring_of_integers(k:A ring))))` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
        REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[RING_OF_INTEGERS]) THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS];
        MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN
        ASM_REWRITE_TAC[RING_OF_INTEGERS]]]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of the uniformizer idele at P under an element f of a       *)
(* Galois group is 1 at infinity and outside f(P) and has valuation 1 at     *)
(* f(P): a character of the ideles that is unramified at f(P) takes the same *)
(* value at it as at the uniformizer idele of f(P).                          *)
(* ------------------------------------------------------------------------- *)

let THRZ_UNIFORMIZER_IDELE_CONJ = prove
 (`!(k:A ring) (l:B ring) (h:A->B) f chi P.
        number_field l /\ f IN group_carrier(galois_group (k,l) h) /\
        prime_ideal (ring_of_integers l) P /\ ~(P = {ring_0 l}) /\
        group_homomorphism (unit_group(adele_ring l),unit_group complex_ring)
                           chi /\
        hecke_unramified_at l chi (IMAGE f P)
        ==> chi(adele_transport (l,l) f (uniformizer_idele l P)) =
            chi(uniformizer_idele l (IMAGE f P))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = IMAGE (f:B->B) P` THEN
  SUBGOAL_THEN
   `ring_isomorphism(ring_of_integers l,ring_of_integers l) (f:B->B) /\
    ring_homomorphism(l,l) f /\
    dedekind_domain(ring_of_integers(l:B ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; GALOIS_GROUP_RING_HOMOMORPHISM;
                  GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM;
                  DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                 `f:B->B`] RING_ISOMORPHISM_NONZERO_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `P:B->bool`) (LABEL_TAC "onto"))
  THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `P:B->bool`]
    THRZ_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `P:B->bool`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `x = SND(uniformizer_idele (l:B ring) P)` THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers(l:B ring))) x`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN MATCH_MP_TAC ADELE_RING_UNIT_SND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P'. prime_ideal (ring_of_integers l) P' /\ ~(P' = {ring_0 l}) /\
         ~(P' = P)
         ==> (x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P' =
             ring_1(fraction_ring(adic_completion_ring
                                    (ring_of_integers l) P'))`
  (LABEL_TAC "one") THENL
   [EXPAND_TAC "x" THEN
    SIMP_TAC[uniformizer_idele; SND; RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `t = adic_completion_field_hom
          (ring_of_integers l,ring_of_integers l) (f:B->B) P Q
          ((x:(B->bool)->(num->B->bool)#(num->B->bool)->bool) P)` THEN
  SUBGOAL_THEN
   `adele_transport (l,l) (f:B->B) (uniformizer_idele l P) =
    (ring_1(infinite_adele_ring l),
     RESTRICTION {Q' | prime_ideal (ring_of_integers l) Q' /\
                       ~(Q' = {ring_0 l})}
       (\Q'. if Q' = Q then t
             else ring_1(fraction_ring(adic_completion_ring
                                        (ring_of_integers l) Q'))))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[adele_transport; PAIR_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_INFINITE_ADELE_TRANSPORT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_transport; RING_OF_INTEGERS;
                RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `Q':B->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "onto" (MP_TAC o SPEC `Q':B->bool`) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC
     `P' = {a | a IN ring_carrier(ring_of_integers l) /\ (f:B->B) a IN Q'}`
    THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `P':B->bool = P` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `~(P':B->bool = P)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      REMOVE_THEN "one" (MP_TAC o SPEC `P':B->bool`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
      MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`; `P':B->bool`; `Q':B->bool`]
        ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM hecke_local_character] THEN
  MATCH_MP_TAC HECKE_LOCAL_CHARACTER_EQ_UNIFORMIZER_IDELE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `fraction_ring(adic_completion_ring (ring_of_integers(l:B ring)) P)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `ring_of_integers l:B ring`;
                     `f:B->B`; `P:B->bool`; `Q:B->bool`]
        ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN SIMP_TAC[];
      UNDISCH_TAC
       `ring_unit (finite_adele_ring(ring_of_integers(l:B ring))) x` THEN
      REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool` o CONJUNCT2 o CONJUNCT1) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS]];
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`; `P:B->bool`;
      `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`]
     FINITE_ADELE_VALUATION_GALOIS_TRANSPORT) THEN
    ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
    REWRITE_TAC[finite_adele_valuation] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `f:B->B`;
      `x:(B->bool)->(num->B->bool)#(num->B->bool)->bool`;
      `P:B->bool`; `Q:B->bool`] FINITE_ADELE_GALOIS_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A prime of k with two primes P1, P2 of m over it, chi unramified at P2    *)
(* and chi(P1) <> chi(P2): chi is not fixed by the conjugation (the witness  *)
(* is the uniformizer idele of P1, whose conjugate sits at s(P1) = P2).      *)
(* ------------------------------------------------------------------------- *)

let THRZ_SPLIT_PRIME_NOT_FIXED = prove
 (`!(k:A ring) (m:A ring) chi s P P1 P2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers m) P1 /\ IMAGE I P SUBSET P1 /\
        prime_ideal (ring_of_integers m) P2 /\ IMAGE I P SUBSET P2 /\
        ~(P1 = P2) /\
        hecke_unramified_at m chi P2 /\
        ~(chi(uniformizer_idele m P1) = chi(uniformizer_idele m P2))
        ==> ?y. ring_unit (adele_ring m) y /\
                ~(chi(adele_transport (m,m) s y) = chi y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "dich" o CONJUNCT1 o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `m:A ring`; `P:A->bool`;
                 `P1:A->bool`; `P2:A->bool`]
    NUMBER_FIELD_GALOIS_GROUP_TRANSITIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(P1:A->bool) SUBSET ring_carrier m` ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS `ring_carrier(ring_of_integers(m:A ring))` THEN
    REWRITE_TAC[RING_OF_INTEGERS_SUBSET] THEN
    ASM_SMT_TAC[PRIME_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (s:A->A) P1 = P2` ASSUME_TAC THENL
   [REMOVE_THEN "dich" (MP_TAC o SPECL [`s:A->A`; `f:A->A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `IMAGE (f:A->A) P1 = P1` MP_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `!(f:A->A) t u.
            (!x. x IN u ==> f x = x) /\ t SUBSET u ==> IMAGE f t = t`) THEN
        EXISTS_TAC `ring_carrier(m:A ring)` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `IMAGE (s:A->A) P1 = IMAGE (f:A->A) P1` SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `!(f:A->A) g t u.
            (!x. x IN u ==> f x = g x) /\ t SUBSET u
            ==> IMAGE g t = IMAGE f t`) THEN
        EXISTS_TAC `ring_carrier(m:A ring)` THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `k:A ring`; `m:A ring`; `P:A->bool`; `P1:A->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  EXISTS_TAC `uniformizer_idele (m:A ring) P1` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[THRZ_UNIFORMIZER_IDELE_VALUATION]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `m:A ring`; `I:A->A`; `s:A->A`;
    `chi:thrz_adele->complex`; `P1:A->bool`] THRZ_UNIFORMIZER_IDELE_CONJ) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `hecke_character (m:A ring) chi` THEN
    SIMP_TAC[hecke_character];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The theta level lift as a realization.                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The standing variables of the statements, for ISPECL.                     *)
(* ------------------------------------------------------------------------- *)

let thrz_std =
 [`k:A ring`; `m:A ring`; `chi:thrz_adele->complex`; `s:A->A`;
  `mu:thrz_adele measure_space`; `d:thrz_adele->bool`; `S:X->bool`;
  `act:thrz_adele^2^2#thrz_adele->X->X`; `ev:X->thrz_adele->complex`;
  `eps:thrz_adele->complex`; `v0:X`; `N:A->bool`; `s0:(A->bool)->bool`;
  `R:thrz_adele->bool`];;

(* Those of the statements on the datum alone: k m chi S act ev eps v0 N s0. *)

let thrz_dat = map (fun i -> el i thrz_std) [0; 1; 2; 6; 7; 8; 9; 10; 11; 12];;

(* THRZ_USE_THEN rule th: th is an implication whose antecedent is among the *)
(* assumptions; the goal is rule applied to its conclusion.                  *)

let THRZ_USE_THEN rule th =
  MP_TAC th THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o rule)];;

let THRZ_USE_TAC = THRZ_USE_THEN I;;

(* ------------------------------------------------------------------------- *)
(* What the assembly takes from the datum: K9 (the level and the finite set  *)
(* of bad primes) and K13 (outside s0: chi unramified, m unramified over k). *)
(* ------------------------------------------------------------------------- *)

let THRZ_DATUM_LEVEL = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
        ==> ring_ideal (ring_of_integers k) N /\ ~(N = {ring_0 k}) /\
            FINITE s0 /\
            (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(P IN s0) /\
                   prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q
                   ==> hecke_unramified_at m chi Q /\
                       ramification_index
                        (ring_of_integers k,ring_of_integers m) I Q = 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[theta_kernel_datum] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The splitting type of a prime outside s0: two primes of residue degree 1  *)
(* or one prime of residue degree 2 over it.                                 *)
(* ------------------------------------------------------------------------- *)

let THRZ_SPLIT_OR_INERT = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0 P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0)
        ==> (?P1 P2. prime_ideal (ring_of_integers m) P1 /\
                     IMAGE I P SUBSET P1 /\
                     prime_ideal (ring_of_integers m) P2 /\
                     IMAGE I P SUBSET P2 /\
                     ~(P1 = P2) /\
                     (!Q. prime_ideal (ring_of_integers m) Q /\
                          IMAGE I P SUBSET Q
                          ==> Q = P1 \/ Q = P2) /\
                     (!Q. prime_ideal (ring_of_integers m) Q /\
                          IMAGE I P SUBSET Q
                          ==> residue_degree
                               (ring_of_integers k,ring_of_integers m) I Q =
                              1)) \/
            (?Q. prime_ideal (ring_of_integers m) Q /\ IMAGE I P SUBSET Q /\
                 residue_degree (ring_of_integers k,ring_of_integers m) I Q =
                 2 /\
                 (!Q'. prime_ideal (ring_of_integers m) Q' /\
                       IMAGE I P SUBSET Q'
                       ==> Q' = Q))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC QUADRATIC_UNRAMIFIED_PRIME_SPLIT_OR_INERT THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`P:A->bool`; `Q:A->bool`] o
    last o CONJUNCTS o MATCH_MP THRZ_DATUM_LEVEL) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Clauses (2), (3): the central character is multiplicative and without     *)
(* zero on all ideles of k.                                                  *)
(* ------------------------------------------------------------------------- *)

let THRZ_CENTRAL_CHARACTER = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R
        ==> (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                   ==> theta_central_character (k,m) chi eps
                         (ring_mul (adele_ring k) x y) =
                       theta_central_character (k,m) chi eps x *
                       theta_central_character (k,m) chi eps y) /\
            (!x. ring_unit (adele_ring k) x
                 ==> ~(theta_central_character (k,m) chi eps x = Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`;
    `theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X) R`;
    `theta_central_character (k:A ring,m:A ring) chi eps`]
   THRZ_SCALAR_CHARACTER) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN CONJ_TAC THENL
   [THRZ_USE_TAC(ISPECL thrz_std THETA_LEVEL_LIFT_NONZERO);
    MAP_EVERY X_GEN_TAC [`z:thrz_adele`; `g:thrz_adele^2^2`] THEN
    STRIP_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`z:thrz_adele`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_CENTRAL)]);;

(* ------------------------------------------------------------------------- *)
(* Clause (4): the lift is an adelic cusp form for every Haar measure of     *)
(* GL2 of the adeles, every Siegel union as domain, all ideles as the        *)
(* centre and every normalized box measure.                                  *)
(* ------------------------------------------------------------------------- *)

let THRZ_ADELIC_CUSP_FORM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R
    m0 hm wb n t c u d1 d2.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        theta_unit_transversal (k,m) s0 R /\
        haar_measure (general_linear_group(adele_ring k))
          (general_linear_topology (adele_ring k) (adele_topology k)) m0 /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k)
                     hm /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) wb /\
        n = measure_scale (inv(measure_value hm (adelic_box k wb)))
                          (restrict_measure hm (adelic_box k wb)) /\
        FINITE t /\
        t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
        &0 < c /\ &0 < d1
        ==> adelic_cusp_form k m0 (siegel_union k t c u d1 d2)
              {x | ring_unit (adele_ring k) x}
              (theta_central_character (k,m) chi eps) n
              (theta_level_lift (k,m) chi s mu d (act,ev) v0 R)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[adelic_cusp_form; automorphic_function; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c':A^2^2`; `g:thrz_adele^2^2`] THEN
    STRIP_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`c':A^2^2`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_LEFT_INVARIANT);
    MAP_EVERY X_GEN_TAC [`z:thrz_adele`; `g:thrz_adele^2^2`] THEN
    STRIP_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`z:thrz_adele`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_CENTRAL);
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`m0:(thrz_adele^2^2)measure_space`; `c:real`; `u:real`; `d1:real`;
      `d2:real`; `t:thrz_adele^2^2->bool`])
     THETA_LEVEL_LIFT_SQUARE_INTEGRABLE);
    X_GEN_TAC `g:thrz_adele^2^2` THEN
    DISCH_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`hm:thrz_adele measure_space`; `wb:num->A`;
      `n:thrz_adele measure_space`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_CONSTANT_TERM)]);;

(* ------------------------------------------------------------------------- *)
(* Clause (5): the lift is right invariant under an open neighbourhood of 1  *)
(* in the finite part of GL2 of the adeles (the level group).                *)
(* ------------------------------------------------------------------------- *)

let THRZ_SMOOTH = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R
        ==> ?v. open_in
                 (subtopology
                   (general_linear_topology (adele_ring k) (adele_topology k))
                   (finite_adelic_gl_subgroup k)) v /\
                group_id(general_linear_group(adele_ring k)) IN v /\
                !g x. g IN group_carrier(general_linear_group(adele_ring k)) /\
                      x IN v
                      ==> theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                            (ring_matrix_mul (adele_ring k) g x) =
                          theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THRZ_DATUM_LEVEL) THEN
  EXISTS_TAC
   `adelic_level_one (k:A ring) N INTER finite_adelic_gl_subgroup k` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC `adelic_level_one (k:A ring) N` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_ADELIC_LEVEL_ONE THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    MATCH_MP_TAC IN_SUBGROUP_ID THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN
    REWRITE_TAC[ADELIC_LEVEL_ONE_SUBGROUP; FINITE_ADELIC_GL_SUBGROUP];
    MAP_EVERY X_GEN_TAC [`g:thrz_adele^2^2`; `x:thrz_adele^2^2`] THEN
    STRIP_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`g:thrz_adele^2^2`; `x:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_INVARIANT)]);;

(* ------------------------------------------------------------------------- *)
(* Clause (8): the Hecke sums at the primes outside s0, with the eigenvalue  *)
(* a P of the theta theorem (the two splitting types by                      *)
(* THRZ_SPLIT_OR_INERT).                                                     *)
(* ------------------------------------------------------------------------- *)

let THRZ_HECKE_SUM = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R a b P.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s0)
             ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                          IMAGE I P SUBSET P1 /\
                          prime_ideal (ring_of_integers m) P2 /\
                          IMAGE I P SUBSET P2 /\
                          ~(P1 = P2)
                          ==> a P = chi(uniformizer_idele m P1) +
                                    chi(uniformizer_idele m P2) /\
                              b P = chi(uniformizer_idele m P1) *
                                    chi(uniformizer_idele m P2)) /\
                 (!Q. prime_ideal (ring_of_integers m) Q /\
                      IMAGE I P SUBSET Q /\
                      residue_degree
                       (ring_of_integers k,ring_of_integers m) I Q = 2
                      ==> a P = Cx(&0) /\
                          b P = --chi(uniformizer_idele m Q))) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0)
        ==> ?reps.
              (!i. i IN 0..ideal_norm (ring_of_integers k) P
                   ==> reps i IN
                       group_setmul (general_linear_group(adele_ring k))
                        (right_coset (general_linear_group(adele_ring k))
                           (adelic_level_one k N INTER
                            finite_adelic_gl_subgroup k)
                           (hecke_generator k P))
                        (adelic_level_one k N INTER
                         finite_adelic_gl_subgroup k)) /\
              (!x. x IN
                   group_setmul (general_linear_group(adele_ring k))
                    (right_coset (general_linear_group(adele_ring k))
                       (adelic_level_one k N INTER
                        finite_adelic_gl_subgroup k)
                       (hecke_generator k P))
                    (adelic_level_one k N INTER finite_adelic_gl_subgroup k)
                   ==> ?i. i IN 0..ideal_norm (ring_of_integers k) P /\
                           left_coset (general_linear_group(adele_ring k))
                             x (adelic_level_one k N INTER
                                finite_adelic_gl_subgroup k) =
                           left_coset (general_linear_group(adele_ring k))
                             (reps i)
                             (adelic_level_one k N INTER
                              finite_adelic_gl_subgroup k)) /\
              (!i j. i IN 0..ideal_norm (ring_of_integers k) P /\
                     j IN 0..ideal_norm (ring_of_integers k) P /\
                     left_coset (general_linear_group(adele_ring k))
                       (reps i)
                       (adelic_level_one k N INTER
                        finite_adelic_gl_subgroup k) =
                     left_coset (general_linear_group(adele_ring k))
                       (reps j)
                       (adelic_level_one k N INTER
                        finite_adelic_gl_subgroup k)
                     ==> i = j) /\
              !g. g IN group_carrier(general_linear_group(adele_ring k))
                  ==> vsum (0..ideal_norm (ring_of_integers k) P)
                        (\i. theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                               (ring_matrix_mul (adele_ring k) g (reps i))) =
                      a P *
                      theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL (thrz_dat @ [`P:A->bool`]) THRZ_SPLIT_OR_INERT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:A->bool` o check
   (vfree_in `a:(A->bool)->complex` o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun ab -> DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `Q1:A->bool` (X_CHOOSE_THEN `Q2:A->bool` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `Q0:A->bool` STRIP_ASSUME_TAC)) THENL
   [MP_TAC(SPECL [`Q1:A->bool`; `Q2:A->bool`] (CONJUNCT1 ab));
    MP_TAC(SPEC `Q0:A->bool` (CONJUNCT2 ab))]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THENL
   [THRZ_USE_TAC(ISPECL (thrz_std @ [`P:A->bool`; `Q1:A->bool`; `Q2:A->bool`])
     THETA_LEVEL_LIFT_HECKE_SPLIT);
    REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    THRZ_USE_TAC(ISPECL (thrz_std @ [`P:A->bool`; `Q0:A->bool`])
     THETA_LEVEL_LIFT_HECKE_INERT)]);;

(* ------------------------------------------------------------------------- *)
(* Clause (9): the scalar det(hecke_generator k P) acts by b P / N(P) at the *)
(* primes outside s0.                                                        *)
(* ------------------------------------------------------------------------- *)

let THRZ_HECKE_DET = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R a b
    P g.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        theta_unit_transversal (k,m) s0 R /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s0)
             ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                          IMAGE I P SUBSET P1 /\
                          prime_ideal (ring_of_integers m) P2 /\
                          IMAGE I P SUBSET P2 /\
                          ~(P1 = P2)
                          ==> a P = chi(uniformizer_idele m P1) +
                                    chi(uniformizer_idele m P2) /\
                              b P = chi(uniformizer_idele m P1) *
                                    chi(uniformizer_idele m P2)) /\
                 (!Q. prime_ideal (ring_of_integers m) Q /\
                      IMAGE I P SUBSET Q /\
                      residue_degree
                       (ring_of_integers k,ring_of_integers m) I Q = 2
                      ==> a P = Cx(&0) /\
                          b P = --chi(uniformizer_idele m Q))) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s0) /\
        g IN group_carrier(general_linear_group(adele_ring k))
        ==> theta_level_lift (k,m) chi s mu d (act,ev) v0 R
              (ring_matrix_mul (adele_ring k)
                (ring_matrix_scalar (adele_ring k)
                  (ring_matrix_det (adele_ring k) (hecke_generator k P))) g) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P *
            theta_level_lift (k,m) chi s mu d (act,ev) v0 R g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL (thrz_dat @ [`P:A->bool`]) THRZ_SPLIT_OR_INERT) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:A->bool` o check
   (vfree_in `a:(A->bool)->complex` o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun ab -> DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `Q1:A->bool` (X_CHOOSE_THEN `Q2:A->bool` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `Q0:A->bool` STRIP_ASSUME_TAC)) THENL
   [MP_TAC(SPECL [`Q1:A->bool`; `Q2:A->bool`] (CONJUNCT1 ab));
    MP_TAC(SPEC `Q0:A->bool` (CONJUNCT2 ab))]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THENL
   [THRZ_USE_TAC(ISPECL (thrz_std @
     [`P:A->bool`; `Q1:A->bool`; `Q2:A->bool`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_HECKE_DET_SPLIT);
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`P:A->bool`; `Q0:A->bool`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_HECKE_DET_INERT)]);;

(* ------------------------------------------------------------------------- *)
(* Theorem a: the realization at one pins.                                   *)
(* ------------------------------------------------------------------------- *)

let THETA_LEVEL_LIFT_REALIZATION = prove
 (`!(k:A ring) (m:A ring) chi s mu d (S:X->bool) act ev eps v0 N s0 R a b
    t c u d1 d2 m0 d0 z uu gen n.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        s IN group_carrier(galois_group (k,m) I) /\
        ~(!x. x IN ring_carrier m ==> s x = x) /\
        haar_measure (unit_group(adele_ring m)) (idele_topology m) mu /\
        fundamental_domain (principal_ideles m) (ring_mul (adele_ring m))
                           mu d /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0) /\
        (?y. ring_unit (adele_ring m) y /\
             ~(chi(adele_transport (m,m) s y) = chi y)) /\
        theta_unit_transversal (k,m) s0 R /\
        production_pins k (siegel_union k t c u d1 d2) (m0,d0,z,uu,gen,n) /\
        FINITE t /\
        t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
        &0 < c /\ &0 < d1 /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s0)
             ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                          IMAGE I P SUBSET P1 /\
                          prime_ideal (ring_of_integers m) P2 /\
                          IMAGE I P SUBSET P2 /\
                          ~(P1 = P2)
                          ==> a P = chi(uniformizer_idele m P1) +
                                    chi(uniformizer_idele m P2) /\
                              b P = chi(uniformizer_idele m P1) *
                                    chi(uniformizer_idele m P2)) /\
                 (!Q. prime_ideal (ring_of_integers m) Q /\
                      IMAGE I P SUBSET Q /\
                      residue_degree
                       (ring_of_integers k,ring_of_integers m) I Q = 2
                      ==> a P = Cx(&0) /\
                          b P = --chi(uniformizer_idele m Q)))
        ==> smooth_cusp_realization_at k (m0,d0,z,uu,gen,n)
              (to_raw_central k (N,a,b))
              (theta_level_lift (k,m) chi s mu d (act,ev) v0 R,
               theta_central_character (k,m) chi eps,s0) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean)
              (theta_level_lift (k,m) chi s mu d (act,ev) v0 R) /\
            (!c' u' d1' d2' t'.
               FINITE t' /\
               t' SUBSET group_carrier(general_linear_group(adele_ring k)) /\
               &0 < c' /\ &0 < d1'
               ==> ?C. !g. g IN
                           UNIONS
                            {IMAGE (\g. ring_matrix_mul (adele_ring k) g x)
                               (centre_cut_siegel_set k c' u' d1' d2') |
                             x IN t'}
                           ==> norm(theta_level_lift (k,m) chi s mu d
                                      (act,ev) v0 R g) <= C) /\
            (!alpha g.
               alpha IN ring_carrier k /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> measure_integrable n
                     (\x. theta_level_lift (k,m) chi s mu d (act,ev) v0 R
                            (ring_matrix_mul (adele_ring k)
                              (ring_mat2 (ring_1(adele_ring k)) x
                                 (ring_0(adele_ring k))
                                 (ring_1(adele_ring k))) g) *
                          standard_adelic_character k
                            (ring_neg (adele_ring k)
                              (ring_mul (adele_ring k)
                                 (adele_map k alpha) x)))) /\
            (!g. g IN group_carrier(general_linear_group(adele_ring k))
                 ==> ?B. !tk. FINITE tk /\ tk SUBSET ring_carrier k
                              ==> sum tk
                                    (\alpha.
                                       norm(whittaker_coefficient
                                             (adele_ring k) n
                                             (standard_adelic_character k)
                                             (theta_level_lift (k,m) chi s
                                                mu d (act,ev) v0 R)
                                             (adele_map k alpha) g))
                                  <= B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[production_pins] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
   `hm:thrz_adele measure_space`
   (X_CHOOSE_THEN `wb:num->A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      fst(dest_var(lhs(concl th))) = v)))
   ["d0"; "z"; "uu"; "gen"] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THRZ_DATUM_LEVEL) THEN
  REWRITE_TAC[smooth_cusp_realization_at; to_raw_central] THEN
  REWRITE_TAC[GSYM THRZ_FINITE_ADELIC_GL_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [THRZ_USE_TAC(ISPECL thrz_std THETA_LEVEL_LIFT_NONZERO);
    REWRITE_TAC[IN_ELIM_THM] THEN
    THRZ_USE_THEN CONJUNCT1 (ISPECL thrz_std THRZ_CENTRAL_CHARACTER);
    REWRITE_TAC[IN_ELIM_THM] THEN
    THRZ_USE_THEN CONJUNCT2 (ISPECL thrz_std THRZ_CENTRAL_CHARACTER);
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`m0:(thrz_adele^2^2)measure_space`; `hm:thrz_adele measure_space`;
      `wb:num->A`; `n:thrz_adele measure_space`; `t:thrz_adele^2^2->bool`;
      `c:real`; `u:real`; `d1:real`; `d2:real`])
     THRZ_ADELIC_CUSP_FORM);
    THRZ_USE_TAC(ISPECL thrz_std THRZ_SMOOTH);
    MAP_EVERY X_GEN_TAC [`g:thrz_adele^2^2`; `x:thrz_adele^2^2`] THEN
    STRIP_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`g:thrz_adele^2^2`; `x:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_INVARIANT);
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`a:(A->bool)->complex`; `b:(A->bool)->complex`; `P:A->bool`])
     THRZ_HECKE_SUM);
    MAP_EVERY X_GEN_TAC [`P:A->bool`; `g:thrz_adele^2^2`] THEN
    STRIP_TAC THEN
    THRZ_USE_THEN (REWRITE_RULE[COMPLEX_MUL_ASSOC]) (ISPECL (thrz_std @
     [`a:(A->bool)->complex`; `b:(A->bool)->complex`; `P:A->bool`;
      `g:thrz_adele^2^2`])
     THRZ_HECKE_DET);
    THRZ_USE_TAC(ISPECL thrz_std THETA_LEVEL_LIFT_CONTINUOUS);
    MAP_EVERY X_GEN_TAC
     [`c':real`; `u':real`; `d1':real`; `d2':real`;
      `t':thrz_adele^2^2->bool`] THEN
    STRIP_TAC THEN
    THRZ_USE_THEN (REWRITE_RULE[siegel_union]) (ISPECL (thrz_std @
     [`c':real`; `u':real`; `d1':real`; `d2':real`;
      `t':thrz_adele^2^2->bool`])
     THETA_LEVEL_LIFT_BOUNDED_SIEGEL);
    MAP_EVERY X_GEN_TAC [`alpha:A`; `g:thrz_adele^2^2`] THEN
    STRIP_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`hm:thrz_adele measure_space`; `wb:num->A`;
      `n:thrz_adele measure_space`; `alpha:A`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_WHITTAKER_INTEGRABLE);
    X_GEN_TAC `g:thrz_adele^2^2` THEN
    DISCH_TAC THEN
    THRZ_USE_TAC(ISPECL (thrz_std @
     [`hm:thrz_adele measure_space`; `wb:num->A`;
      `n:thrz_adele measure_space`; `g:thrz_adele^2^2`])
     THETA_LEVEL_LIFT_WHITTAKER_SUMMABLE)]);;

(* ========================================================================= *)
(* The theta theorem from a datum.                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The eigenvalues: functions a, b on the primes of k with the values of the *)
(* theta theorem at the primes outside s0 exist (at a split prime the sum    *)
(* and the product do not depend on the order of the two primes above it).   *)
(* ------------------------------------------------------------------------- *)

let THRZ_EIGENVALUES_EXIST = prove
 (`!(k:A ring) (m:A ring) chi (S:X->bool) act ev eps v0 N s0.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\
        theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0)
        ==> ?a b.
              !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                  ~(P IN s0)
                  ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                               IMAGE I P SUBSET P1 /\
                               prime_ideal (ring_of_integers m) P2 /\
                               IMAGE I P SUBSET P2 /\
                               ~(P1 = P2)
                               ==> a P = chi(uniformizer_idele m P1) +
                                         chi(uniformizer_idele m P2) /\
                                   b P = chi(uniformizer_idele m P1) *
                                         chi(uniformizer_idele m P2)) /\
                      (!Q. prime_ideal (ring_of_integers m) Q /\
                           IMAGE I P SUBSET Q /\
                           residue_degree
                            (ring_of_integers k,ring_of_integers m) I Q = 2
                           ==> a P = Cx(&0) /\
                               b P = --chi(uniformizer_idele m Q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  X_GEN_TAC `P:A->bool` THEN
  ASM_CASES_TAC
   `prime_ideal (ring_of_integers k) (P:A->bool) /\ ~(P = {ring_0 k}) /\
    ~(P IN s0)`
  THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)) THEN
  MP_TAC(ISPECL (thrz_dat @ [`P:A->bool`]) THRZ_SPLIT_OR_INERT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `Q1:A->bool` (X_CHOOSE_THEN `Q2:A->bool` STRIP_ASSUME_TAC))
   (X_CHOOSE_THEN `Q0:A->bool` STRIP_ASSUME_TAC))
  THENL
   [MAP_EVERY EXISTS_TAC
     [`(chi:thrz_adele->complex) (uniformizer_idele m Q1) +
       chi(uniformizer_idele m Q2)`;
      `(chi:thrz_adele->complex) (uniformizer_idele m Q1) *
       chi(uniformizer_idele m Q2)`] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P1:A->bool`; `P2:A->bool`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(P1:A->bool) = Q1 /\ (P2:A->bool) = Q2 \/ P1 = Q2 /\ P2 = Q1`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_ACCEPT_TAC COMPLEX_ADD_SYM;
          MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]];
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `residue_degree (ring_of_integers k,ring_of_integers m) I
                       (Q:A->bool) = 1`
      MP_TAC THENL
       [ASM_SMT_TAC[]; ASM_REWRITE_TAC[ARITH_EQ]]];
    MAP_EVERY EXISTS_TAC
     [`Cx(&0)`; `--((chi:thrz_adele->complex) (uniformizer_idele m Q0))`] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`P1:A->bool`; `P2:A->bool`] THEN STRIP_TAC THEN
      ASM_SMT_TAC[];
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(Q:A->bool) = Q0` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem b: the theta theorem from a theta kernel datum.                   *)
(* ------------------------------------------------------------------------- *)

let DIHEDRAL_THETA_CUSP_REALIZABLE_OF_DATUM = prove
 (`!(k:A ring) (m:A ring) chi.
        number_field k /\ number_field m /\ ring_homomorphism (k,m) I /\
        extension_degree (k,m) I = 2 /\ real_embeddings k = {} /\
        finite_order_hecke_character m chi /\
        (?P P1 P2. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\
                   prime_ideal (ring_of_integers m) P1 /\
                   IMAGE I P SUBSET P1 /\
                   prime_ideal (ring_of_integers m) P2 /\
                   IMAGE I P SUBSET P2 /\
                   ~(P1 = P2) /\
                   hecke_unramified_at m chi P1 /\
                   hecke_unramified_at m chi P2 /\
                   ~(chi(uniformizer_idele m P1) =
                     chi(uniformizer_idele m P2))) /\
        (?(S:X->bool) act ev eps v0 N s0.
             theta_kernel_datum (k,m) chi (S,act,ev,eps,v0,N,s0))
        ==> ?N a b s.
              hecke_eigensystem k complex_ring (N,a,b) /\ FINITE s /\
              (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                   ~(P IN s)
                   ==> (!P1 P2. prime_ideal (ring_of_integers m) P1 /\
                                IMAGE I P SUBSET P1 /\
                                prime_ideal (ring_of_integers m) P2 /\
                                IMAGE I P SUBSET P2 /\
                                ~(P1 = P2)
                                ==> a P = chi(uniformizer_idele m P1) +
                                          chi(uniformizer_idele m P2) /\
                                    b P = chi(uniformizer_idele m P1) *
                                          chi(uniformizer_idele m P2)) /\
                       (!Q. prime_ideal (ring_of_integers m) Q /\
                            IMAGE I P SUBSET Q /\
                            residue_degree
                             (ring_of_integers k,ring_of_integers m) I Q = 2
                            ==> a P = Cx(&0) /\
                                b P = --chi(uniformizer_idele m Q))) /\
              !t c u d1 d2.
                 FINITE t /\
                 t SUBSET group_carrier(general_linear_group(adele_ring k)) /\
                 &0 < c /\ &0 < d1
                 ==> arith_bounded_genuine_cusp_realizable k
                       (production_pins k (siegel_union k t c u d1 d2))
                       (N,a,b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `P:A->bool` (X_CHOOSE_THEN `P1:A->bool`
   (X_CHOOSE_THEN `P2:A->bool` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `S:X->bool` (X_CHOOSE_THEN (el 7 thrz_std)
   (X_CHOOSE_THEN (el 8 thrz_std) (X_CHOOSE_THEN (el 9 thrz_std)
   (X_CHOOSE_THEN `v0:X` (X_CHOOSE_THEN `N:A->bool`
   (X_CHOOSE_THEN `s0:(A->bool)->bool` ASSUME_TAC))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A ring`] NUMBER_FIELD_QUADRATIC_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC o
    CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPEC `m:A ring` EXISTS_HAAR_MEASURE_IDELE_NUMBER_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC (el 4 thrz_std)) THEN
  MP_TAC(ISPECL [`m:A ring`; el 4 thrz_std]
    EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN (el 5 thrz_std)
   (ASSUME_TAC o CONJUNCT1 o CONJUNCT2)) THEN
  MP_TAC(ISPECL thrz_dat THETA_UNIT_TRANSVERSAL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC (el 13 thrz_std)) THEN
  SUBGOAL_THEN
   `?y. ring_unit (adele_ring(m:A ring)) y /\
        ~((chi:thrz_adele->complex)(adele_transport (m,m) (s:A->A) y) =
          chi y)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `m:A ring`; el 2 thrz_std; `s:A->A`; `P:A->bool`;
      `P1:A->bool`; `P2:A->bool`] THRZ_SPLIT_PRIME_NOT_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `finite_order_hecke_character (m:A ring) chi` THEN
    SIMP_TAC[finite_order_hecke_character];
    ALL_TAC] THEN
  MP_TAC(ISPECL thrz_dat THRZ_EIGENVALUES_EXIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(A->bool)->complex`
   (X_CHOOSE_TAC `b:(A->bool)->complex`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP THRZ_DATUM_LEVEL) THEN
  MAP_EVERY EXISTS_TAC
   [`N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `s0:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[hecke_eigensystem; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC
   [`t:thrz_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`] THEN
  STRIP_TAC THEN REWRITE_TAC[arith_bounded_genuine_cusp_realizable] THEN
  MAP_EVERY X_GEN_TAC
   [`m0:(thrz_adele^2^2)measure_space`; `d0:thrz_adele^2^2->bool`;
    `z:thrz_adele->bool`; `uu:(A->bool)-> thrz_adele^2^2->bool`;
    `gen:(A->bool)-> thrz_adele^2^2`; `n:thrz_adele measure_space`] THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`theta_level_lift (k:A ring,m:A ring) chi s mu d (act,ev) (v0:X) R`;
    `theta_central_character (k:A ring,m:A ring) chi eps`;
    `s0:(A->bool)->bool`] THEN
  THRZ_USE_TAC(ISPECL (thrz_std @
   [`a:(A->bool)->complex`; `b:(A->bool)->complex`;
    `t:thrz_adele^2^2->bool`; `c:real`; `u:real`; `d1:real`; `d2:real`;
    `m0:(thrz_adele^2^2)measure_space`; `d0:thrz_adele^2^2->bool`;
    `z:thrz_adele->bool`; `uu:(A->bool)-> thrz_adele^2^2->bool`;
    `gen:(A->bool)-> thrz_adele^2^2`; `n:thrz_adele measure_space`])
   THETA_LEVEL_LIFT_REALIZATION));;

remove_type_abbrev "thrz_adele";;

the_interface := thetarealization_saved_interface;;
