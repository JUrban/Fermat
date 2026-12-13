(* ========================================================================= *)
(* Conjugates of modular functions and modular forms of level N under the    *)
(* automorphisms of the complex field.                                       *)
(*                                                                           *)
(* Let sg be an automorphism of the complex numbers and z = exp(2 pi i / N), *)
(* so that sg z = z^c with c prime to N. If G is a holomorphic function on   *)
(* the upper half plane, invariant under Gamma(N) and with poles of order at *)
(* most m at the cusps (G(B t) Delta(t)^m is bounded at infinity for every B *)
(* in SL2(Z)), there is a function G' of the same kind whose q-expansions    *)
(* are the conjugates of those of G: the coefficients at width N of          *)
(* G'(A' t) Delta(t)^m are sg of those of G(A t) Delta(t)^m whenever         *)
(* A' == diag(1,c)^-1 A diag(1,c) (mod N) (LEVEL_N_FUNCTION_CONJUGATE).      *)
(* The same holds for modular forms of even weight on Gamma(N)               *)
(* (MODULAR_FORM_CONJUGATE_EVEN), and every automorphism of the complex      *)
(* numbers conjugates the q-expansion at infinity of a modular form of any   *)
(* weight on Gamma_1(N) (MODULAR_FORM_GAMMA1_CONJUGATE), cusp forms to cusp  *)
(* forms. A finite dimensional space of functions with q-expansions that     *)
(* holds the conjugates of its elements has a basis with rational            *)
(* coefficients (FSPACE_RATIONAL_BASIS_OF_CONJUGATES); so the modular forms  *)
(* and the cusp forms of weight k on Gamma_1(N) have such bases              *)
(* (MF_GAMMA1_BASIS_QCOEFF_RATIONAL, GAMMA1_CUSP_BASIS_QCOEFF_RATIONAL_EVEN).*)
(* The conjugation is the action of the matrices diag(1,c) on the field of   *)
(* modular functions of level N in Shimura, Introduction to the Arithmetic   *)
(* Theory of Automorphic Functions, 6.2.                                     *)
(*                                                                           *)
(* How the proofs go. A Laurent series s represents a function f at width h  *)
(* (laurent_qsums h s f); a series without negative part makes f bounded at  *)
(* infinity and gives its q-coefficients (LAURENT_QSUMS_BOUNDED_AT_INFINITY, *)
(* LAURENT_QSUMS_QCOEFF_EQ). Functions represented by a series and by its    *)
(* image under the coefficient map of sg satisfy conjugate monic relations   *)
(* (LAURENT_QSUMS_COEFFMAP_MONIC_RELATION) and have conjugate quotients      *)
(* (LAURENT_QSUMS_QUOTIENT_COEFFMAP). The function G is a quotient a / b in  *)
(* the ring of level N and integral over C[j]; the conjugates a', b' of a, b *)
(* in the ring (LEVEL_N_CONJUGATE) satisfy the conjugate relation, so a' /   *)
(* b' is holomorphic (HOLOMORPHIC_DIV_OF_MONIC_REL_UHP) with poles of finite *)
(* order at the cusps (a root of a monic polynomial is bounded by the        *)
(* coefficients), and its series are the conjugates of those of G. A form f  *)
(* of even weight k is treated through the functions f E / Delta^k and       *)
(* f^12 / Delta^k, E of level one with integral coefficients and weight      *)
(* 11 k: the conjugate form f' is the quotient of the conjugate of the first *)
(* by E, holomorphic since its 12th power is the conjugate of the second.    *)
(* Odd weights on Gamma_1(N) reduce to even ones by a form of weight 3 with  *)
(* integral coefficients. The rational basis is the basis in echelon form    *)
(* with respect to the q-coefficients: each of its elements is its own       *)
(* conjugate, and a complex number fixed by all automorphisms is rational.   *)
(*                                                                           *)
(* The file has five sections: general lemmas on functions represented by    *)
(* Laurent series; modular functions of level N; modular forms of even       *)
(* weight on Gamma(N); modular forms on Gamma_1(N); bases with rational      *)
(* q-coefficients.                                                           *)
(* ========================================================================= *)

let level_n_conjugate_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/level_n_qfield.ml";;
type_invention_error := false;;
needs "FLT/mf_jintegral.ml";;
type_invention_error := false;;
needs "FLT/uhp_monicrel.ml";;
type_invention_error := false;;
needs "FLT/mf_levelfracstable.ml";;
type_invention_error := false;;
needs "FLT/mf_levelonesmall.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_tools.ml";;
type_invention_error := false;;
needs "FLT/mf_arith.ml";;
type_invention_error := false;;
needs "FLT/mf_qexp_small_lemmas.ml";;

let level_n_conjugate_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Section 1. Functions represented by Laurent series: general lemmas.       *)
(*                                                                           *)
(* The lemmas of this section speak of the representation of a function by   *)
(* a Laurent series in the nome (laurent_qsums) and of the coefficient map   *)
(* of a homomorphism; none of them involves the ring of level N (the last    *)
(* lemma of the section also uses the series of Delta from                   *)
(* FLT/level_n_qfield.ml).                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A Laurent series without negative part: the function it represents is the *)
(* sum of a power series in the nome, hence bounded at infinity, and its     *)
(* q-coefficients are the coefficients of the series.                        *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_SUMS = prove
 (`!h s (fn:complex->complex).
        laurent_qsums h s fn /\
        (!i. i < &0 ==> laurent_coeff complex_ring i s = Cx(&0))
        ==> !z. z IN upper_halfplane
                ==> ((\n. laurent_coeff complex_ring (&n) s *
                          nome h z pow n) sums fn z) (from 0)`,
  REWRITE_TAC[laurent_qsums] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`(:int)`; `IMAGE (\n. &n:int) (:num)`;
    `\m:int. laurent_coeff complex_ring m
               (s:((1->num)->complex)#((1->num)->complex)->bool) *
             nome h (Cx(real_of_int m) * z)`;
    `(fn:complex->complex) z`] FAMILY_SUMS_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET_UNIV; IN_UNIV; IN_IMAGE; NOT_EXISTS_THM;
                COMPLEX_VEC_0] THEN
    X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    ASM_CASES_TAC `x:int < &0` THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `num_of_int x`) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ARITH `~(x:int < &0) ==> &0 <= x`];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[FAMILY_SUMS_REINDEX; IN_UNIV; INT_OF_NUM_EQ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
  REWRITE_TAC[FROM_0] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `n:num` THEN
  AP_TERM_TAC THEN REWRITE_TAC[nome; GSYM CEXP_N; int_of_num_th] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD);;

let LAURENT_QSUMS_BOUNDED_AT_INFINITY = prove
 (`!h s (fn:complex->complex).
        &0 < h /\ laurent_qsums h s fn /\
        (!i. i < &0 ==> laurent_coeff complex_ring i s = Cx(&0))
        ==> bounded_at_infinity fn`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXPANSION_BOUNDED THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`;
    `\n. laurent_coeff complex_ring (&n)
           (s:((1->num)->complex)#((1->num)->complex)->bool)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_QSUMS_SUMS THEN
  ASM_REWRITE_TAC[]);;

let LAURENT_QSUMS_QCOEFF_EQ = prove
 (`!h s (fn:complex->complex).
        &0 < h /\ laurent_qsums h s fn /\
        (!i. i < &0 ==> laurent_coeff complex_ring i s = Cx(&0))
        ==> !n. qcoefficient h fn n = laurent_coeff complex_ring (&n) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`; `fn:complex->complex`;
    `\n. laurent_coeff complex_ring (&n)
           (s:((1->num)->complex)#((1->num)->complex)->bool)`]
   QCOEFF_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_SUMS THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* The series of a power series: laurent_embed of the coefficients.          *)

let LAURENT_COEFF_EMBED_COMPLEX = prove
 (`!(p:(1->num)->complex) i.
        laurent_coeff complex_ring i (laurent_embed complex_ring p) =
        if &0 <= i then p(\v:1. num_of_int i) else Cx(&0)`,
  SIMP_TAC[LAURENT_COEFF_EMBED; FIELD_COMPLEX_RING; LRW_POWSER1_CARRIER;
           COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  REWRITE_TAC[COEFF]);;

let LAURENT_QSUMS_EMBED = prove
 (`!h (a:num->complex) (fn:complex->complex).
        &0 < h /\
        laurent_qsums h (laurent_embed complex_ring (\m:1->num. a (m one))) fn
        ==> bounded_at_infinity fn /\ qcoefficient h fn = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < &0
        ==> laurent_coeff complex_ring i
              (laurent_embed complex_ring
                (\m:1->num. (a:num->complex) (m one))) = Cx(&0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LAURENT_COEFF_EMBED_COMPLEX] THEN GEN_TAC THEN
    SIMP_TAC[INT_ARITH `i:int < &0 ==> ~(&0 <= i)`];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_BOUNDED_AT_INFINITY THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`;
      `laurent_embed complex_ring (\m:1->num. (a:num->complex) (m one))`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`h:real`;
      `laurent_embed complex_ring (\m:1->num. (a:num->complex) (m one))`;
      `fn:complex->complex`] LAURENT_QSUMS_QCOEFF_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[LAURENT_COEFF_EMBED_COMPLEX; INT_POS; NUM_OF_INT_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* Existence of a series for a function with a pole of finite order at       *)
(* infinity; the zero series; finite sums of series.                         *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_POLE_EXISTS = prove
 (`!N m (f:complex->complex).
        ~(N = 0) /\ f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&N)) = f z) /\
        bounded_at_infinity (\z. f z * modular_discriminant z pow m)
        ==> ?s. laurent_qsums (&N) s f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`&N:real`; `\z. (f:complex->complex) z *
          modular_discriminant z pow m`]
    LAURENT_QSUMS_QCOEFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MF_DELTA_ADD_NUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`N:num`; `m:num`] LAURENT_QSUMS_INV_DELTA_POW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC
   `sd:((1->num)->complex)#((1->num)->complex)->bool`) THEN
  EXISTS_TAC
   `ring_mul (laurent_field complex_ring)
     (laurent_embed complex_ring
       (\i:1->num. qcoefficient (&N)
                    (\z. (f:complex->complex) z * modular_discriminant z pow m)
                        (i one)))
     sd` THEN
  MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
  EXISTS_TAC
   `\z. (\z. (f:complex->complex) z * modular_discriminant z pow m) z *
        (\z. inv(modular_discriminant z pow m)) z` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]; CONV_TAC
      COMPLEX_FIELD];
    MATCH_MP_TAC LAURENT_QSUMS_MUL THEN ASM_REWRITE_TAC[]]);;

let LAURENT_QSUMS_EQ_0 = prove
 (`!h s (fn:complex->complex).
        laurent_qsums h s fn
        ==> &0 < h /\ (!z. z IN upper_halfplane ==> fn z = Cx(&0))
            ==> s = ring_0(laurent_field complex_ring)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`; `fn:complex->complex`; `\z:complex. Cx(&0)`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM LAURENT_CONST_COMPLEX_0; LAURENT_QSUMS_CONST]);;

let LAURENT_QSUMS_VSUM_LT = prove
 (`!h n s (f:num->complex->complex).
        (!i. i < n ==> laurent_qsums h (s i) (f i))
        ==> laurent_qsums h
              (ring_sum (laurent_field complex_ring) {i | i < n} s)
              (\z. vsum {i | i < n} (\i. f i z))`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT; NUMSEG_CLAUSES_LT;
                CONJUNCT1 RING_SUM_CLAUSES; VSUM_CLAUSES; COMPLEX_VEC_0] THEN
    REWRITE_TAC[GSYM LAURENT_CONST_COMPLEX_0; LAURENT_QSUMS_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT] THEN
  SUBGOAL_THEN
   `(s:num->((1->num)->complex)#((1->num)->complex)->bool) n IN
    ring_carrier(laurent_field complex_ring)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[laurent_qsums; LT]; ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_QSUMS_EQ THEN
  EXISTS_TAC
   `\z. (\z. vsum {i | i < n} (\i. (f:num->complex->complex) i z)) z +
        f n z` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT] THEN
    SIMP_TAC[VSUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    MATCH_ACCEPT_TAC COMPLEX_ADD_SYM;
    MATCH_MP_TAC LAURENT_QSUMS_ADD THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT];
      REWRITE_TAC[ETA_AX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[LT]]]);;

(* ------------------------------------------------------------------------- *)
(* The left side of a monic relation x^d + sum (i < d) q_i y^(d - i) x^i:    *)
(* under a ring homomorphism, and as a series of functions.                  *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_MONIC_EXPRESSION = prove
 (`!(r:A ring) (r':B ring) (f:A->B) d x y (q:num->A).
        ring_homomorphism(r,r') f /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        (!i. i < d ==> q i IN ring_carrier r)
        ==> f(ring_add r (ring_pow r x d)
               (ring_sum r {i | i < d}
                 (\i. ring_mul r (q i)
                       (ring_mul r (ring_pow r y (d - i))
                                   (ring_pow r x i))))) =
            ring_add r' (ring_pow r' (f x) d)
              (ring_sum r' {i | i < d}
                (\i. ring_mul r' (f(q i))
                      (ring_mul r' (ring_pow r' (f y) (d - i))
                                   (ring_pow r' (f x) i))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_ADD; RING_POW; RING_SUM;
               RING_HOMOMORPHISM_POW] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `f:A->B`]
    (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i:num. ring_mul r ((q:num->A) i)
              (ring_mul r (ring_pow r y (d - i)) (ring_pow r (x:A) i))`;
    `{i:num | i < d}`]) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_MUL;
               RING_POW]);;

let LAURENT_QSUMS_MONIC_EXPRESSION = prove
 (`!h d x y q (u:complex->complex) (v:complex->complex)
    (r:num->complex->complex).
        &0 < h /\ laurent_qsums h x u /\ laurent_qsums h y v /\
        (!i. i < d ==> laurent_qsums h (q i) (r i))
        ==> laurent_qsums h
             (ring_add (laurent_field complex_ring)
               (ring_pow (laurent_field complex_ring) x d)
               (ring_sum (laurent_field complex_ring) {i | i < d}
                 (\i. ring_mul (laurent_field complex_ring) (q i)
                       (ring_mul (laurent_field complex_ring)
                         (ring_pow (laurent_field complex_ring) y (d - i))
                         (ring_pow (laurent_field complex_ring) x i)))))
             (\z. u z pow d +
                  vsum {i | i < d}
                       (\i. r i z * v z pow (d - i) * u z pow i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`;
    `ring_pow (laurent_field complex_ring)
       (x:((1->num)->complex)#((1->num)->complex)->bool) d`;
    `ring_sum (laurent_field complex_ring) {i | i < d}
      (\i. ring_mul (laurent_field complex_ring)
            ((q:num->((1->num)->complex)#((1->num)->complex)->bool) i)
            (ring_mul (laurent_field complex_ring)
              (ring_pow (laurent_field complex_ring) y (d - i))
              (ring_pow (laurent_field complex_ring) x i)))`;
    `\z. (u:complex->complex) z pow d`;
    `\z. vsum {i | i < d}
              (\i. (r:num->complex->complex) i z *
                   (v:complex->complex) z pow (d - i) *
                   (u:complex->complex) z pow i)`] LAURENT_QSUMS_ADD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LAURENT_QSUMS_POW] THEN
  MP_TAC(ISPECL
   [`h:real`; `d:num`;
    `\i. ring_mul (laurent_field complex_ring)
          ((q:num->((1->num)->complex)#((1->num)->complex)->bool) i)
          (ring_mul (laurent_field complex_ring)
            (ring_pow (laurent_field complex_ring) y (d - i))
            (ring_pow (laurent_field complex_ring) x i))`;
    `\i z. (r:num->complex->complex) i z *
           (v:complex->complex) z pow (d - i) *
           (u:complex->complex) z pow i`] LAURENT_QSUMS_VSUM_LT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`;
    `(q:num->((1->num)->complex)#((1->num)->complex)->bool) i`;
    `ring_mul (laurent_field complex_ring)
       (ring_pow (laurent_field complex_ring)
         (y:((1->num)->complex)#((1->num)->complex)->bool) (d - i))
       (ring_pow (laurent_field complex_ring)
         (x:((1->num)->complex)#((1->num)->complex)->bool) i)`;
    `(r:num->complex->complex) i`;
    `\z. (v:complex->complex) z pow (d - i) *
         (u:complex->complex) z pow i`] LAURENT_QSUMS_MUL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`h:real`;
    `ring_pow (laurent_field complex_ring)
       (y:((1->num)->complex)#((1->num)->complex)->bool) (d - i)`;
    `ring_pow (laurent_field complex_ring)
       (x:((1->num)->complex)#((1->num)->complex)->bool) i`;
    `\z. (v:complex->complex) z pow (d - i)`;
    `\z. (u:complex->complex) z pow i`] LAURENT_QSUMS_MUL) THEN
  ASM_SIMP_TAC[LAURENT_QSUMS_POW]);;

(* ------------------------------------------------------------------------- *)
(* Conjugate functions: f' is represented by the image of the series of f    *)
(* under the coefficient map of a field homomorphism sg. Such functions      *)
(* satisfy conjugate monic relations, and quotients of them are conjugate.   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_COEFFMAP_MONIC_RELATION = prove
 (`!h sg d (a:complex->complex) (a':complex->complex) sa
    (b:complex->complex) (b':complex->complex) sb
    (p:num->complex->complex) (p':num->complex->complex) sp.
        &0 < h /\ ring_homomorphism(complex_ring,complex_ring) sg /\
        laurent_qsums h sa a /\
        laurent_qsums h
          (laurent_coeffmap (complex_ring,complex_ring) sg sa) a' /\
        laurent_qsums h sb b /\
        laurent_qsums h
          (laurent_coeffmap (complex_ring,complex_ring) sg sb) b' /\
        (!i. i < d
             ==> laurent_qsums h (sp i) (p i) /\
                 laurent_qsums h
                   (laurent_coeffmap (complex_ring,complex_ring) sg (sp i))
                   (p' i)) /\
        (!z. z IN upper_halfplane
             ==> a z pow d +
                 vsum {i | i < d} (\i. p i z * b z pow (d - i) * a z pow i) =
                 Cx(&0))
        ==> !z. z IN upper_halfplane
                ==> a' z pow d +
                    vsum {i | i < d}
                         (\i. p' i z * b' z pow (d - i) * a' z pow i) =
                    Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  ABBREV_TAC `cm = laurent_coeffmap (complex_ring,complex_ring) sg` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `sa IN ring_carrier(laurent_field complex_ring) /\
    sb IN ring_carrier(laurent_field complex_ring) /\
    (!i. i < d
         ==> (sp:num->((1->num)->complex)#((1->num)->complex)->bool) i IN
             ring_carrier(laurent_field complex_ring))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[laurent_qsums]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:real`; `d:num`;
    `(cm:(((1->num)->complex)#((1->num)->complex)->bool)->
          ((1->num)->complex)#((1->num)->complex)->bool) sa`;
    `(cm:(((1->num)->complex)#((1->num)->complex)->bool)->
          ((1->num)->complex)#((1->num)->complex)->bool) sb`;
    `\i:num. (cm:(((1->num)->complex)#((1->num)->complex)->bool)->
              ((1->num)->complex)#((1->num)->complex)->bool) (sp i)`;
    `a':complex->complex`; `b':complex->complex`;
    `p':num->complex->complex`] LAURENT_QSUMS_MONIC_EXPRESSION) THEN
  MP_TAC(ISPECL
   [`h:real`; `d:num`;
    `sa:((1->num)->complex)#((1->num)->complex)->bool`;
    `sb:((1->num)->complex)#((1->num)->complex)->bool`;
    `sp:num->((1->num)->complex)#((1->num)->complex)->bool`;
    `a:complex->complex`; `b:complex->complex`;
    `p:num->complex->complex`] LAURENT_QSUMS_MONIC_EXPRESSION) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP LAURENT_QSUMS_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`laurent_field complex_ring`; `laurent_field complex_ring`;
    `cm:(((1->num)->complex)#((1->num)->complex)->bool)->
         ((1->num)->complex)#((1->num)->complex)->bool`;
    `d:num`;
    `sa:((1->num)->complex)#((1->num)->complex)->bool`;
    `sb:((1->num)->complex)#((1->num)->complex)->bool`;
    `sp:num->((1->num)->complex)#((1->num)->complex)->bool`]
   RING_HOMOMORPHISM_MONIC_EXPRESSION) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_TAC THEN
  MATCH_MP_TAC LAURENT_QSUMS_ZERO THEN EXISTS_TAC `h:real` THEN
  ASM_REWRITE_TAC[]);;

let LAURENT_QSUMS_QUOTIENT_COEFFMAP = prove
 (`!h sg (g:complex->complex) (g':complex->complex)
    (a:complex->complex) (a':complex->complex)
    (b:complex->complex) (b':complex->complex) w w' sa sb.
        &0 < h /\ ring_homomorphism(complex_ring,complex_ring) sg /\
        laurent_qsums h w g /\ laurent_qsums h w' g' /\
        laurent_qsums h sa a /\ laurent_qsums h sb b /\
        laurent_qsums h
          (laurent_coeffmap (complex_ring,complex_ring) sg sa) a' /\
        laurent_qsums h
          (laurent_coeffmap (complex_ring,complex_ring) sg sb) b' /\
        ~(sb = ring_0(laurent_field complex_ring)) /\
        (!z. z IN upper_halfplane ==> g z * b z = a z) /\
        (!z. z IN upper_halfplane ==> g' z * b' z = a' z)
        ==> w' = laurent_coeffmap (complex_ring,complex_ring) sg w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `w IN ring_carrier(laurent_field complex_ring) /\
    w' IN ring_carrier(laurent_field complex_ring) /\
    sa IN ring_carrier(laurent_field complex_ring) /\
    sb IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[laurent_qsums]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) w sb = sa /\
    ring_mul (laurent_field complex_ring) w'
      (laurent_coeffmap (complex_ring,complex_ring) sg sb) =
    laurent_coeffmap (complex_ring,complex_ring) sg sa`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_UNIQUE_EQ THENL
     [MAP_EVERY EXISTS_TAC
       [`h:real`; `\z. (g:complex->complex) z * b z`; `a:complex->complex`];
      MAP_EVERY EXISTS_TAC
       [`h:real`; `\z. (g':complex->complex) z * b' z`;
        `a':complex->complex`]] THEN
    ASM_SIMP_TAC[LAURENT_QSUMS_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`laurent_field complex_ring`;
    `laurent_coeffmap (complex_ring,complex_ring) sg sb`] THEN
  ASM_REWRITE_TAC[FIELD_LAURENT_COMPLEX] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (complex_ring,complex_ring) sg sb IN
    ring_carrier(laurent_field complex_ring) /\
    laurent_coeffmap (complex_ring,complex_ring) sg w IN
    ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`]
      LAURENT_COEFFMAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`sb:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_0(laurent_field complex_ring):
       ((1->num)->complex)#((1->num)->complex)->bool`]) THEN
    ASM_SIMP_TAC[RING_0; RING_HOMOMORPHISM_0];
    FIRST_ASSUM(MP_TAC o SPECL
     [`w:((1->num)->complex)#((1->num)->complex)->bool`;
      `sb:((1->num)->complex)#((1->num)->complex)->bool`] o
     MATCH_MP RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[]]);;

(* The same for the q-coefficients of g Delta^m: if g has a pole of order at *)
(* most m at infinity, so has g', with the conjugate coefficients.           *)

let LAURENT_QSUMS_COEFFMAP_QCOEFF = prove
 (`!N m sg (g:complex->complex) (g':complex->complex) w.
        ~(N = 0) /\ ring_automorphism complex_ring sg /\
        g holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> g(z + Cx(&N)) = g z) /\
        bounded_at_infinity (\z. g z * modular_discriminant z pow m) /\
        laurent_qsums (&N) w g /\
        laurent_qsums (&N)
          (laurent_coeffmap (complex_ring,complex_ring) sg w) g'
        ==> bounded_at_infinity (\z. g' z * modular_discriminant z pow m) /\
            !n. qcoefficient (&N) (\z. g' z * modular_discriminant z pow m) n =
                sg(qcoefficient (&N) (\z. g z * modular_discriminant z pow m)
                   n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(SPEC `N:num` MF_DELTA_QSERIES) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sd = laurent_embed complex_ring
          (\i:1->num. qcoefficient (&N) modular_discriminant (i one))` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o SPEC `sg:complex->complex`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `laurent_qsums (&N)
      (laurent_embed complex_ring
        (\i:1->num. qcoefficient (&N)
                     (\z. (g:complex->complex) z *
                      modular_discriminant z pow m) (i one)))
      (\z. g z * modular_discriminant z pow m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
    ASM_SIMP_TAC[MF_DELTA_ADD_NUM] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(u:complex->complex) su.
        laurent_qsums (&N) su u
        ==> laurent_qsums (&N)
              (ring_mul (laurent_field complex_ring) su
                (ring_pow (laurent_field complex_ring) sd m))
              (\z. u z * modular_discriminant z pow m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`&N:real`; `su:((1->num)->complex)#((1->num)->complex)->bool`;
      `ring_pow (laurent_field complex_ring) sd m`;
      `u:complex->complex`; `\z. modular_discriminant z pow m`]
     LAURENT_QSUMS_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`&N:real`; `sd:((1->num)->complex)#((1->num)->complex)->bool`;
      `modular_discriminant`; `m:num`] LAURENT_QSUMS_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (laurent_field complex_ring) w
      (ring_pow (laurent_field complex_ring) sd m) =
    laurent_embed complex_ring
      (\i:1->num. qcoefficient (&N)
                   (\z. (g:complex->complex) z * modular_discriminant z pow m)
                       (i one))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`&N:real`; `\z. (g:complex->complex) z * modular_discriminant z pow m`]
     THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `w IN ring_carrier(laurent_field complex_ring) /\
    sd IN ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[laurent_qsums]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&N:real`;
    `\n:num. (sg:complex->complex)
              (qcoefficient (&N)
               (\z. (g:complex->complex) z * modular_discriminant z pow m)
                      n)`;
    `\z. (g':complex->complex) z * modular_discriminant z pow m`]
   LAURENT_QSUMS_EMBED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`g':complex->complex`;
    `laurent_coeffmap (complex_ring,complex_ring) sg w`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `laurent_coeffmap (complex_ring,complex_ring) sg
      (ring_mul (laurent_field complex_ring) w
        (ring_pow (laurent_field complex_ring) sd m))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_POW];
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP LAURENT_COEFFMAP_EMBED_COMPLEX th])]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. Modular functions of level N and their conjugates.             *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A root of a monic polynomial whose coefficients have poles of order at    *)
(* most M at infinity has such a pole; cancellation of a holomorphic factor  *)
(* on the upper half plane.                                                  *)
(* ------------------------------------------------------------------------- *)

let BOUNDED_AT_INFINITY_FAMILY = prove
 (`!d (f:num->complex->complex).
        (!i. i < d ==> bounded_at_infinity (f i))
        ==> ?B c. !z i. c <= Im z /\ i < d ==> norm(f i z) <= B`,
  INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[LT] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:num->complex->complex`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `c1:real`
    ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:num`) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `c2:real`
    ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`max B1 B2:real`; `max c1 c2:real`] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `i:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= b2 ==> x <= max b1 b2`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= b1 ==> x <= max b1 b2`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

let MONIC_ROOT_BOUNDED_AT_INFINITY = prove
 (`!d (p:num->complex->complex) (g:complex->complex) M.
        (!i. i < d
         ==> bounded_at_infinity (\z. p i z * modular_discriminant z pow M)) /\
        (!z. z IN upper_halfplane
             ==> g z pow d + vsum {i | i < d} (\i. p i z * g z pow i) =
                 Cx(&0))
        ==> bounded_at_infinity (\z. g z * modular_discriminant z pow M)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pb") (LABEL_TAC "rel")) THEN
  MP_TAC(ISPECL
   [`SUC d`;
    `\i z. if i <
        d then (p:num->complex->complex) i z * modular_discriminant z pow M
           else modular_discriminant z pow M`] BOUNDED_AT_INFINITY_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i:num < d` THEN
    ASM_SIMP_TAC[BOUNDED_AT_INFINITY_DELTA_POW];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_THEN `c:real`
    (LABEL_TAC "bd"))) THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT] THEN
  MAP_EVERY EXISTS_TAC [`B + &d * B`; `max c (&1)`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane /\ c <= Im z` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(modular_discriminant z pow M) <= B /\
    !i. i < d
        ==> norm((p:num->complex->complex) i z * modular_discriminant z pow M)
            <= B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REMOVE_THEN "bd" (MP_TAC o SPECL [`z:complex`; `d:num`]) THEN
      ASM_REWRITE_TAC[LT_REFL; LT];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REMOVE_THEN "bd" (MP_TAC o SPECL [`z:complex`; `i:num`]) THEN
      ASM_REWRITE_TAC[LT]];
    ALL_TAC] THEN
  REMOVE_THEN "rel" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_MONIC_ROOT_BOUND) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `(&1 + sum {k | k < d} (\k. norm((p:num->complex->complex) k z))) *
    norm(modular_discriminant z pow M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
     `x <= max (&1) s ==> &0 <= s ==> x <= &1 + s`)) THEN
    MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; GSYM SUM_RMUL;
              GSYM COMPLEX_NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`{k:num | k < d}`;
    `\k. norm((p:num->complex->complex) k z * modular_discriminant z pow M)`;
    `B:real`] SUM_BOUND) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM]);;

let HOLOMORPHIC_UHP_CANCEL = prove
 (`!(f:complex->complex) (g:complex->complex) (h:complex->complex).
        f holomorphic_on upper_halfplane /\ g holomorphic_on upper_halfplane /\
        h holomorphic_on upper_halfplane /\
        (?a. a IN upper_halfplane /\ ~(h a = Cx(&0))) /\
        (!z. z IN upper_halfplane ==> f z * h z = g z * h z)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z -
    g z`; `h:complex->complex`; `upper_halfplane`]
   HOLOMORPHIC_MUL_EQ_0) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
               HOLOMORPHIC_ON_SUB;
               COMPLEX_SUB_RDISTRIB; COMPLEX_SUB_REFL] THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A monic relation for a quotient; poles of a finite family; translates of  *)
(* a function that is invariant under Gamma(N).                              *)
(* ------------------------------------------------------------------------- *)

let MONIC_RELATION_FRACTION = prove
 (`!d (p:num->complex) g a b.
        a = g * b
        ==> a pow d + vsum {i | i < d} (\i. p i * b pow (d - i) * a pow i) =
            b pow d * (g pow d + vsum {i | i < d} (\i. p i * g pow i))`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_LDISTRIB; COMPLEX_POW_MUL] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  BINOP_TAC THENL [REWRITE_TAC[COMPLEX_MUL_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b:complex) pow d = b pow (d - i) * b pow i` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

let BOUNDED_AT_INFINITY_DELTA_POW_FAMILY = prove
 (`!d (f:num->complex->complex).
        (!i. i < d
             ==> ?m. bounded_at_infinity
                 (\z. f i z * modular_discriminant z pow m))
        ==> ?M. !i. i < d
                    ==> bounded_at_infinity
                        (\z. f i z * modular_discriminant z pow M)`,
  INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[LT]; ALL_TAC] THEN
  REWRITE_TAC[LT] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:num`) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m2:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:num->complex->complex`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `M1:num`) THEN
  EXISTS_TAC `M1 + m2:num` THEN X_GEN_TAC `i:num` THEN
  DISCH_THEN DISJ_CASES_TAC THEN
  MATCH_MP_TAC BOUNDED_AT_INFINITY_DELTA_POW_MONO THENL
   [EXISTS_TAC `m2:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    EXISTS_TAC `M1:num` THEN ASM_SIMP_TAC[] THEN ARITH_TAC]);;

let GAMMAN_INVARIANT_COMPOSE_MOEBIUS = prove
 (`!N (G:complex->complex) A.
        (!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
         ==> G(fractional_linear C z) = G z) /\
        A IN group_carrier modular_group
        ==>
        (!z. z IN upper_halfplane
         ==> G(fractional_linear A (z + Cx(&N))) = G(fractional_linear A z)) /\
            (G holomorphic_on upper_halfplane
             ==> (\z. G(fractional_linear A z)) holomorphic_on
                 upper_halfplane)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`0`; `N:num`; `G:complex->complex`; `A:mat2`; `z:complex`]
      SLASH_PERIODIC_GAMMAN) THEN
    ASM_REWRITE_TAC[MODULAR_SLASH_NUM; complex_pow; COMPLEX_INV_1;
                    COMPLEX_MUL_LID];
    MATCH_MP_TAC HOLOMORPHIC_ON_MOEBIUS_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `A IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01]]);;

(* The inverse of a number prime to N modulo N, as an integer.               *)

let INT_CONG_INVERSE_COPRIME = prove
 (`!c N. coprime(c,N) ==> ?e:int. (&c * e == &1) (mod &N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `1`; `N:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `x:num`) THEN
  EXISTS_TAC `&x:int` THEN
  ASM_REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_congruent]);;

(* The matrix that corresponds to a given one under the conjugation by       *)
(* diag(1,c) modulo N.                                                       *)

let SL2Z_DIAG_CONJUGATE_EXISTS = prove
 (`!N c B. coprime(c,N) /\ B IN group_carrier modular_group
           ==> ?A. A IN group_carrier modular_group /\
                   (&N:int) divides (B$1$1 - A$1$1) /\
                   (&N:int) divides (B$1$2 - &c * A$1$2) /\
                   (&N:int) divides (&c * B$2$1 - A$2$1) /\
                   (&N:int) divides (B$2$2 - A$2$2)`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`ma:int`; `mb:int`; `mc:int`; `md:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `N:num`] INT_CONG_INVERSE_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
  MP_TAC(SPECL [`N:num`; `ma:int`; `e * mb:int`; `&c * mc:int`; `md:int`]
    SL2Z_MOD_SURJECTIVE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(&c * e:int == &1) (mod &N)` THEN
    UNDISCH_TAC `ma * md - mb * mc:int = &1` THEN
    SPEC_TAC(`&c:int`,`ce:int`) THEN SPEC_TAC(`&N:int`,`nn:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:mat2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(&c * e:int == &1) (mod &N)` THEN
  MAP_EVERY (fun (t,v) -> SPEC_TAC(t,v))
   [`(A:mat2)$1$1`,`xa:int`; `(A:mat2)$1$2`,`xb:int`; `(A:mat2)$2$1`,`xc:int`;
    `(A:mat2)$2$2`,`xd:int`; `&c:int`,`ce:int`; `&N:int`,`nn:int`] THEN
  CONV_TAC INTEGER_RULE);;

let MAT2_ID_DIAG_CONG = prove
 (`!N c. (&N:int) divides
  (((ring_matrix_1 integer_ring:mat2):mat2)$1$1 -
   ((ring_matrix_1 integer_ring:int^2^2):int^2^2)$1$1) /\
         (&N:int) divides
             (((ring_matrix_1 integer_ring:mat2):mat2)$1$2 -
              &c * ((ring_matrix_1 integer_ring:mat2):mat2)$1$2) /\
         (&N:int) divides
             (&c * ((ring_matrix_1 integer_ring:mat2):mat2)$2$1 -
              ((ring_matrix_1 integer_ring:mat2):mat2)$2$1) /\
         (&N:int) divides
             (((ring_matrix_1 integer_ring:mat2):mat2)$2$2 -
              ((ring_matrix_1 integer_ring:mat2):mat2)$2$2)`,
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT] THEN
  REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The ring of level N: a function of level N is a quotient of two of its    *)
(* elements; polynomials in j; conjugates of the elements and their series.  *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_FUNCTION_FRACTION = prove
 (`!N m (G:complex->complex).
        ~(N = 0) /\ G holomorphic_on upper_halfplane /\
        (!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
         ==> G(fractional_linear C z) = G z) /\
        (!B. B IN group_carrier modular_group
             ==> bounded_at_infinity
                 (\z. G(fractional_linear B z) * modular_discriminant z pow m))
        ==> ?a b. a IN ring_carrier(level_n_ring N) /\
                  b IN ring_carrier(level_n_ring N) /\
                  ~(b = ring_0(level_n_ring N)) /\
                  !z. z IN upper_halfplane ==> G z * b z = a z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `G:complex->complex`]
    LEVEL_FRACTION_OF_STABLE_FAMILY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC `m:num` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex->complex`
   (X_CHOOSE_THEN `b:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`RESTRICTION upper_halfplane (a:complex->complex)`;
    `RESTRICTION upper_halfplane (b:complex->complex)`] THEN
  SUBGOAL_THEN
   `RESTRICTION upper_halfplane (a:complex->complex) IN
       ring_carrier(level_n_ring N) /\
    RESTRICTION upper_halfplane (b:complex->complex) IN
        ring_carrier(level_n_ring N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LEVEL_N_RING_OF_CLASS THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LEVEL_N_RING_EQ_0; RESTRICTION] THEN
  DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[]);;

let LEVEL_N_RING_POLY_JINV = prove
 (`!N n (c:num->complex).
        ~(N = 0)
        ==> RESTRICTION upper_halfplane
            (\z. vsum (0..n) (\k. c k * klein_j z pow k)) IN
            ring_carrier(level_n_ring N)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEVEL_N_RING_OF_CLASS THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `cl:(complex->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "c") (CONJUNCTS_THEN2
   (LABEL_TAC "j") (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
     (LABEL_TAC "add") (LABEL_TAC "mul"))))) THEN
  SUBGOAL_THEN `!k. (\z. klein_j z pow k) IN (cl:(complex->complex)->bool)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[complex_pow] THEN
    USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0] THEN
  USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LEVEL_N_CONJUGATE_COMPLEX = prove
 (`!N sg c x.
        ~(N = 0) /\ ring_automorphism complex_ring sg /\ coprime(c,N) /\
        sg(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
        cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow c /\
        x IN ring_carrier(level_n_ring N)
        ==> ?y. y IN ring_carrier(level_n_ring N) /\
                !A A'. A IN group_carrier modular_group /\
                    A' IN group_carrier modular_group /\
                       (&N:int) divides (A'$1$1 - A$1$1) /\
                       (&N:int) divides (A'$1$2 - &c * A$1$2) /\
                       (&N:int) divides (&c * A'$2$1 - A$2$1) /\
                       (&N:int) divides (A'$2$2 - A$2$2)
                       ==> level_n_conjugates N sg (level_n_translate A x)
                                                   (level_n_translate A' y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  MP_TAC(ISPECL [`N:num`; `(:complex)`; `sg:complex->complex`; `c:num`;
                 `x:complex->complex`] LEVEL_N_CONJUGATE) THEN
  ASM_REWRITE_TAC[LEVEL_N_RING_OVER_UNIV; IN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(:complex) = ring_carrier complex_ring` SUBST1_TAC THENL
       [REWRITE_TAC[COMPLEX_RING_CLAUSES];
        REWRITE_TAC[CARRIER_SUBFIELD_OF; FIELD_COMPLEX_RING]];
      MATCH_MP_TAC RING_HOMOMORPHISM_FROM_SUBRING_GENERATED THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:complex->complex` THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[level_n_ring_over; RING_CARRIER_SUBRING_GENERATED_SUBSET;
                  SUBSET];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`A:mat2`; `A':mat2`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let LEVEL_N_CONJUGATES_QSUMS = prove
 (`!N sg x y.
        ~(N = 0) /\ ring_homomorphism(complex_ring,complex_ring) sg /\
        level_n_conjugates N sg x y
        ==> laurent_qsums (&N) (level_n_qexp N x) x /\
            laurent_qsums (&N)
              (laurent_coeffmap (complex_ring,complex_ring) sg
                (level_n_qexp N x)) y`,
  REWRITE_TAC[level_n_conjugates] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LEVEL_N_QEXP] THEN
  SUBGOAL_THEN
   `laurent_coeffmap (complex_ring,complex_ring) sg (level_n_qexp N x) =
    level_n_qexp N y`
   (fun th -> ASM_SIMP_TAC[th; LEVEL_N_QEXP]) THEN
  MATCH_MP_TAC LAURENT_COEFF_EQ THEN EXISTS_TAC `complex_ring` THEN
  MP_TAC(SPECL [`N:num`; `x:complex->complex`] LEVEL_N_QEXP) THEN
  MP_TAC(SPECL [`N:num`; `y:complex->complex`] LEVEL_N_QEXP) THEN
  ASM_REWRITE_TAC[laurent_qsums] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`;
                 `level_n_qexp N x`] LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING]);;

(* A nonzero element has a nonzero series and nonzero conjugates and         *)
(* translates.                                                               *)

let LEVEL_N_CONJUGATES_NONZERO = prove
 (`!N sg x y.
        ~(N = 0) /\ ring_homomorphism(complex_ring,complex_ring) sg /\
        level_n_conjugates N sg x y /\ ~(x = ring_0(level_n_ring N))
        ==> ~(level_n_qexp N x = ring_0(laurent_field complex_ring)) /\
            ?z. z IN upper_halfplane /\ ~(y z = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `sg:complex->complex`; `x:complex->complex`;
                `y:complex->complex`] LEVEL_N_CONJUGATES_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN ring_carrier(level_n_ring N)` ASSUME_TAC THENL
   [ASM_MESON_TAC[level_n_conjugates]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`level_n_ring N`; `laurent_field complex_ring`;
                   `level_n_qexp N`; `x:complex->complex`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_SIMP_TAC[LEVEL_N_QEXP_MONOMORPHISM];
    DISCH_TAC] THEN
  REWRITE_TAC[MESON[] `(?z. z IN upper_halfplane /\ ~(y z = Cx(&0))) <=>
                       ~(!z. z IN upper_halfplane ==> y z = Cx(&0))`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  UNDISCH_TAC
   `laurent_qsums (&N)
      (laurent_coeffmap (complex_ring,complex_ring) sg (level_n_qexp N x))
      y` THEN
  DISCH_THEN(MP_TAC o MATCH_MP LAURENT_QSUMS_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`]
    LAURENT_COEFFMAP_INJECTIVE) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`level_n_qexp N x`;
    `ring_0(laurent_field complex_ring):
     ((1->num)->complex)#((1->num)->complex)->bool`]) THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[laurent_qsums]) THEN ASM_REWRITE_TAC[]);;

let LEVEL_N_TRANSLATE_NOT_ZERO = prove
 (`!N A x. A IN group_carrier modular_group /\
  x IN ring_carrier(level_n_ring N) /\
           ~(x = ring_0(level_n_ring N))
           ==> ~(level_n_translate A x = ring_0(level_n_ring N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`mat2_adj A`; `A:mat2`; `x:complex->complex`]
    LEVEL_N_TRANSLATE_COMPOSE) THEN
  MP_TAC(SPECL [`N:num`; `mat2_adj A`] LEVEL_N_TRANSLATE_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`N:num`; `x:complex->complex`] LEVEL_N_TRANSLATE_ID) THEN
  ASM_REWRITE_TAC[MAT2_ADJ_IN_SL2Z] THEN
  SUBGOAL_THEN `ring_matrix_mul integer_ring A (mat2_adj A) =
      ring_matrix_1 integer_ring` SUBST1_TAC THENL
   [MATCH_MP_TAC MAT2_MUL_ADJ_RIGHT THEN
    UNDISCH_TAC `A IN group_carrier modular_group` THEN
    SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of a modular function of level N.                           *)
(* ------------------------------------------------------------------------- *)

let LEVEL_N_FUNCTION_CONJUGATE = prove
 (`!N m (G:complex->complex) sg c.
     ~(N = 0) /\ G holomorphic_on upper_halfplane /\
     (!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
      ==> G(fractional_linear C z) = G z) /\
     (!B. B IN group_carrier modular_group
          ==> bounded_at_infinity
              (\z. G(fractional_linear B z) * modular_discriminant z pow m)) /\
     ring_automorphism complex_ring sg /\ coprime(c,N) /\
     sg(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
     cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow c
     ==> ?G'. G' holomorphic_on upper_halfplane /\
              (!C z. C IN principal_congruence_subgroup N /\
               z IN upper_halfplane
                     ==> G'(fractional_linear C z) = G' z) /\
              (!B. B IN group_carrier modular_group
                   ==> bounded_at_infinity
                         (\z. G'(fractional_linear B z) *
                          modular_discriminant z pow m)) /\
              !A A' n. A IN group_carrier modular_group /\
                  A' IN group_carrier modular_group /\
                       (&N:int) divides (A'$1$1 - A$1$1) /\
                       (&N:int) divides (A'$1$2 - &c * A$1$2) /\
                       (&N:int) divides (&c * A'$2$1 - A$2$1) /\
                       (&N:int) divides (A'$2$2 - A$2$2)
                       ==> qcoefficient (&N)
                             (\z. G'(fractional_linear A' z) *
                              modular_discriminant z pow m) n =
                           sg(qcoefficient (&N)
                                (\z. G(fractional_linear A z) *
                                 modular_discriminant z pow m) n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Ghol")
   (CONJUNCTS_THEN2 (LABEL_TAC "Ginv") (CONJUNCTS_THEN2 (LABEL_TAC "Gbd")
     STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  (* G is a quotient a / b in the ring of level N. *)
  MP_TAC(SPECL [`N:num`; `m:num`; `G:complex->complex`]
    LEVEL_N_FUNCTION_FRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:complex->complex`
   (X_CHOOSE_THEN `b:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Gba")))))) THEN
  (* The monic relation of G over the polynomials in j, for a and b. *)
  MP_TAC(SPECL [`N:num`; `m:num`; `G:complex->complex`]
    GAMMAN_MODFUN_INTEGRAL_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `n:num`
   (X_CHOOSE_THEN `cf:num->num->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Grel"))))) THEN
  ABBREV_TAC
   `p = \i. RESTRICTION upper_halfplane
              (\z. vsum (0..n) (\k. (cf:num->num->complex) i k *
                                    klein_j z pow k))` THEN
  SUBGOAL_THEN
   `!i. (p:num->complex->complex) i IN ring_carrier(level_n_ring N)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "p" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC LEVEL_N_RING_POLY_JINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z. z IN upper_halfplane
          ==> (p:num->complex->complex) i z =
              vsum (0..n) (\k. (cf:num->num->complex) i k * klein_j z pow k)`
  (LABEL_TAC "pval") THENL
   [EXPAND_TAC "p" THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> a z pow d +
            vsum {i | i < d}
                 (\i. (p:num->complex->complex) i z * b z pow (d - i) *
                      a z pow i) =
            Cx(&0)`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`d:num`; `\i. (p:num->complex->complex) i z`;
      `(G:complex->complex) z`; `(a:complex->complex) z`;
      `(b:complex->complex) z`] MONIC_RELATION_FRACTION) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    SUBGOAL_THEN `{i:num | i < d} = 0..d-1` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "Grel" (MP_TAC o SPEC `z:complex`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The conjugates of a, b and of the coefficients. *)
  MP_TAC(SPECL [`N:num`; `sg:complex->complex`; `c:num`;
                `a:complex->complex`] LEVEL_N_CONJUGATE_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ca"))) THEN
  MP_TAC(SPECL [`N:num`; `sg:complex->complex`; `c:num`;
                `b:complex->complex`] LEVEL_N_CONJUGATE_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b':complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cb"))) THEN
  SUBGOAL_THEN
   `?p'. !i. level_n_conjugates N sg ((p:num->complex->complex) i) (p' i)`
  (X_CHOOSE_TAC `p':num->complex->complex`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `i:num` THEN
    MP_TAC(SPECL [`N:num`; `sg:complex->complex`; `c:num`;
                  `(p:num->complex->complex) i`]
      LEVEL_N_CONJUGATE_COMPLEX) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `y:complex->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPECL
      [`(ring_matrix_1 integer_ring:mat2)`;
       `(ring_matrix_1 integer_ring:mat2)`])) THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; MAT2_ID_DIAG_CONG] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
    MATCH_MP_TAC LEVEL_N_TRANSLATE_ID THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `level_n_conjugates N sg a a' /\ level_n_conjugates N sg b b'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "ca"
      (MP_TAC o SPECL
       [`(ring_matrix_1 integer_ring:mat2)`;
        `(ring_matrix_1 integer_ring:mat2)`]);
      USE_THEN "cb"
      (MP_TAC o SPECL
       [`(ring_matrix_1 integer_ring:mat2)`;
        `(ring_matrix_1 integer_ring:mat2)`])] THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; MAT2_ID_DIAG_CONG] THEN
    MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
    MATCH_MP_TAC LEVEL_N_TRANSLATE_ID THEN
    EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (p':num->complex->complex) i IN ring_carrier(level_n_ring N)`
  ASSUME_TAC THENL [ASM_SMT_TAC[level_n_conjugates]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `sg:complex->complex`; `a:complex->complex`;
                `a':complex->complex`] LEVEL_N_CONJUGATES_QSUMS) THEN
  MP_TAC(SPECL [`N:num`; `sg:complex->complex`; `b:complex->complex`;
                `b':complex->complex`] LEVEL_N_CONJUGATES_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  (* The conjugate relation. *)
  MP_TAC(ISPECL
   [`&N:real`; `sg:complex->complex`; `d:num`;
    `a:complex->complex`; `a':complex->complex`; `level_n_qexp N a`;
    `b:complex->complex`; `b':complex->complex`; `level_n_qexp N b`;
    `p:num->complex->complex`; `p':num->complex->complex`;
    `\i. level_n_qexp N ((p:num->complex->complex) i)`]
   LAURENT_QSUMS_COEFFMAP_MONIC_RELATION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC LEVEL_N_CONJUGATES_QSUMS THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "rel'")] THEN
  (* The quotient G' = a' / b' is holomorphic. *)
  MP_TAC(SPECL [`N:num`; `sg:complex->complex`; `b:complex->complex`;
                `b':complex->complex`] LEVEL_N_CONJUGATES_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`a':complex->complex`; `b':complex->complex`;
    `p':num->complex->complex`; `d:num`]
   HOLOMORPHIC_DIV_OF_MONIC_REL_UHP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[LEVEL_N_RING_HOLOMORPHIC];
      ASM_SMT_TAC[LEVEL_N_RING_HOLOMORPHIC];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[LEVEL_N_RING_HOLOMORPHIC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G':complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "G'hol") (LABEL_TAC "G'ba"))) THEN
  (* G' is a root of the conjugate monic polynomial. *)
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> G' z pow d +
            vsum {i | i < d}
                 (\i. (p':num->complex->complex) i z * G' z pow i) =
            Cx(&0)`
  (LABEL_TAC "G'rel") THENL
   [MP_TAC(ISPECL
     [`\z. (G':complex->complex) z pow d +
           vsum {i | i < d}
                (\i. (p':num->complex->complex) i z * G' z pow i)`;
      `\z:complex. Cx(&0)`; `\z. (b':complex->complex) z pow d`]
     HOLOMORPHIC_UHP_CANCEL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_MUL_LZERO] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
        MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
        REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[LEVEL_N_RING_HOLOMORPHIC];
          MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN ASM_REWRITE_TAC[ETA_AX]]];
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SMT_TAC[LEVEL_N_RING_HOLOMORPHIC];
      EXISTS_TAC `z1:complex` THEN ASM_REWRITE_TAC[COMPLEX_POW_EQ_0];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`d:num`; `\i. (p':num->complex->complex) i z`;
        `(G':complex->complex) z`; `(a':complex->complex) z`;
        `(b':complex->complex) z`] MONIC_RELATION_FRACTION) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [COMPLEX_MUL_SYM] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `G':complex->complex` THEN ASM_REWRITE_TAC[] THEN
  (* Invariance under Gamma(N). *)
  SUBGOAL_THEN
   `!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
          ==> (G':complex->complex)(fractional_linear C z) = G' z`
  (LABEL_TAC "G'inv") THENL
   [X_GEN_TAC `C:mat2` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `C IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_SMT_TAC[GAMMAN_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\z. (G':complex->complex)(fractional_linear C z)`;
      `G':complex->complex`;
      `b':complex->complex`] HOLOMORPHIC_UHP_CANCEL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MOEBIUS_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `C IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
      ASM_SMT_TAC[LEVEL_N_RING_HOLOMORPHIC];
      ASM_SMT_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `fractional_linear C z IN upper_halfplane` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC]
       THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN
       `(b':complex->complex) z = b'(fractional_linear C z) /\
        (a':complex->complex) z = a'(fractional_linear C z)`
       (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_SMT_TAC[LEVEL_N_RING_GAMMAN_INVARIANT]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* The series of G' at a cusp is the conjugate of that of G at the *)
  (* corresponding cusp. *)
  SUBGOAL_THEN
   `!A A'. A IN group_carrier modular_group /\
       A' IN group_carrier modular_group /\
           (&N:int) divides (A'$1$1 - A$1$1) /\
           (&N:int) divides (A'$1$2 - &c * A$1$2) /\
           (&N:int) divides (&c * A'$2$1 - A$2$1) /\
           (&N:int) divides (A'$2$2 - A$2$2)
           ==> bounded_at_infinity
                 (\z. (G':complex->complex)(fractional_linear A' z) *
                      modular_discriminant z pow m) /\
               !n. qcoefficient (&N)
                     (\z. G'(fractional_linear A' z) *
                      modular_discriminant z pow m) n =
                   sg(qcoefficient (&N)
                        (\z. G(fractional_linear A z) *
                         modular_discriminant z pow m) n)`
  (LABEL_TAC "cusp") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `G:complex->complex`; `A:mat2`]
      GAMMAN_INVARIANT_COMPOSE_MOEBIUS) THEN
    MP_TAC(ISPECL [`N:num`; `G':complex->complex`; `A':mat2`]
      GAMMAN_INVARIANT_COMPOSE_MOEBIUS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?M. bounded_at_infinity
            (\z. (G':complex->complex)(fractional_linear A' z) *
             modular_discriminant z pow M)`
    (X_CHOOSE_TAC `M:num`) THENL
     [MP_TAC(ISPECL
       [`d:num`; `\i z. (p':num->complex->complex) i (fractional_linear A' z)`]
       BOUNDED_AT_INFINITY_DELTA_POW_FAMILY) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC LEVEL_N_RING_CUSP_BOUNDED THEN
        EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`d:num`; `\i z. (p':num->complex->complex) i (fractional_linear A' z)`;
        `\z. (G':complex->complex)(fractional_linear A' z)`; `M:num`]
       MONIC_ROOT_BOUNDED_AT_INFINITY) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "G'rel" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`N:num`; `m:num`; `\z. (G:complex->complex)(fractional_linear A z)`]
     LAURENT_QSUMS_POLE_EXISTS) THEN
    MP_TAC(ISPECL
     [`N:num`; `M:num`; `\z. (G':complex->complex)(fractional_linear A' z)`]
     LAURENT_QSUMS_POLE_EXISTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC
     `w':((1->num)->complex)#((1->num)->complex)->bool`) THEN
    DISCH_THEN(X_CHOOSE_TAC
     `w:((1->num)->complex)#((1->num)->complex)->bool`) THEN
    SUBGOAL_THEN
     `level_n_conjugates N sg (level_n_translate A a)
                              (level_n_translate A' a') /\
      level_n_conjugates N sg (level_n_translate A b)
                              (level_n_translate A' b')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "ca" MATCH_MP_TAC; USE_THEN "cb" MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`N:num`; `sg:complex->complex`;
      `level_n_translate A (a:complex->complex)`;
      `level_n_translate A' (a':complex->complex)`]
     LEVEL_N_CONJUGATES_QSUMS) THEN
    MP_TAC(SPECL
     [`N:num`; `sg:complex->complex`;
      `level_n_translate A (b:complex->complex)`;
      `level_n_translate A' (b':complex->complex)`]
     LEVEL_N_CONJUGATES_QSUMS) THEN
    MP_TAC(SPECL
     [`N:num`; `sg:complex->complex`;
      `level_n_translate A (b:complex->complex)`;
      `level_n_translate A' (b':complex->complex)`]
     LEVEL_N_CONJUGATES_NONZERO) THEN
    ASM_SIMP_TAC[LEVEL_N_TRANSLATE_NOT_ZERO] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `w' = laurent_coeffmap (complex_ring,complex_ring) sg w`
    SUBST_ALL_TAC THENL
     [MATCH_MP_TAC LAURENT_QSUMS_QUOTIENT_COEFFMAP THEN
      MAP_EVERY EXISTS_TAC
       [`&N:real`; `\z. (G:complex->complex)(fractional_linear A z)`;
        `\z. (G':complex->complex)(fractional_linear A' z)`;
        `level_n_translate A (a:complex->complex)`;
        `level_n_translate A' (a':complex->complex)`;
        `level_n_translate A (b:complex->complex)`;
        `level_n_translate A' (b':complex->complex)`;
        `level_n_qexp N (level_n_translate A (a:complex->complex))`;
        `level_n_qexp N (level_n_translate A (b:complex->complex))`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[LEVEL_N_TRANSLATE_APPLY;
                   FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`N:num`; `m:num`; `sg:complex->complex`;
      `\z. (G:complex->complex)(fractional_linear A z)`;
      `\z. (G':complex->complex)(fractional_linear A' z)`;
      `w:((1->num)->complex)#((1->num)->complex)->bool`]
     LAURENT_QSUMS_COEFFMAP_QCOEFF) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `c:num`; `B:mat2`]
      SL2Z_DIAG_CONJUGATE_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "cusp" (MP_TAC o SPECL [`A:mat2`; `B:mat2`]) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    REMOVE_THEN "cusp" (MP_TAC o SPECL [`A:mat2`; `A':mat2`]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Section 3. Modular forms of even weight on Gamma(N) and their             *)
(* conjugates.                                                               *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Functions of period 1: the series at width N, and its invariance under    *)
(* the coefficient map when the coefficients are integers.                   *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_QEXPAND_QCOEFF = prove
 (`!N (f:complex->complex).
        ~(N = 0) /\ f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
            bounded_at_infinity f
        ==> laurent_qsums (&N)
              (laurent_qexpand complex_ring N
                (laurent_embed complex_ring
                  (\i:1->num. qcoefficient (&1) f (i one)))) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_QEXPAND THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

let LAURENT_COEFFMAP_EMBED_INTEGRAL = prove
 (`!sg (a:num->complex).
        ring_automorphism complex_ring sg /\
        (!n. ?x. integer x /\ a n = Cx x)
        ==> laurent_coeffmap (complex_ring,complex_ring) sg
              (laurent_embed complex_ring (\i:1->num. a (i one))) =
            laurent_embed complex_ring (\i:1->num. a (i one))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_EMBED_COMPLEX] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `i:1->num` THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC o
    SPEC `(i:1->num) one`) THEN
  ASM_SIMP_TAC[]);;

let LAURENT_COEFFMAP_QEXPAND_INTEGRAL = prove
 (`!N sg (a:num->complex).
        ~(N = 0) /\ ring_automorphism complex_ring sg /\
        (!n. ?x. integer x /\ a n = Cx x)
        ==> laurent_coeffmap (complex_ring,complex_ring) sg
              (laurent_qexpand complex_ring N
                (laurent_embed complex_ring (\i:1->num. a (i one)))) =
            laurent_qexpand complex_ring N
              (laurent_embed complex_ring (\i:1->num. a (i one)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  ASM_SIMP_TAC[LAURENT_COEFFMAP_QEXPAND; FIELD_COMPLEX_RING;
               LAURENT_EMBED_COMPLEX_IN_CARRIER;
               LAURENT_COEFFMAP_EMBED_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* Forms of weight 12 m on Gamma(N) and functions of level N with poles of   *)
(* order at most m at the cusps correspond by the factor Delta^m; the        *)
(* conjugate of a form of weight 12 m.                                       *)
(* ------------------------------------------------------------------------- *)

let GAMMAN_FORM_DIV_DELTA_POW = prove
 (`!N m (U:complex->complex).
        modular_form (12 * m) (principal_congruence_subgroup N) U
        ==> (\z. U z / modular_discriminant z pow m) holomorphic_on
            upper_halfplane /\
            (!B z. B IN group_carrier modular_group /\ z IN upper_halfplane
                   ==> U(fractional_linear B z) /
                       modular_discriminant(fractional_linear B z) pow m *
                       modular_discriminant z pow m =
                       modular_slash (&(12 * m)) B U z) /\
            (!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
                   ==> U(fractional_linear C z) /
                       modular_discriminant(fractional_linear C z) pow m =
                       U z / modular_discriminant z pow m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    ASM_REWRITE_TAC[ETA_AX; COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO]
    THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
    REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR; SLASH_APPLY] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
    SUBGOAL_THEN
     `~(automorphy_factor B z pow (12 * m) = Cx(&0)) /\
         ~(modular_discriminant z pow m = Cx(&0))`
    MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO;
                   AUTOMORPHY_FACTOR_NONZERO_MODULAR];
      SPEC_TAC(`automorphy_factor B z pow (12 * m)`,`J:complex`) THEN
      SPEC_TAC(`modular_discriminant z pow m`,`D:complex`) THEN
      CONV_TAC COMPLEX_FIELD];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`C:mat2`; `z:complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `C IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMAN_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`C:mat2`; `z:complex`]) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(modular_discriminant z pow m = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; MODULAR_DISCRIMINANT_NONZERO];
      SPEC_TAC(`modular_discriminant z pow m`,`D:complex`) THEN
      CONV_TAC COMPLEX_FIELD]]);;

let GAMMAN_FUNCTION_MUL_DELTA_POW = prove
 (`!N m (G:complex->complex).
        G holomorphic_on upper_halfplane /\
        (!C z. C IN principal_congruence_subgroup N /\ z IN upper_halfplane
         ==> G(fractional_linear C z) = G z) /\
        (!B. B IN group_carrier modular_group
             ==> bounded_at_infinity
                 (\z. G(fractional_linear B z) * modular_discriminant z pow m))
        ==> modular_form (12 * m) (principal_congruence_subgroup N)
            (\z. G z * modular_discriminant z pow m) /\
            !B z. B IN group_carrier modular_group /\ z IN upper_halfplane
                  ==> modular_slash (&(12 * m)) B
                      (\z. G z * modular_discriminant z pow m)
                      z =
                      G(fractional_linear B z) * modular_discriminant z pow m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SLASH_APPLY] THEN
    ASM_SIMP_TAC[MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
    REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_POW_POW] THEN
    SUBGOAL_THEN `~(automorphy_factor B z pow (12 * m) = Cx(&0))` MP_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_POW_EQ_0; AUTOMORPHY_FACTOR_NONZERO_MODULAR];
      SPEC_TAC(`automorphy_factor B z pow (12 * m)`,`J:complex`) THEN
      SPEC_TAC(`modular_discriminant z pow m`,`D:complex`) THEN
      CONV_TAC COMPLEX_FIELD];
    DISCH_TAC THEN REWRITE_TAC[MODULAR_FORM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
      REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_MODULAR_DISCRIMINANT];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `A IN group_carrier modular_group` ASSUME_TAC THENL
       [ASM_MESON_TAC[GAMMAN_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `A:mat2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`modular_slash (&(12 * m)) A
        (\z. (G:complex->complex) z * modular_discriminant z pow m)`;
        `\z. (G:complex->complex)(fractional_linear A z) *
            modular_discriminant z pow m`]
       BOUNDED_AT_INFINITY_EQ) THEN
      ASM_SIMP_TAC[]]]);;

let MODULAR_FORM_CONJUGATE_WEIGHT_12 = prove
 (`!N m (U:complex->complex) sg c.
        ~(N = 0) /\
            modular_form (12 * m) (principal_congruence_subgroup N) U /\
        ring_automorphism complex_ring sg /\ coprime(c,N) /\
        sg(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
        cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow c
        ==> ?U'. modular_form (12 * m) (principal_congruence_subgroup N) U' /\
                 !A A' n. A IN group_carrier modular_group /\
                     A' IN group_carrier modular_group /\
                          (&N:int) divides (A'$1$1 - A$1$1) /\
                          (&N:int) divides (A'$1$2 - &c * A$1$2) /\
                          (&N:int) divides (&c * A'$2$1 - A$2$1) /\
                          (&N:int) divides (A'$2$2 - A$2$2)
                          ==> qcoefficient (&N)
                              (modular_slash (&(12 * m)) A' U') n =
                              sg(qcoefficient (&N)
                                 (modular_slash (&(12 * m)) A U)
                                 n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAMMAN_FORM_DIV_DELTA_POW) THEN
  MP_TAC(ISPECL
   [`N:num`; `m:num`; `\z. (U:complex->complex) z /
    modular_discriminant z pow m`;
    `sg:complex->complex`; `c:num`] LEVEL_N_FUNCTION_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\z. (U:complex->complex)(fractional_linear B z) /
           modular_discriminant(fractional_linear B z) pow m *
               modular_discriminant z pow m`;
      `modular_slash (&(12 * m)) B (U:complex->complex)`]
      BOUNDED_AT_INFINITY_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[MODULAR_FORM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `G':complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `G':complex->complex`]
    GAMMAN_FUNCTION_MUL_DELTA_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC `\z. (G':complex->complex) z * modular_discriminant z pow m` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&N)
      (\z. (G':complex->complex)(fractional_linear A' z) *
       modular_discriminant z pow m) n`
      THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPECL [`A:mat2`; `A':mat2`; `n:num`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN
  MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Slash operators on products and powers that are given on the upper half   *)
(* plane only; roots of functions that are bounded or vanish at infinity;    *)
(* the series of the translates of a form on Gamma(N).                       *)
(* ------------------------------------------------------------------------- *)

let SLASH_MUL_POINTWISE = prove
 (`!k w (f:complex->complex) (e:complex->complex) (u:complex->complex) B z.
        (!z. z IN upper_halfplane ==> f z * e z = u z) /\
            B IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash (&k) B f z * modular_slash (&w) B e z =
            modular_slash (&(k + w)) B u z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:complex->complex)(fractional_linear B z) =
                f(fractional_linear B z) * e(fractional_linear B z)`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ASM_REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_ADD; COMPLEX_INV_MUL] THEN
    CONV_TAC COMPLEX_RING]);;

let SLASH_POW_POINTWISE = prove
 (`!k n (f:complex->complex) (u:complex->complex) B z.
        (!z. z IN upper_halfplane ==> f z pow n = u z) /\
            B IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash (&k) B f z pow n = modular_slash (&(n * k)) B u z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:complex->complex)(fractional_linear B z) =
      f(fractional_linear B z) pow n`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ASM_REWRITE_TAC[SLASH_APPLY; COMPLEX_POW_MUL; COMPLEX_POW_INV;
                    COMPLEX_POW_POW] THEN
    REWRITE_TAC[MULT_SYM]]);;

let BOUNDED_AT_INFINITY_OF_POW = prove
 (`!n (f:complex->complex).
        ~(n = 0) /\ bounded_at_infinity (\z. f z pow n)
        ==> bounded_at_infinity f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BOUNDED_AT_INFINITY_ALT; COMPLEX_NORM_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `b:real` (X_CHOOSE_THEN `c:real` ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`max (&1) b`; `c:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `norm((f:complex->complex) z) <= &1` THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `n:num`; `norm((f:complex->complex) z)`]
    REAL_POW_MONO) THEN
  REWRITE_TAC[REAL_POW_1] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]; REAL_ARITH_TAC]);;

let VANISHING_AT_INFINITY_OF_POW = prove
 (`!n (f:complex->complex).
        ~(n = 0) /\ ((\z. f z pow n) --> Cx(&0)) at_im_posinfinity
        ==> (f --> Cx(&0)) at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY; COMPLEX_NORM_POW] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(e:real) pow n`) THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LE2_REV THEN
  EXISTS_TAC `n:num` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let VANISHING_AT_INFINITY_QCOEFF_0 = prove
 (`!h (f:complex->complex).
        &0 < h /\ f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f(z + Cx h) = f z) /\
            bounded_at_infinity f
        ==>
        ((f --> Cx(&0)) at_im_posinfinity <=> qcoefficient h f 0 = Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC QEXPANSION_VANISHING THEN
  EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC QCOEFF THEN ASM_REWRITE_TAC[]);;

let MODULAR_FORM_SLASH_QSUMS = prove
 (`!N k (f:complex->complex) A.
        ~(N = 0) /\ modular_form k (principal_congruence_subgroup N) f /\
            A IN group_carrier modular_group
        ==> modular_slash (&k) A f holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane
             ==> modular_slash (&k) A f (z + Cx(&N)) =
                 modular_slash (&k) A f z) /\
            bounded_at_infinity (modular_slash (&k) A f) /\
            laurent_qsums (&N)
              (laurent_embed complex_ring
                (\i:1->num. qcoefficient (&N) (modular_slash (&k) A f)
                 (i one)))
              (modular_slash (&k) A f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q /\ r) /\ (p /\ q /\ r ==> s) ==> p /\ q /\ r /\ s`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `A IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_PERIODIC_GAMMAN THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* A quotient u / b whose n-th power is w: if u^n = w b^n with holomorphic   *)
(* u, w and b, b not identically zero, then u = f b and f^n = w with f       *)
(* holomorphic. When b, u, w are modular forms of weights l, k + l and n k   *)
(* on a group, f is a modular form of weight k, cuspidal if w is.            *)
(* ------------------------------------------------------------------------- *)

let HOLOMORPHIC_QUOTIENT_OF_POW_RELATION = prove
 (`!n (u:complex->complex) (w:complex->complex) (b:complex->complex).
        ~(n = 0) /\ u holomorphic_on upper_halfplane /\
            w holomorphic_on upper_halfplane /\
        b holomorphic_on upper_halfplane /\
            (?z. z IN upper_halfplane /\ ~(b z = Cx(&0))) /\
        (!z. z IN upper_halfplane ==> u z pow n = w z * b z pow n)
        ==> ?f. f holomorphic_on upper_halfplane /\
                (!z. z IN upper_halfplane ==> f z * b z = u z) /\
                (!z. z IN upper_halfplane ==> f z pow n = w z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC)
       (LABEL_TAC "rel")))))) THEN
  MP_TAC(ISPECL
   [`u:complex->complex`; `b:complex->complex`;
    `\k z. if k = 0 then --((w:complex->complex) z) else Cx(&0)`; `n:num`]
   HOLOMORPHIC_DIV_OF_MONIC_REL_UHP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_CASES_TAC `k = 0` THEN
      ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_NEG; ETA_AX];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `vsum {k | k < n}
             (\k. (if k = 0 then --((w:complex->complex) z) else Cx(&0)) *
                  (b:complex->complex) z pow (n - k) *
                  (u:complex->complex) z pow k) =
        --(w z) * b z pow n`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `vsum {k | k < n}
               (\k. if k = 0
                    then --((w:complex->complex) z) *
                         (b:complex->complex) z pow n
                    else vec 0)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
          REWRITE_TAC[] THEN COND_CASES_TAC THEN
          ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; SUB_0;
                          complex_pow; COMPLEX_MUL_RID];
          REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM] THEN
          ASM_REWRITE_TAC[LT_NZ]];
        ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z pow n`; `w:complex->complex`;
    `\z. (b:complex->complex) z pow n`] HOLOMORPHIC_UHP_CANCEL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_POW; ETA_AX; GSYM COMPLEX_POW_MUL] THEN
  EXISTS_TAC `z0:complex` THEN ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]);;

let MODULAR_FORM_QUOTIENT_OF_POW = prove
 (`!G k l n (f:complex->complex) (b:complex->complex)
    (u:complex->complex) (w:complex->complex).
        G SUBSET group_carrier modular_group /\ ~(n = 0) /\
        modular_form l G b /\ (?z. z IN upper_halfplane /\ ~(b z = Cx(&0))) /\
        modular_form (k + l) G u /\ modular_form (n * k) G w /\
        f holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f z * b z = u z) /\
        (!z. z IN upper_halfplane ==> f z pow n = w z)
        ==> modular_form k G f /\
            (cusp_form (n * k) G w ==> cusp_form k G f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `(f:complex->complex) holomorphic_on upper_halfplane /\
    (!A z. A IN G /\ z IN upper_halfplane ==> modular_slash (&k) A f z = f z)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `A:mat2` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `A IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`modular_slash (&k) A (f:complex->complex)`; `f:complex->complex`;
      `b:complex->complex`] HOLOMORPHIC_UHP_CANCEL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SLASH THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `A IN group_carrier modular_group` THEN
      SIMP_TAC[MODULAR_GROUP_CARRIER; IN_ELIM_THM; INT_LT_01];
      ASM_MESON_TAC[MODULAR_FORM_HOLOMORPHIC];
      ASM_MESON_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:num`; `l:num`; `f:complex->complex`; `b:complex->complex`;
        `u:complex->complex`; `A:mat2`; `z:complex`]
       SLASH_MUL_POINTWISE) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `modular_form (k + l) G (u:complex->complex)` THEN
      UNDISCH_TAC `modular_form l G (b:complex->complex)` THEN
      REWRITE_TAC[MODULAR_FORM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!B z. B IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&k) B (f:complex->complex) z pow n =
              modular_slash (&(n * k)) B (w:complex->complex) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SLASH_POW_POINTWISE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MODULAR_FORM; CUSP_FORM] THEN CONJ_TAC THENL
   [X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC BOUNDED_AT_INFINITY_OF_POW THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\z. modular_slash (&k) B (f:complex->complex) z pow n`;
      `modular_slash (&(n * k)) B (w:complex->complex)`]
      BOUNDED_AT_INFINITY_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[MODULAR_FORM];
    STRIP_TAC THEN X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
    MATCH_MP_TAC VANISHING_AT_INFINITY_OF_POW THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`\z. modular_slash (&k) B (f:complex->complex) z pow n`;
      `modular_slash (&(n * k)) B (w:complex->complex)`]
      VANISHING_AT_INFINITY_EQ) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Series: if u' and w' are represented by the conjugates of the series of   *)
(* f e and f^n, and the series of e is fixed, then u'^n = w' e^n.            *)
(* ------------------------------------------------------------------------- *)

let LAURENT_QSUMS_POW_RELATION = prove
 (`!h sg n (e:complex->complex) (u':complex->complex)
    (w':complex->complex) sf se.
        &0 < h /\ ring_homomorphism(complex_ring,complex_ring) sg /\
        sf IN ring_carrier(laurent_field complex_ring) /\
        laurent_qsums h se e /\
        laurent_coeffmap (complex_ring,complex_ring) sg se = se /\
        laurent_qsums h
          (laurent_coeffmap (complex_ring,complex_ring) sg
            (ring_mul (laurent_field complex_ring) sf se)) u' /\
        laurent_qsums h
          (laurent_coeffmap (complex_ring,complex_ring) sg
            (ring_pow (laurent_field complex_ring) sf n)) w'
        ==> !z. z IN upper_halfplane ==> u' z pow n = w' z * e z pow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `sg:complex->complex`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `se IN ring_carrier(laurent_field complex_ring) /\
    laurent_coeffmap (complex_ring,complex_ring) sg sf IN
    ring_carrier(laurent_field complex_ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[laurent_qsums; RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MATCH_MP_TAC LAURENT_QSUMS_FUN_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`;
    `ring_pow (laurent_field complex_ring)
      (laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_mul (laurent_field complex_ring) sf se)) n`] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`h:real`;
      `laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_mul (laurent_field complex_ring) sf se)`;
      `u':complex->complex`; `n:num`] LAURENT_QSUMS_POW) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow (laurent_field complex_ring)
      (laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_mul (laurent_field complex_ring) sf se)) n =
    ring_mul (laurent_field complex_ring)
      (laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_pow (laurent_field complex_ring) sf n))
      (ring_pow (laurent_field complex_ring) se n)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW; RING_MUL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:real`;
    `laurent_coeffmap (complex_ring,complex_ring) sg
      (ring_pow (laurent_field complex_ring) sf n)`;
    `ring_pow (laurent_field complex_ring)
      (se:((1->num)->complex)#((1->num)->complex)->bool) n`;
    `w':complex->complex`; `\z. (e:complex->complex) z pow n`]
   LAURENT_QSUMS_MUL) THEN
  ASM_SIMP_TAC[LAURENT_QSUMS_POW]);;

(* The conjugate of a form of weight 12 m, in terms of series.               *)

let MODULAR_FORM_CONJUGATE_WEIGHT_12_QSUMS = prove
 (`!N m (U:complex->complex) sg c.
        ~(N = 0) /\
            modular_form (12 * m) (principal_congruence_subgroup N) U /\
        ring_automorphism complex_ring sg /\ coprime(c,N) /\
        sg(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
        cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow c
        ==> ?U'. modular_form (12 * m) (principal_congruence_subgroup N) U' /\
                 !A A' s. A IN group_carrier modular_group /\
                     A' IN group_carrier modular_group /\
                          (&N:int) divides (A'$1$1 - A$1$1) /\
                          (&N:int) divides (A'$1$2 - &c * A$1$2) /\
                          (&N:int) divides (&c * A'$2$1 - A$2$1) /\
                          (&N:int) divides (A'$2$2 - A$2$2) /\
                          laurent_qsums (&N) s (modular_slash (&(12 * m)) A U)
                          ==> laurent_qsums (&N)
                                (laurent_coeffmap
                                  (complex_ring,complex_ring) sg s)
                                (modular_slash (&(12 * m)) A' U')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULAR_FORM_CONJUGATE_WEIGHT_12) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `U':complex->complex` THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `12 * m`; `U:complex->complex`; `A:mat2`]
    MODULAR_FORM_SLASH_QSUMS) THEN
  MP_TAC(ISPECL [`N:num`; `12 * m`; `U':complex->complex`; `A':mat2`]
    MODULAR_FORM_SLASH_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s = laurent_embed complex_ring
         (\i:1->num. qcoefficient (&N)
          (modular_slash (&(12 * m)) A (U:complex->complex))
                       (i one))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`&N:real`; `modular_slash (&(12 * m)) A (U:complex->complex)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP LAURENT_COEFFMAP_EMBED_COMPLEX th]) THEN
  SUBGOAL_THEN
   `(\i:1->num. (sg:complex->complex)
                (qcoefficient (&N)
                 (modular_slash (&(12 * m)) A (U:complex->complex))
                        (i one))) =
    (\i:1->num. qcoefficient (&N)
     (modular_slash (&(12 * m)) A' (U':complex->complex))
                       (i one))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:1->num` THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of a modular form of even weight on Gamma(N).               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_CONJUGATE_EVEN = prove
 (`!N k (f:complex->complex) sg c.
     ~(N = 0) /\ EVEN k /\
         modular_form k (principal_congruence_subgroup N) f /\
     ring_automorphism complex_ring sg /\ coprime(c,N) /\
     sg(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
     cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow c
     ==> ?f'. modular_form k (principal_congruence_subgroup N) f' /\
              (cusp_form k (principal_congruence_subgroup N) f
               ==> cusp_form k (principal_congruence_subgroup N) f') /\
              !A A' n. A IN group_carrier modular_group /\
                  A' IN group_carrier modular_group /\
                       (&N:int) divides (A'$1$1 - A$1$1) /\
                       (&N:int) divides (A'$1$2 - &c * A$1$2) /\
                       (&N:int) divides (&c * A'$2$1 - A$2$1) /\
                       (&N:int) divides (A'$2$2 - A$2$2)
                       ==> qcoefficient (&N) (modular_slash (&k) A' f') n =
                           sg(qcoefficient (&N) (modular_slash (&k) A f) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP COMPLEX_RING_AUTOMORPHISM th in
    ASSUME_TAC(CONJUNCT1 th') THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th'))) THEN
  SUBGOAL_THEN `&0 < &N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  (* A level one form e of weight 11 k with integral coefficients. *)
  MP_TAC(SPECL [`2 * k`; `k DIV 2`] LEVEL_ONE_INTEGRAL_QEXP_CONST_1) THEN
  SUBGOAL_THEN `4 * (2 * k) + 6 * (k DIV 2) = 11 * k` SUBST1_TAC THENL
   [UNDISCH_TAC `EVEN k` THEN REWRITE_TAC[EVEN_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST1_TAC) THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!n. ?x. integer x /\ qcoefficient (&1) (e:complex->complex) n = Cx x`
  ASSUME_TAC THENL [ASM_MESON_TAC[INTEGER_REAL_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `modular_form (11 * k) (principal_congruence_subgroup N) e`
  ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form (11 * k) (group_carrier modular_group) e` THEN
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MODULAR_FORM_MULT_SUBSET) THEN
    REWRITE_TAC[GAMMAN_SUBSET_SL2Z];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!B z. B IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&(11 * k)) B (e:complex->complex) z = e z`
  (LABEL_TAC "einv") THENL
   [UNDISCH_TAC `modular_form (11 * k) (group_carrier modular_group) e` THEN
    SIMP_TAC[MODULAR_FORM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN upper_halfplane /\ ~((e:complex->complex) z = Cx(&0))`
  (X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THENL
   [REWRITE_TAC[MESON[] `(?z. z IN upper_halfplane /\ ~(e z = Cx(&0))) <=>
                         ~(!z. z IN upper_halfplane ==> e z = Cx(&0))`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `e:complex->complex`; `\z:complex. Cx(&0)`]
      QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `0`) THEN
    ASM_SIMP_TAC[QCOEFF_ZERO_FUNCTION; REAL_LT_01; CX_INJ; REAL_OF_NUM_EQ;
                 ARITH_EQ];
    ALL_TAC] THEN
  (* The series of e at width N. *)
  ABBREV_TAC
   `se = laurent_qexpand complex_ring N
          (laurent_embed complex_ring
            (\i:1->num. qcoefficient (&1) (e:complex->complex) (i one)))` THEN
  SUBGOAL_THEN
   `laurent_qsums (&N) se e /\
    laurent_coeffmap (complex_ring,complex_ring) sg se = se`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "se" THEN CONJ_TAC THENL
     [MATCH_MP_TAC LAURENT_QSUMS_QEXPAND_QCOEFF THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[MODULAR_FORM_HOLOMORPHIC; LEVEL_ONE_PERIODIC_1;
                    MODULAR_FORM_BOUNDED_AT_INFINITY];
      MATCH_MP_TAC LAURENT_COEFFMAP_QEXPAND_INTEGRAL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(se = ring_0(laurent_field complex_ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`&N:real`; `e:complex->complex`] LAURENT_QSUMS_ZERO) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:complex->complex) (u:complex->complex) B z.
        (!z. z IN upper_halfplane ==> g z * e z = u z) /\
            B IN group_carrier modular_group /\ z IN upper_halfplane
        ==> modular_slash (&k) B g z * e z = modular_slash (&(12 * k)) B u z`
  (LABEL_TAC "sq") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:num`; `11 * k`; `g:complex->complex`; `e:complex->complex`;
      `u:complex->complex`; `B:mat2`; `z:complex`] SLASH_MUL_POINTWISE) THEN
    ASM_SIMP_TAC[ARITH_RULE `k + 11 * k = 12 * k`];
    ALL_TAC] THEN
  (* The forms f e and f^12 of weight 12 k, and their conjugates. *)
  SUBGOAL_THEN
   `modular_form (12 * k) (principal_congruence_subgroup N)
       (\z. (f:complex->complex) z * e z) /\
    modular_form (12 * k) (principal_congruence_subgroup N)
        (\z. (f:complex->complex) z pow 12)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `12 * k = k + 11 * k` SUBST1_TAC THENL
       [ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_FORM_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `k:num`; `\z. (f:complex->complex) z * (e:complex->complex) z`;
    `sg:complex->complex`; `c:num`]
   MODULAR_FORM_CONJUGATE_WEIGHT_12_QSUMS) THEN
  MP_TAC(ISPECL
   [`N:num`; `k:num`; `\z. (f:complex->complex) z pow 12`;
    `sg:complex->complex`; `c:num`]
   MODULAR_FORM_CONJUGATE_WEIGHT_12_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cw"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u':complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cu"))) THEN
  (* The series at the identity. *)
  MP_TAC(ISPECL
         [`N:num`; `k:num`; `f:complex->complex`;
          `(ring_matrix_1 integer_ring:mat2)`]
    MODULAR_FORM_SLASH_QSUMS) THEN
  ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID] THEN
  ABBREV_TAC
   `sf = laurent_embed complex_ring
          (\i:1->num. qcoefficient (&N) (f:complex->complex) (i one))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_qsums (&N)
      (laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_mul (laurent_field complex_ring) sf se))
      (u':complex->complex) /\
    laurent_qsums (&N)
      (laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_pow (laurent_field complex_ring) sf 12))
      (w':complex->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "cu" (MP_TAC o SPECL
       [`(ring_matrix_1 integer_ring:mat2)`;
        `(ring_matrix_1 integer_ring:mat2)`;
        `ring_mul (laurent_field complex_ring)
           (sf:((1->num)->complex)#((1->num)->complex)->bool) se`]);
      USE_THEN "cw" (MP_TAC o SPECL
       [`(ring_matrix_1 integer_ring:mat2)`;
        `(ring_matrix_1 integer_ring:mat2)`;
        `ring_pow (laurent_field complex_ring)
           (sf:((1->num)->complex)#((1->num)->complex)->bool) 12`])] THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; MAT2_ID_DIAG_CONG; SLASH_ID] THEN
    DISCH_THEN MATCH_MP_TAC THENL
     [MP_TAC(ISPECL
       [`&N:real`; `sf:((1->num)->complex)#((1->num)->complex)->bool`;
        `se:((1->num)->complex)#((1->num)->complex)->bool`;
        `f:complex->complex`; `e:complex->complex`] LAURENT_QSUMS_MUL) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`&N:real`; `sf:((1->num)->complex)#((1->num)->complex)->bool`;
        `f:complex->complex`; `12`] LAURENT_QSUMS_POW) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The quotient f' = u' / e, with f'^12 = w'. *)
  MP_TAC(ISPECL
   [`&N:real`; `sg:complex->complex`; `12`; `e:complex->complex`;
    `u':complex->complex`; `w':complex->complex`;
    `sf:((1->num)->complex)#((1->num)->complex)->bool`;
    `se:((1->num)->complex)#((1->num)->complex)->bool`]
   LAURENT_QSUMS_POW_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[laurent_qsums]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`12`; `u':complex->complex`; `w':complex->complex`;
    `e:complex->complex`] HOLOMORPHIC_QUOTIENT_OF_POW_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULAR_FORM_HOLOMORPHIC];
      ASM_SMT_TAC[MODULAR_FORM_HOLOMORPHIC];
      ASM_SMT_TAC[MODULAR_FORM_HOLOMORPHIC];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`principal_congruence_subgroup N`; `k:num`; `11 *
    k`; `12`; `f':complex->complex`;
    `e:complex->complex`; `u':complex->complex`; `w':complex->complex`]
   MODULAR_FORM_QUOTIENT_OF_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GAMMAN_SUBSET_SL2Z; ARITH_EQ] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `k + 11 * k = 12 * k` SUBST1_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))] THEN
  EXISTS_TAC `f':complex->complex` THEN ASM_REWRITE_TAC[] THEN
  (* The coefficients at corresponding cusps. *)
  SUBGOAL_THEN
   `!A A' n. A IN group_carrier modular_group /\
       A' IN group_carrier modular_group /\
             (&N:int) divides (A'$1$1 - A$1$1) /\
             (&N:int) divides (A'$1$2 - &c * A$1$2) /\
             (&N:int) divides (&c * A'$2$1 - A$2$1) /\
             (&N:int) divides (A'$2$2 - A$2$2)
             ==> qcoefficient (&N)
                 (modular_slash (&k) A' (f':complex->complex)) n =
                 sg(qcoefficient (&N)
                    (modular_slash (&k) A (f:complex->complex)) n)`
  (LABEL_TAC "coef") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`; `A:mat2`]
      MODULAR_FORM_SLASH_QSUMS) THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f':complex->complex`; `A':mat2`]
      MODULAR_FORM_SLASH_QSUMS) THEN
    MP_TAC(ISPECL
     [`N:num`; `12 * k`; `\z. (f:complex->complex) z * e z`; `A:mat2`]
     MODULAR_FORM_SLASH_QSUMS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
    USE_THEN "cu" (MP_TAC o SPECL
     [`A:mat2`; `A':mat2`;
      `laurent_embed complex_ring
        (\i:1->num. qcoefficient (&N)
           (modular_slash (&(12 * k)) A (\z. (f:complex->complex) z * e z))
           (i one))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`&N:real`; `sg:complex->complex`;
      `modular_slash (&k) A (f:complex->complex)`;
      `modular_slash (&k) A' (f':complex->complex)`;
      `modular_slash (&(12 * k)) A (\z. (f:complex->complex) z * e z)`;
      `modular_slash (&(12 * k)) A' (u':complex->complex)`;
      `e:complex->complex`; `e:complex->complex`;
      `laurent_embed complex_ring
        (\i:1->num. qcoefficient (&N)
         (modular_slash (&k) A (f:complex->complex))
         (i one))`;
      `laurent_embed complex_ring
        (\i:1->num. qcoefficient (&N)
         (modular_slash (&k) A' (f':complex->complex))
                      (i one))`;
      `laurent_embed complex_ring
        (\i:1->num. qcoefficient (&N)
           (modular_slash (&(12 * k)) A (\z. (f:complex->complex) z * e z))
           (i one))`;
      `se:((1->num)->complex)#((1->num)->complex)->bool`]
     LAURENT_QSUMS_QUOTIENT_COEFFMAP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "sq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP LAURENT_COEFFMAP_EMBED_COMPLEX th]) THEN
    DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&n)`) THEN
    REWRITE_TAC[LAURENT_COEFF_EMBED_COMPLEX; INT_POS; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Cusp forms go to cusp forms. *)
  SUBGOAL_THEN
   `!B. B IN group_carrier modular_group
        ==> ((modular_slash (&k) B (f':complex->complex)) --> Cx(&0))
            at_im_posinfinity`
  MP_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `modular_form k (principal_congruence_subgroup N)
        (f':complex->complex)` THEN
    REWRITE_TAC[MODULAR_FORM; CUSP_FORM] THEN SIMP_TAC[]] THEN
  X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `c:num`; `B:mat2`] SL2Z_DIAG_CONJUGATE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:mat2` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`; `A:mat2`]
    MODULAR_FORM_SLASH_QSUMS) THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `f':complex->complex`; `B:mat2`]
    MODULAR_FORM_SLASH_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&N:real`; `modular_slash (&k) B (f':complex->complex)`]
    VANISHING_AT_INFINITY_QCOEFF_0) THEN
  MP_TAC(ISPECL [`&N:real`; `modular_slash (&k) A (f:complex->complex)`]
    VANISHING_AT_INFINITY_QCOEFF_0) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((modular_slash (&k) A (f:complex->complex)) --> Cx(&0))
      at_im_posinfinity`
   (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `cusp_form k (principal_congruence_subgroup N)
    (f:complex->complex)` THEN
    REWRITE_TAC[CUSP_FORM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "coef" (MP_TAC o SPECL [`A:mat2`; `B:mat2`; `0`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Section 4. Modular forms on Gamma_1(N) and their conjugates.              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* An automorphism of the complex field raises exp(2 pi i / N) to a power    *)
(* prime to N.                                                               *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_AUTOMORPHISM_ROOT_OF_UNITY = prove
 (`!N sg. ~(N = 0) /\ ring_automorphism complex_ring sg
          ==> ?c. coprime(c,N) /\
                  sg(cexp(Cx(&2) * Cx pi * ii / Cx(&N))) =
                  cexp(Cx(&2) * Cx pi * ii / Cx(&N)) pow c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  MP_TAC(SPEC `N:num` G0R_ZETA_ORDER) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `z = cexp(Cx(&2) * Cx pi * ii / Cx(&N))` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(complex_ring,complex_ring) sg`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_monomorphism] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`sg:complex->complex`; `complex_ring`; `complex_ring`;
                 `z:complex`] RING_ORDER_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `(sg:complex->complex) z`; `N:num`]
    RING_POW_EQ_1) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW;
                  DIVIDES_REFL] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `N:num` COMPLEX_ROOTS_UNITY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(sg:complex->complex) z`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `cexp(Cx(&2) * Cx pi * ii * Cx(&j / &N)) = z pow j`
  SUBST1_TAC THENL
   [EXPAND_TAC "z" THEN REWRITE_TAC[GSYM CEXP_N; CX_DIV] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `~(Cx(&N) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  EXISTS_TAC `j:num` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`; `z:complex`; `j:num`]
    RING_ORDER_POW_GEN) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `j = 0` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COPRIME_1];
    DISCH_TAC THEN
    MP_TAC(SPECL [`gcd(N:num,j)`; `N:num`] DIVIDES_DIV_MULT) THEN
    REWRITE_TAC[NUMBER_RULE `gcd(a:num,b) divides a`] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN REWRITE_TAC[COPRIME_GCD] THEN
    REWRITE_TAC[ARITH_RULE `n * g = n <=> n * g = n * 1`;
                EQ_MULT_LCANCEL] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Forms on Gamma_1(N): the series at width 1; powers of cusp forms; the     *)
(* matrix that corresponds to an element of Gamma_1(N) is a translation.     *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA1_QSUMS = prove
 (`!N k (f:complex->complex).
        modular_form k (congruence_subgroup_1 N) f
        ==> f holomorphic_on upper_halfplane /\
            (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
            bounded_at_infinity f /\
            laurent_qsums (&1)
              (laurent_embed complex_ring
                (\i:1->num. qcoefficient (&1) f (i one))) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT
   `(p /\ q /\ r) /\ (p /\ q /\ r ==> s) ==> p /\ q /\ r /\ s`) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_FORM_BOUNDED_AT_INFINITY) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULAR_FORM]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
                  [`(ring_mat2 (&1) (&1) (&0) (&1):mat2)`; `z:complex`]) THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION; SLASH_TPOW;
                    int_of_num_th];
    STRIP_TAC THEN MATCH_MP_TAC LAURENT_QSUMS_QCOEFF THEN
    ASM_REWRITE_TAC[REAL_LT_01]]);;

let VANISHING_AT_INFINITY_POW = prove
 (`!n (f:complex->complex).
        ~(n = 0) /\ (f --> Cx(&0)) at_im_posinfinity
        ==> ((\z. f z pow n) --> Cx(&0)) at_im_posinfinity`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[LIM_NULL_AT_IM_POSINFINITY; COMPLEX_NORM_POW] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min e (&1)`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm((f:complex->complex) z) pow 1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO_INV THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC];
    REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC]);;

let CUSP_FORM_POW = prove
 (`!k G (f:complex->complex) n.
        ~(n = 0) /\ cusp_form k G f
        ==> cusp_form (n * k) G (\z. f z pow n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUSP_FORM] THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP MODULAR_FORM_POW o
    MATCH_MP CUSP_FORM_IMP_MODULAR_FORM) THEN
  REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `B:mat2` THEN DISCH_TAC THEN REWRITE_TAC[SLASH_POW] THEN
  MATCH_MP_TAC VANISHING_AT_INFINITY_POW THEN ASM_REWRITE_TAC[ETA_AX] THEN
  UNDISCH_TAC `cusp_form k G (f:complex->complex)` THEN
  REWRITE_TAC[CUSP_FORM] THEN ASM_SIMP_TAC[]);;

let GAMMA1_DIAG_CONG = prove
 (`!N c e A'.
        A' IN congruence_subgroup_1 N /\ (&c * e == &1) (mod &N)
        ==> A' IN group_carrier modular_group /\
            (&N:int) divides
            (A'$1$1 - (ring_mat2 (&1) (e * A'$1$2) (&0) (&1))$1$1) /\
            (&N:int) divides
            (A'$1$2 - &c * (ring_mat2 (&1) (e * A'$1$2) (&0) (&1))$1$2) /\
            (&N:int) divides
            (&c * A'$2$1 - (ring_mat2 (&1) (e * A'$1$2) (&0) (&1))$2$1) /\
            (&N:int) divides
            (A'$2$2 - (ring_mat2 (&1) (e * A'$1$2) (&0) (&1))$2$2)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[FORALL_MAT2; IN_GAMMA1; IN_MODULAR_GROUP_MAT2;
              RING_MAT2_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`ma:int`; `mb:int`; `mc:int`; `md:int`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`&c:int`,`ce:int`) THEN SPEC_TAC(`&N:int`,`nn:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of a modular form of even weight on Gamma_1(N).             *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA1_CONJUGATE_EVEN = prove
 (`!N k (f:complex->complex) sg.
        ~(N = 0) /\ EVEN k /\ modular_form k (congruence_subgroup_1 N) f /\
        ring_automorphism complex_ring sg
        ==> ?f'. modular_form k (congruence_subgroup_1 N) f' /\
                 (cusp_form k (congruence_subgroup_1 N) f
                  ==> cusp_form k (congruence_subgroup_1 N) f') /\
                 !n. qcoefficient (&1) f' n = sg(qcoefficient (&1) f n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `sg:complex->complex`]
    COMPLEX_AUTOMORPHISM_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `modular_form k (principal_congruence_subgroup N)
      (f:complex->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form k (congruence_subgroup_1 N) (f:complex->complex)`
    THEN
    REWRITE_TAC[MODULAR_FORM_ALT] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MODULAR_FORM_MULT_SUBSET) THEN
    REWRITE_TAC[GAMMAN_SUBSET_GAMMA1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`;
                `sg:complex->complex`; `c:num`]
    MODULAR_FORM_CONJUGATE_EVEN) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f':complex->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "cusp") (LABEL_TAC "coef"))) THEN
  SUBGOAL_THEN
   `!j z. z IN upper_halfplane
          ==> modular_slash (&k) (ring_mat2 (&1) j (&0) (&1):mat2)
              (f:complex->complex) z = f z`
  (LABEL_TAC "ft") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `modular_form k (congruence_subgroup_1 N) (f:complex->complex)`
    THEN
    REWRITE_TAC[MODULAR_FORM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[CONGRUENCE_SUBGROUP_1_TRANSLATION];
    ALL_TAC] THEN
  (* The translates of f' by Gamma_1(N) have the coefficients of f'. *)
  SUBGOAL_THEN
   `!A' n. A' IN congruence_subgroup_1 N
           ==> qcoefficient (&N) (modular_slash (&k) A' (f':complex->complex))
               n =
               qcoefficient (&N) f' n`
  (LABEL_TAC "g1c") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:num`; `N:num`] INT_CONG_INVERSE_COPRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:int`) THEN
    MP_TAC(SPECL [`N:num`; `c:num`; `e:int`; `A':mat2`] GAMMA1_DIAG_CONG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "coef" (MP_TAC o SPECL
     [`(ring_mat2 (&1) (e * (A':mat2)$1$2) (&0) (&1):mat2)`; `A':mat2`;
      `n:num`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "coef"
    (MP_TAC o SPECL
     [`(ring_matrix_1 integer_ring:mat2)`; `(ring_matrix_1 integer_ring:mat2)`;
      `n:num`]) THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; MAT2_ID_DIAG_CONG; SLASH_ID] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* So f' is invariant under Gamma_1(N). *)
  SUBGOAL_THEN
   `!A z. A IN congruence_subgroup_1 N /\ z IN upper_halfplane
          ==> modular_slash (&k) A (f':complex->complex) z = f' z`
  (LABEL_TAC "inv") THENL
   [X_GEN_TAC `A':mat2` THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `A' IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM_MESON_TAC[GAMMA1_SUBSET_SL2Z; SUBSET]; ALL_TAC] THEN
    MATCH_MP_TAC LAURENT_QSUMS_FUN_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`&N:real`;
      `laurent_embed complex_ring
        (\i:1->num. qcoefficient (&N) (f':complex->complex) (i one))`] THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f':complex->complex`; `A':mat2`]
      MODULAR_FORM_SLASH_QSUMS) THEN
    MP_TAC(ISPECL
           [`N:num`; `k:num`; `f':complex->complex`;
            `(ring_matrix_1 integer_ring:mat2)`]
      MODULAR_FORM_SLASH_QSUMS) THEN
    ASM_REWRITE_TAC[MAT2_ID_IN_SL2Z; SLASH_ID] THEN
    STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\i:1->num. qcoefficient (&N) (f':complex->complex) (i one)) =
      (\i:1->num. qcoefficient (&N) (modular_slash (&k) A' f') (i one))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "g1c" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form k (congruence_subgroup_1 N) (f':complex->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `modular_form k (principal_congruence_subgroup N)
    (f':complex->complex)` THEN
    REWRITE_TAC[MODULAR_FORM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `cusp_form k (principal_congruence_subgroup N)
        (f:complex->complex)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `cusp_form k (congruence_subgroup_1 N) (f:complex->complex)`
      THEN
      REWRITE_TAC[CUSP_FORM_ALT] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] CUSP_FORM_MULT_SUBSET) THEN
      REWRITE_TAC[GAMMAN_SUBSET_GAMMA1];
      ALL_TAC] THEN
    REMOVE_THEN "cusp" MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CUSP_FORM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`]
      MODULAR_FORM_GAMMA1_QSUMS) THEN
    MP_TAC(ISPECL [`N:num`; `k:num`; `f':complex->complex`]
      MODULAR_FORM_GAMMA1_QSUMS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `N:num`]
      QCOEFF_NAT_MUL_WIDTH) THEN
    MP_TAC(ISPECL [`&1:real`; `f':complex->complex`; `N:num`]
      QCOEFF_NAT_MUL_WIDTH) THEN
    ASM_REWRITE_TAC[REAL_LT_01; REAL_MUL_RID] THEN
    DISCH_THEN(MP_TAC o SPEC `N * n:num`) THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPEC `N * n:num`) THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "coef"
    (MP_TAC o SPECL
     [`(ring_matrix_1 integer_ring:mat2)`; `(ring_matrix_1 integer_ring:mat2)`;
      `N * n:num`]) THEN
    REWRITE_TAC[MAT2_ID_IN_SL2Z; MAT2_ID_DIAG_CONG; SLASH_ID]]);;

(* ------------------------------------------------------------------------- *)
(* Odd weights. For N = 1, 2 the matrix -1 lies in Gamma_1(N) and a form of  *)
(* odd weight vanishes. For N >= 3 a form f of odd weight k is treated       *)
(* through f e and f^12, e a form of weight 3 with integral coefficients:    *)
(* the conjugate of f is the quotient of the conjugate of f e by e.          *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA1_ODD_ZERO = prove
 (`!N k (f:complex->complex).
        ~(N = 0) /\ ~(3 <= N) /\ ~(EVEN k) /\
            modular_form k (congruence_subgroup_1 N) f
        ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `mat2_neg (ring_matrix_1 integer_ring) IN
      congruence_subgroup_1 N` ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_MATRIX_1_MAT2; mat2_neg; IN_GAMMA1] THEN
    SUBGOAL_THEN `(&N:int) divides &2` MP_TAC THENL
     [REWRITE_TAC[GSYM num_divides] THEN
      SUBGOAL_THEN `N = 1 \/ N = 2` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
      SPEC_TAC(`&N:int`,`nn:int`) THEN CONV_TAC INTEGER_RULE];
    ALL_TAC] THEN
  UNDISCH_TAC `modular_form k (congruence_subgroup_1 N) (f:complex->complex)`
  THEN
  REWRITE_TAC[MODULAR_FORM] THEN
  DISCH_THEN(MP_TAC o SPECL
             [`mat2_neg (ring_matrix_1 integer_ring)`; `z:complex`] o
    CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[SLASH_NEG; SLASH_ID; COMPLEX_POW_NEG; COMPLEX_POW_ONE] THEN
  CONV_TAC COMPLEX_RING);;

(* A function with a nonzero q-coefficient is not identically zero.          *)

let QCOEFF_NONZERO_IMP_NONZERO = prove
 (`!h (f:complex->complex) n.
        &0 < h /\ ~(qcoefficient h f n = Cx(&0))
        ==> ?z. z IN upper_halfplane /\ ~(f z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MESON[] `(?z. z IN upper_halfplane /\ ~(f z = Cx(&0))) <=>
                       ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `f:complex->complex`; `\z:complex. Cx(&0)`]
    QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
  ASM_SIMP_TAC[QCOEFF_ZERO_FUNCTION]);;

(* Conjugate forms on Gamma_1(N) in terms of series at width 1.              *)

let GAMMA1_CONJUGATE_QSUMS = prove
 (`!N k sg (g:complex->complex) (g':complex->complex) s.
        modular_form k (congruence_subgroup_1 N) g /\
            modular_form k (congruence_subgroup_1 N) g' /\
        ring_homomorphism(complex_ring,complex_ring) sg /\
        (!n. qcoefficient (&1) g' n = sg(qcoefficient (&1) g n)) /\
        laurent_qsums (&1) s g
        ==> laurent_qsums (&1)
              (laurent_coeffmap (complex_ring,complex_ring) sg s) g'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `g:complex->complex`]
    MODULAR_FORM_GAMMA1_QSUMS) THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `g':complex->complex`]
    MODULAR_FORM_GAMMA1_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `s = laurent_embed complex_ring
         (\i:1->num. qcoefficient (&1) (g:complex->complex) (i one))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LAURENT_QSUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`&1:real`; `g:complex->complex`] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP LAURENT_COEFFMAP_EMBED_COMPLEX th]) THEN
  SUBGOAL_THEN
   `(\i:1->num. (sg:complex->complex)
                (qcoefficient (&1) (g:complex->complex) (i one))) =
    (\i:1->num. qcoefficient (&1) (g':complex->complex) (i one))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ASM_REWRITE_TAC[]]);;

let MODULAR_FORM_GAMMA1_CONJUGATE_ODD = prove
 (`!N k (f:complex->complex) sg.
        3 <= N /\ ~(EVEN k) /\ modular_form k (congruence_subgroup_1 N) f /\
        ring_automorphism complex_ring sg
        ==> ?f'. modular_form k (congruence_subgroup_1 N) f' /\
                 (cusp_form k (congruence_subgroup_1 N) f
                  ==> cusp_form k (congruence_subgroup_1 N) f') /\
                 !n. qcoefficient (&1) f' n = sg(qcoefficient (&1) f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP COMPLEX_RING_AUTOMORPHISM) THEN
  (* The form e of weight 3 and its series. *)
  MP_TAC(SPEC `N:num` GAMMA1_WEIGHT3_EISENSTEIN_ANCHOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`&1:real`; `e:complex->complex`; `1`]
    QCOEFF_NONZERO_IMP_NONZERO) THEN
  ASM_REWRITE_TAC[REAL_LT_01; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`N:num`; `3`; `e:complex->complex`]
    MODULAR_FORM_GAMMA1_QSUMS) THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `f:complex->complex`]
    MODULAR_FORM_GAMMA1_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sf = laurent_embed complex_ring
          (\i:1->num. qcoefficient (&1) (f:complex->complex) (i one))` THEN
  ABBREV_TAC
   `se = laurent_embed complex_ring
          (\i:1->num. qcoefficient (&1) (e:complex->complex) (i one))` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `laurent_coeffmap (complex_ring,complex_ring) sg se = se`
  ASSUME_TAC THENL
   [EXPAND_TAC "se" THEN MATCH_MP_TAC LAURENT_COEFFMAP_EMBED_INTEGRAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(se = ring_0(laurent_field complex_ring))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`&1:real`; `e:complex->complex`] LAURENT_QSUMS_ZERO) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The forms f e and f^12 of even weight and their conjugates. *)
  SUBGOAL_THEN
   `modular_form (k + 3) (congruence_subgroup_1 N)
       (\z. (f:complex->complex) z * e z) /\
    modular_form (12 * k) (congruence_subgroup_1 N)
        (\z. (f:complex->complex) z pow 12)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_FORM_PRODUCT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULAR_FORM_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `k + 3`; `\z. (f:complex->complex) z * (e:complex->complex) z`;
    `sg:complex->complex`] MODULAR_FORM_GAMMA1_CONJUGATE_EVEN) THEN
  MP_TAC(ISPECL
   [`N:num`; `12 * k`; `\z. (f:complex->complex) z pow 12`;
    `sg:complex->complex`] MODULAR_FORM_GAMMA1_CONJUGATE_EVEN) THEN
  ASM_REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "cw") ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `u':complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (K ALL_TAC) ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `laurent_qsums (&1) (ring_mul (laurent_field complex_ring) sf se)
                  (\z. (f:complex->complex) z * e z) /\
    laurent_qsums (&1) (ring_pow (laurent_field complex_ring) sf 12)
                  (\z. (f:complex->complex) z pow 12)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LAURENT_QSUMS_MUL; LAURENT_QSUMS_POW; REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `laurent_qsums (&1)
      (laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_mul (laurent_field complex_ring) sf se))
      (u':complex->complex) /\
    laurent_qsums (&1)
      (laurent_coeffmap (complex_ring,complex_ring) sg
        (ring_pow (laurent_field complex_ring) sf 12))
      (w':complex->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC GAMMA1_CONJUGATE_QSUMS THENL
     [MAP_EVERY EXISTS_TAC
       [`N:num`; `k + 3`; `\z. (f:complex->complex) z * e z`];
      MAP_EVERY EXISTS_TAC
       [`N:num`; `12 * k`; `\z. (f:complex->complex) z pow 12`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The quotient f' = u' / e, with f'^12 = w'. *)
  MP_TAC(ISPECL
   [`&1:real`; `sg:complex->complex`; `12`; `e:complex->complex`;
    `u':complex->complex`; `w':complex->complex`;
    `sf:((1->num)->complex)#((1->num)->complex)->bool`;
    `se:((1->num)->complex)#((1->num)->complex)->bool`]
   LAURENT_QSUMS_POW_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN ASM_SMT_TAC[laurent_qsums];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`12`; `u':complex->complex`; `w':complex->complex`;
    `e:complex->complex`] HOLOMORPHIC_QUOTIENT_OF_POW_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULAR_FORM_HOLOMORPHIC];
      ASM_SMT_TAC[MODULAR_FORM_HOLOMORPHIC];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f':complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_1 N`; `k:num`; `3`; `12`; `f':complex->complex`;
    `e:complex->complex`; `u':complex->complex`; `w':complex->complex`]
   MODULAR_FORM_QUOTIENT_OF_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GAMMA1_SUBSET_SL2Z; ARITH_EQ] THEN ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cf"))] THEN
  EXISTS_TAC `f':complex->complex` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN REMOVE_THEN "cf" MATCH_MP_TAC THEN
    REMOVE_THEN "cw" MATCH_MP_TAC THEN
    MATCH_MP_TAC CUSP_FORM_POW THEN ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  (* The coefficients. *)
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`N:num`; `k:num`; `f':complex->complex`]
    MODULAR_FORM_GAMMA1_QSUMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`; `sg:complex->complex`;
    `f:complex->complex`; `f':complex->complex`;
    `\z. (f:complex->complex) z * (e:complex->complex) z`;
    `u':complex->complex`;
    `e:complex->complex`; `e:complex->complex`;
    `sf:((1->num)->complex)#((1->num)->complex)->bool`;
    `laurent_embed complex_ring
      (\i:1->num. qcoefficient (&1) (f':complex->complex) (i one))`;
    `ring_mul (laurent_field complex_ring)
      (sf:((1->num)->complex)#((1->num)->complex)->bool) se`;
    `se:((1->num)->complex)#((1->num)->complex)->bool`]
   LAURENT_QSUMS_QUOTIENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  EXPAND_TAC "sf" THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP LAURENT_COEFFMAP_EMBED_COMPLEX th]) THEN
  DISCH_THEN(MP_TAC o AP_TERM `laurent_coeff complex_ring (&n)`) THEN
  REWRITE_TAC[LAURENT_COEFF_EMBED_COMPLEX; INT_POS; NUM_OF_INT_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The conjugate of a modular form on Gamma_1(N), any weight.                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORM_GAMMA1_CONJUGATE = prove
 (`!N k (f:complex->complex) sg.
     ~(N = 0) /\ modular_form k (congruence_subgroup_1 N) f /\
     ring_automorphism complex_ring sg
     ==> ?f'. modular_form k (congruence_subgroup_1 N) f' /\
              (cusp_form k (congruence_subgroup_1 N) f
               ==> cusp_form k (congruence_subgroup_1 N) f') /\
              !n. qcoefficient (&1) f' n = sg(qcoefficient (&1) f n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `EVEN k` THENL
   [MATCH_MP_TAC MODULAR_FORM_GAMMA1_CONJUGATE_EVEN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `3 <= N` THENL
   [MATCH_MP_TAC MODULAR_FORM_GAMMA1_CONJUGATE_ODD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`]
    MODULAR_FORM_GAMMA1_ODD_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) = (\n. Cx(&0))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`&1:real`; `f:complex->complex`; `\z:complex. Cx(&0)`]
      QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
    ASM_SIMP_TAC[QCOEFF_ZERO_FUNCTION; REAL_LT_01];
    REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[CONJUNCT1(CONJUNCT2
        (MATCH_MP COMPLEX_RING_AUTOMORPHISM th))])]);;

(* ------------------------------------------------------------------------- *)
(* Section 5. Bases with rational q-coefficients.                            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Spaces of functions that are the sums of their q-expansions: the kernel   *)
(* of a coefficient is a subspace; a finite set in echelon form (each        *)
(* element has coefficient 1 at its own index and 0 at the indices of the    *)
(* others) is independent; the coefficients of a function in such a basis.   *)
(* ------------------------------------------------------------------------- *)

let FSPACE_QCOEFF_KERNEL = prove
 (`!V n. fspace V /\ (!f. f IN V ==> qexp1 f)
         ==> fspace {g | g IN V /\ qcoefficient (&1) g n = Cx(&0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [fspace]) THEN
  REWRITE_TAC[fspace; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[QCOEFF_ZERO_FUNCTION; REAL_LT_01]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QCOEFF_QEXP1_LINEAR] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_LID];
    REPEAT STRIP_TAC THENL
     [ASM_MESON_TAC[];
      MP_TAC(ISPECL [`&1:real`; `g:complex->complex`; `f:complex->complex`]
        QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
      ASM_SIMP_TAC[]]]);;

let ECHELON_FINDEP = prove
 (`!B (nu:(complex->complex)->num).
        FINITE B /\ (!b. b IN B ==> qexp1 b) /\
        (!b b'. b IN B /\ b' IN B
                ==> qcoefficient (&1) b (nu b') =
                    if b = b' then Cx(&1) else Cx(&0))
        ==> findep B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "ech"))) THEN
  ASM_REWRITE_TAC[findep] THEN
  X_GEN_TAC `c:(complex->complex)->complex` THEN DISCH_TAC THEN
  X_GEN_TAC `b':complex->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\b:complex->complex. b`; `c:(complex->complex)->complex`;
    `B:(complex->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`&1:real`; `\z. vsum B (\b:complex->complex. c b * b z)`;
    `\z:complex. Cx(&0)`] QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[QCOEFF_ZERO_FUNCTION; REAL_LT_01] THEN
  DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o C AP_THM `(nu:(complex->complex)->num) b'`) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum B (\j:complex->complex. c j * qcoefficient (&1) j (nu b')) =
    (c:(complex->complex)->complex) b'`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `vsum B (\j:complex->complex.
                if j = b' then (c:(complex->complex)->complex) b'
                else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "ech" (MP_TAC o SPECL
       [`j:complex->complex`; `b':complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC]);;

let FBASIS_ECHELON_QCOEFF = prove
 (`!V B (nu:(complex->complex)->num) g.
        fbasis V B /\ (!f. f IN V ==> qexp1 f) /\
        (!b b'. b IN B /\ b' IN B
                ==> qcoefficient (&1) b (nu b') =
                    if b = b' then Cx(&1) else Cx(&0)) /\
        g IN V
        ==> !n. qcoefficient (&1) g n =
                vsum B
                    (\b. qcoefficient (&1) g (nu b) * qcoefficient (&1) b n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fbasis; findep] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (LABEL_TAC "span")))
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ech")
     ASSUME_TAC))) THEN
  USE_THEN "span" (MP_TAC o SPEC `g:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)->complex`) THEN
  SUBGOAL_THEN `!b. b IN B ==> qexp1 (b:complex->complex)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (g:complex->complex) =
    (\n. vsum B (\b:complex->complex. c b * qcoefficient (&1) b n))`
  (LABEL_TAC "gq") THENL
   [MP_TAC(ISPECL
     [`\b:complex->complex. b`; `c:(complex->complex)->complex`;
      `B:(complex->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b'. b' IN B
         ==> (c:(complex->complex)->complex) b' =
             qcoefficient (&1) (g:complex->complex) (nu b')`
  (LABEL_TAC "cq") THENL
   [X_GEN_TAC `b':complex->complex` THEN DISCH_TAC THEN
    USE_THEN "gq" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS
     `vsum B (\b:complex->complex.
                if b = b' then (c:(complex->complex)->complex) b'
                else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "ech" (MP_TAC o SPECL
       [`b:complex->complex`; `b':complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  USE_THEN "gq" (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `b:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "cq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* An element of a basis in echelon form whose conjugate lies in the space   *)
(* is its own conjugate: its coefficients are fixed.                         *)

let FBASIS_ECHELON_FIXED = prove
 (`!V B (nu:(complex->complex)->num) sg b0 n.
        fbasis V B /\ (!f. f IN V ==> qexp1 f) /\
        (!b b'. b IN B /\ b' IN B
                ==> qcoefficient (&1) b (nu b') =
                    if b = b' then Cx(&1) else Cx(&0)) /\
        ring_automorphism complex_ring sg /\ b0 IN B /\
        (?f'. f' IN V /\
         !n. qcoefficient (&1) f' n = sg(qcoefficient (&1) b0 n))
        ==> sg(qcoefficient (&1) b0 n) = qcoefficient (&1) b0 n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ech") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `f':complex->complex` STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP COMPLEX_RING_AUTOMORPHISM th in
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th')) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th')))) THEN
  MP_TAC(ISPECL
   [`V:(complex->complex)->bool`; `B:(complex->complex)->bool`;
    `nu:(complex->complex)->num`; `f':complex->complex`]
   FBASIS_ECHELON_QCOEFF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum B (\b:complex->complex.
              if b = b0 then qcoefficient (&1) (b0:complex->complex) n
              else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "ech" (MP_TAC o SPECL
     [`b0:complex->complex`; `b:complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `b0:complex->complex = b` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID];
      SUBGOAL_THEN `~(b:complex->complex = b0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

(* ------------------------------------------------------------------------- *)
(* Every finite dimensional space of functions that are the sums of their    *)
(* q-expansions has a basis in echelon form. Induction on the dimension: a   *)
(* nonzero element has a nonzero coefficient, the kernel of that coefficient *)
(* has smaller dimension, and its echelon basis is completed by one element  *)
(* with coefficient 1 there and 0 at the indices of the kernel's basis.      *)
(* ------------------------------------------------------------------------- *)

let FSPACE_ECHELON_BASIS = prove
 (`!d V. fspace V /\ (!f. f IN V ==> qexp1 f) /\
         (?B0. fbasis V B0 /\ CARD B0 <= d)
         ==> ?B (nu:(complex->complex)->num).
                fbasis V B /\
                !b b'. b IN B /\ b' IN B
                       ==> qcoefficient (&1) b (nu b') =
                           if b = b' then Cx(&1) else Cx(&0)`,
  INDUCT_TAC THEN X_GEN_TAC `V:(complex->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `B0:(complex->complex)->bool` STRIP_ASSUME_TAC))) THEN
  (SUBGOAL_THEN `FINITE(B0:(complex->complex)->bool)` ASSUME_TAC THENL
    [ASM_SMT_TAC[fbasis; findep]; ALL_TAC]) THEN
  (ASM_CASES_TAC `B0:(complex->complex)->bool = {}` THENL
    [MAP_EVERY EXISTS_TAC
      [`{}:(complex->complex)->bool`; `\f:complex->complex. 0`] THEN
     REWRITE_TAC[NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
     ALL_TAC]) THENL
   [ASM_MESON_TAC[CARD_EQ_0; LE]; ALL_TAC] THEN
  (* A nonzero element b0 of the basis and a nonzero coefficient of it. *)
  FIRST_X_ASSUM(X_CHOOSE_TAC `b0:complex->complex` o
    GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `B0 SUBSET V /\ findep(B0:(complex->complex)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[fbasis]; ALL_TAC] THEN
  SUBGOAL_THEN `(b0:complex->complex) IN V` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `?n0. ~(qcoefficient (&1) (b0:complex->complex) n0 = Cx(&0))`
   (X_CHOOSE_TAC `n0:num`) THENL
   [REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    MP_TAC(SPEC `b0:complex->complex` QCOEFF_ZERO_QEXP1) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `findep(B0:(complex->complex)->bool)` THEN
    REWRITE_TAC[findep] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\b:complex->complex. if b = b0 then Cx(&1) else Cx(&0)` o
     CONJUNCT2) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `vsum B0 (\b:complex->complex.
                   if b = b0 then (b0:complex->complex) z else vec 0)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
        ASM_SIMP_TAC[VSUM_DELTA]];
      DISCH_THEN(MP_TAC o SPEC `b0:complex->complex`) THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  (* The kernel W of the coefficient at n0 and a basis B1 of it. *)
  ABBREV_TAC
   `W = {g:complex->complex | g IN V /\ qcoefficient (&1) g n0 = Cx(&0)}` THEN
  SUBGOAL_THEN
   `fspace(W:(complex->complex)->bool) /\ W SUBSET V /\
    (!g. g IN W ==> qexp1 g) /\
    (!g. g IN W ==> g IN V /\ qcoefficient (&1) g n0 = Cx(&0)) /\
    (!g. g IN V /\ qcoefficient (&1) g n0 = Cx(&0) ==> g IN W)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    ASM_SIMP_TAC[FSPACE_QCOEFF_KERNEL; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`CARD(B0:(complex->complex)->bool)`; `W:(complex->complex)->bool`]
   FSPACE_FDIMLE_FINITE_DIM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FDIMLE_SUBSET THEN
    EXISTS_TAC `V:(complex->complex)->bool` THEN ASM_SIMP_TAC[FBASIS_FDIMLE];
    ALL_TAC] THEN
  REWRITE_TAC[fspace_finite_dim] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:(complex->complex)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `CARD(B1:(complex->complex)->bool) <= d` ASSUME_TAC THENL
   [SUBGOAL_THEN `B1 SUBSET W /\ findep(B1:(complex->complex)->bool)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[fbasis]; ALL_TAC] THEN
    SUBGOAL_THEN `~((b0:complex->complex) IN B1)` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`CARD(B0:(complex->complex)->bool)`; `V:(complex->complex)->bool`;
      `(b0:complex->complex) INSERT B1`]
     FINDEP_CARD_LE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FBASIS_FDIMLE; INSERT_SUBSET] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
      MATCH_MP_TAC FINDEP_INSERT_OUTSIDE_SPAN THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)->complex`) THEN
      MP_TAC(ISPECL
       [`\b:complex->complex. b`; `c:(complex->complex)->complex`;
        `B1:(complex->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`&1:real`; `b0:complex->complex`;
        `\z. vsum B1 (\b:complex->complex. c b * b z)`]
        QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      DISCH_THEN(MP_TAC o C AP_THM `n0:num`) THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `vsum B1 (\j:complex->complex. c j * qcoefficient (&1) j n0) = Cx(&0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        X_GEN_TAC `j:complex->complex` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_VEC_0] THEN
        SUBGOAL_THEN `qcoefficient (&1) (j:complex->complex) n0 = Cx(&0)`
         (fun th -> REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
        ASM_SMT_TAC[SUBSET];
        ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* The echelon basis of the kernel. *)
  FIRST_X_ASSUM(MP_TAC o SPEC `W:(complex->complex)->bool`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `B1:(complex->complex)->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B':(complex->complex)->bool`
   (X_CHOOSE_THEN `nu':(complex->complex)->num`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ech'")))) THEN
  SUBGOAL_THEN
   `B' SUBSET W /\ FINITE(B':(complex->complex)->bool) /\
    (!g. g IN W
         ==> ?c. !z. z IN upper_halfplane ==> g z = vsum B' (\b. c b * b z))`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "spanW"))) THENL
   [ASM_SMT_TAC[fbasis; findep]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN B'
        ==> b IN V /\ qexp1 b /\ qcoefficient (&1) b n0 = Cx(&0)`
  (LABEL_TAC "B'W") THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  (* The new element: b0 / a0 minus its components along the kernel. *)
  ABBREV_TAC `a0 = qcoefficient (&1) (b0:complex->complex) n0` THEN
  ABBREV_TAC
   `s = \z. vsum B' (\b:complex->complex.
                       qcoefficient (&1) (b0:complex->complex) (nu' b) * b z)`
                       THEN
  SUBGOAL_THEN `(s:complex->complex) IN W` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC FSPACE_VSUM_SET THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:complex->complex) IN V /\ qexp1 s /\ qcoefficient (&1) s n0 = Cx(&0)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b':complex->complex.
        b' IN B'
        ==> qcoefficient (&1) (s:complex->complex) (nu' b') =
            qcoefficient (&1) (b0:complex->complex) (nu' b')`
  ASSUME_TAC THENL
   [X_GEN_TAC `b':complex->complex` THEN DISCH_TAC THEN EXPAND_TAC "s" THEN
    MP_TAC(ISPECL
     [`\b:complex->complex. b`;
      `\b:complex->complex. qcoefficient (&1) (b0:complex->complex) (nu' b)`;
      `B':(complex->complex)->bool`] QCOEFF_VSUM_QEXP1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `vsum B' (\j:complex->complex.
                 if j =
                     b' then qcoefficient (&1) (b0:complex->complex) (nu' b')
                 else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:complex->complex` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "ech'" (MP_TAC o SPECL
       [`j:complex->complex`; `b':complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    ALL_TAC] THEN
  ABBREV_TAC
   `c1 = \z. inv a0 * (b0:complex->complex) z +
             --(inv a0) * (s:complex->complex) z` THEN
  SUBGOAL_THEN
   `(c1:complex->complex) IN V /\ qcoefficient (&1) c1 n0 = Cx(&1) /\
    (!b':complex->complex.
        b' IN B' ==> qcoefficient (&1) c1 (nu' b') = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c1" THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. inv a0 * (b0:complex->complex) z +
                       --(inv a0) * (s:complex->complex) z) =
      (\n. inv a0 * qcoefficient (&1) b0 n +
       --(inv a0) * qcoefficient (&1) s n)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFF_QEXP1_LINEAR THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FSPACE_LINEAR THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID] THEN
      MATCH_MP_TAC COMPLEX_MUL_LINV THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((c1:complex->complex) IN B')` ASSUME_TAC THENL
   [ASM_SMT_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_RULE `~(1 = 0)`];
    ALL_TAC] THEN
  (* The basis c1 INSERT B' and its indices. *)
  MAP_EVERY EXISTS_TAC
   [`(c1:complex->complex) INSERT B'`;
    `\f:complex->complex.
        if f = c1 then n0 else (nu':(complex->complex)->num) f`] THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC) THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(b':complex->complex = c1) /\ ~(c1 = b')`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `~(b:complex->complex = c1) /\ ~(c1 = b)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      SUBGOAL_THEN `~(b':complex->complex = c1)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(LABEL_TAC "ech")] THEN
  REWRITE_TAC[fbasis] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; SUBSET] THEN ASM_SMT_TAC[];
    MATCH_MP_TAC ECHELON_FINDEP THEN
    EXISTS_TAC
     `\f:complex->complex.
         if f = c1 then n0 else (nu':(complex->complex)->num) f` THEN
    ASM_REWRITE_TAC[FINITE_INSERT] THEN
    REWRITE_TAC[IN_INSERT] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* The basis spans. *)
  X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\z. Cx(&1) * (g:complex->complex) z +
         --(qcoefficient (&1) g n0) * (c1:complex->complex) z) IN W`
  MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FSPACE_LINEAR; QCOEFF_QEXP1_LINEAR] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    USE_THEN "spanW" (fun sp -> MP_TAC(MATCH_MP sp th))) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:(complex->complex)->complex`) THEN
  EXISTS_TAC
   `\b:complex->complex.
       if b = c1 then qcoefficient (&1) (g:complex->complex) n0 else c b` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum B' (\b:complex->complex.
               (if b = c1 then qcoefficient (&1) (g:complex->complex) n0
                else c b) * b z) =
    vsum B' (\b. c b * b z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* A finite dimensional space of functions with q-expansions that holds the  *)
(* conjugates of its elements under all automorphisms of the complex field   *)
(* has a basis with rational q-coefficients.                                 *)
(* ------------------------------------------------------------------------- *)

let FSPACE_RATIONAL_BASIS_OF_CONJUGATES = prove
 (`!V. fspace V /\ fspace_finite_dim V /\
      (!f. f IN V
           ==> f holomorphic_on upper_halfplane /\ bounded_at_infinity f /\
               !z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\
      (!sg f. ring_automorphism complex_ring sg /\ f IN V
              ==> ?f'. f' IN V /\
                       !n. qcoefficient (&1) f' n = sg(qcoefficient (&1) f n))
      ==> ?B. fbasis V B /\
              !f n. f IN B ==> ?r. rational r /\ qcoefficient (&1) f n = Cx r`,
  GEN_TAC THEN REWRITE_TAC[fspace_finite_dim] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `B0:(complex->complex)->bool` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "cj")))) THEN
  SUBGOAL_THEN `!f. f IN V ==> qexp1 (f:complex->complex)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[qexp1] THEN MATCH_MP_TAC QCOEFF THEN
    REWRITE_TAC[REAL_LT_01] THEN
    REMOVE_THEN "ex" (MP_TAC o SPEC `f:complex->complex`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`CARD(B0:(complex->complex)->bool)`; `V:(complex->complex)->bool`]
   FSPACE_ECHELON_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `B0:(complex->complex)->bool` THEN
    ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool`
   (X_CHOOSE_THEN `nu:(complex->complex)->num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `B:(complex->complex)->bool` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `n:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC G0R_PRIME_SUBFIELD THEN
  MATCH_MP_TAC SUBFIELD_COMPLEX_FIXED_BY_AUTOMORPHISMS THEN
  SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; FIELD_COMPLEX_RING] THEN
  X_GEN_TAC `sg:complex->complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC FBASIS_ECHELON_FIXED THEN
  MAP_EVERY EXISTS_TAC
   [`V:(complex->complex)->bool`; `B:(complex->complex)->bool`;
    `nu:(complex->complex)->num`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "cj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[fbasis; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The modular forms and the cusp forms of weight k on Gamma_1(N) have bases *)
(* with rational coefficients at the cusp infinity: both spaces are finite   *)
(* dimensional and closed under the conjugation by automorphisms of the      *)
(* complex field.                                                            *)
(* ------------------------------------------------------------------------- *)

let MF_GAMMA1_BASIS_QCOEFF_RATIONAL = prove
 (`!N k. ~(N = 0)
        ==> ?B. fbasis {f | modular_form k (congruence_subgroup_1 N) f} B /\
                (!f n. f IN B
                 ==> ?r. rational r /\ qcoefficient (&1) f n = Cx r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FSPACE_RATIONAL_BASIS_OF_CONJUGATES THEN
  ASM_SIMP_TAC[FSPACE_MODULAR_FORM; GAMMA1_SUBSET_SL2Z;
               GAMMA1_MODULAR_FORMS_FINITE_DIM; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FORM_GAMMA1_QSUMS) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`sg:complex->complex`; `f:complex->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`;
                  `sg:complex->complex`] MODULAR_FORM_GAMMA1_CONJUGATE) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

let GAMMA1_CUSP_BASIS_QCOEFF_RATIONAL_EVEN = prove
 (`!N k. ~(N = 0) /\ EVEN k
        ==> ?B. fbasis {f | cusp_form k (congruence_subgroup_1 N) f} B /\
                (!f n. f IN B
                 ==> ?r. rational r /\ qcoefficient (&1) f n = Cx r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FSPACE_RATIONAL_BASIS_OF_CONJUGATES THEN
  ASM_SIMP_TAC[FSPACE_CUSP_FORM; GAMMA1_SUBSET_SL2Z;
               GAMMA1_CUSP_FORMS_FINITE_DIM; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN
    DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FORM_GAMMA1_QSUMS o
      MATCH_MP CUSP_FORM_IMP_MODULAR_FORM) THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`sg:complex->complex`; `f:complex->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`;
                  `sg:complex->complex`] MODULAR_FORM_GAMMA1_CONJUGATE) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

the_interface := level_n_conjugate_saved_interface;;
type_invention_error := level_n_conjugate_saved_tie;;
