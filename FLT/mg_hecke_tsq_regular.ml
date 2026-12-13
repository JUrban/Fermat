(* ========================================================================= *)
(* The Hecke operator T_p T_p - (p + 1)^2 on the cusp forms of weight 2 on   *)
(* Gamma_0(N), p a prime not dividing N: it is injective, its image in the   *)
(* Hecke algebra of the cusp forms is a regular element, and that element    *)
(* divides a nonzero integer.                                                *)
(*                                                                           *)
(*  - No cusp form f other than zero has T_p T_p f = (p + 1)^2 f on the      *)
(*    upper half plane (HECKE_PRIME_SQUARE_EIGEN_ZERO_GAMMA0): g = T_p f +   *)
(*    (p + 1) f would be an eigenform of T_p with the eigenvalue p + 1, and  *)
(*    an eigenvalue of T_p on a cusp form other than zero has norm less than *)
(*    p + 1 (HECKE_PRIME_EIGENVALUE_NORM_LT_GAMMA0); so g = 0, f has the     *)
(*    eigenvalue -(p + 1), and f = 0 by the same bound.                      *)
(*  - Hence the image a of X_p X_p - (p + 1)^2 in gamma0_hecke_algebra N {}  *)
(*    is not a zero divisor (GAMMA0_HECKE_ALGEBRA_T_SQ_SUB_REGULAR): if      *)
(*    a x = 0 then a kills every cusp form x f, so x f = 0 on the upper half *)
(*    plane and x = 0.                                                       *)
(*  - A regular element of a ring that is integral over the integers has a   *)
(*    multiple that is a nonzero integer                                     *)
(*    (RING_REGULAR_INTEGRAL_DIVIDES_INTEGER; RING_REGULAR_INTEGRAL_DIVIDES  *)
(*    for any ring homomorphism from a ring that is not trivial): in a monic *)
(*    relation a^n + c_(n-1) a^(n-1) + .. + c_0 = 0 either c_0 is not zero,  *)
(*    and -c_0 is a multiple of a, or a can be cancelled.                    *)
(*  - The Hecke algebra is finitely generated as a module over the integers, *)
(*    so there are an integer c other than zero and q in hecke_alg with      *)
(*    gamma0_hecke_proj N (q (X_p X_p - (p + 1)^2) - c) = 0                  *)
(*    (GAMMA0_HECKE_PROJ_T_SQ_SUB_DIVIDES_INTEGER).                          *)
(*                                                                           *)
(* No new definitions. Numeral priority: num, pinned after the needs; the    *)
(* interface is restored at the end.                                         *)
(* ========================================================================= *)

let mg_hecke_tsq_regular_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_period_lattice_hecke.ml";;
type_invention_error := false;;
needs "FLT/mf_eigenbound.ml";;
type_invention_error := false;;
needs "FLT/mf_heckeduality.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/modcurve_eisannihil.ml";;
type_invention_error := false;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
needs "FLT/eigenchar.ml";;

let mg_hecke_tsq_regular_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A regular element that is integral over a ring r that is not trivial has  *)
(* a multiple in the image of r that comes from a nonzero element.           *)
(* Induction on the degree of a monic relation: if its constant coefficient  *)
(* c 0 is zero, the relation is a times a monic relation of smaller degree,  *)
(* which vanishes since a is regular; if not, a times the rest is the image  *)
(* of -(c 0). (For a trivial ring r the ring r' is trivial too and r has no  *)
(* nonzero element.)                                                         *)
(* ------------------------------------------------------------------------- *)

let RING_REGULAR_INTEGRAL_DIVIDES = prove
 (`!(r:A ring) (r':B ring) (h:A->B) a.
        ring_homomorphism(r,r') h /\ ~(trivial_ring r) /\
        ring_regular r' a /\ integral_element (r,r') h a
        ==> ?c q. c IN ring_carrier r /\ ~(c = ring_0 r) /\
                  q IN ring_carrier r' /\ ring_mul r' q a = h c`,
  let lemma = prove
   (`!(r:B ring) (f:num->B) n.
        f 0 IN ring_carrier r
        ==> ring_sum r {i | i < SUC n} f =
            ring_add r (f 0) (ring_sum r {i | i < n} (\i. f(SUC i)))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `SUC n = 1 + n`] THEN
    REWRITE_TAC[RING_SUM_NUMSEG_LT_ADD] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ONE; RING_SUM_CLAUSES_NUMSEG_LT] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_REGULAR_IN_CARRIER) THEN
  MP_TAC(ISPECL [`r:A ring`; `r':B ring`; `h:A->B`; `a:B`]
    INTEGRAL_ELEMENT_RELATION) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  INDUCT_TAC THEN X_GEN_TAC `c:num->A` THENL
   [DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[ring_pow; CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT] THEN
    SIMP_TAC[RING_ADD_RZERO; RING_1] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`ring_1 r:A`; `ring_0 r':B`] THEN
    ASM_SIMP_TAC[RING_1; RING_0; RING_MUL_LZERO] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[TRIVIAL_RING_10]; ALL_TAC] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "car") MP_TAC) THEN
  SUBGOAL_THEN `!i. i < SUC n ==> (h:A->B) (c i) IN ring_carrier r'`
  (LABEL_TAC "hc") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c:num->A) 0 IN ring_carrier r /\ (h:A->B) (c 0) IN ring_carrier r'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "car" MATCH_MP_TAC; USE_THEN "hc" MATCH_MP_TAC] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `s = ring_sum r' {i | i < n}
          (\i. ring_mul r' ((h:A->B) (c (SUC i))) (ring_pow r' a i))` THEN
  SUBGOAL_THEN `(s:B) IN ring_carrier r'` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum r' {i | i < SUC n}
      (\i. ring_mul r' ((h:A->B) (c i)) (ring_pow r' a i)) =
    ring_add r' (h (c 0)) (ring_mul r' a s)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) lemma o lhand o snd) THEN
    REWRITE_TAC[ring_pow] THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "s" THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      ASM_SIMP_TAC[RING_POW] THEN USE_THEN "hc" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[LT_SUC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r x (ring_mul r a u) = ring_mul r a (ring_mul r x (u:B))`) THEN
    ASM_SIMP_TAC[RING_POW] THEN USE_THEN "hc" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LT_SUC];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_add r' (ring_pow r' a n) (s:B)` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier r'` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_ADD; RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add r' (ring_pow r' a (SUC n))
      (ring_add r' ((h:A->B) (c 0)) (ring_mul r' a s)) =
    ring_add r' (h (c 0)) (ring_mul r' a w)`
  SUBST1_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add r (ring_mul r a u) (ring_add r x (ring_mul r a s)) =
      ring_add r x (ring_mul r a (ring_add r u (s:B)))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_CASES_TAC `(c:num->A) 0 = ring_0 r` THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL] THEN
    MP_TAC(ISPECL [`r':B ring`; `a:B`; `w:B`] RING_REGULAR_MUL_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\i. (c:num->A) (SUC i)`) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "car" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[LT_SUC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ADD_EQ_0; RING_MUL] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`ring_neg r ((c:num->A) 0)`; `w:B`] THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
  MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The same over the integers. A regular element of a ring that is           *)
(* integral over the integers has a multiple that is a nonzero integer.      *)
(* ------------------------------------------------------------------------- *)

let RING_REGULAR_INTEGRAL_DIVIDES_INTEGER = prove
 (`!(r:A ring) (a:A).
        ring_regular r a /\
        integral_element (integer_ring,r) (ring_of_int r) a
        ==> ?(c:int) (q:A).
               ~(c = &0) /\ q IN ring_carrier r /\
               ring_mul r q a = ring_of_int r c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `r:A ring`; `ring_of_int (r:A ring)`; `a:A`]
    RING_REGULAR_INTEGRAL_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; TRIVIAL_RING_10;
                  INTEGER_RING; IN_UNIV; INT_OF_NUM_EQ; ARITH_EQ] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* No cusp form of weight 2 on Gamma_0(N) other than zero is killed by       *)
(* T_p T_p - (p + 1)^2, p a prime not dividing N.                            *)
(* ------------------------------------------------------------------------- *)

let HECKE_PRIME_SQUARE_EIGEN_ZERO_GAMMA0 = prove
 (`!(N:num) (p:num) (f:complex->complex).
     ~(N = 0) /\ prime p /\ ~(p divides N) /\
     cusp_form 2 (congruence_subgroup_0 N) f /\
     (!z. z IN upper_halfplane
          ==> hecke p 2 (hecke p 2 f) z = Cx(&((p + 1) EXP 2)) * f z)
     ==> !z. z IN upper_halfplane ==> f z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(p = 0) /\ coprime(p,N)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (hecke p 2 f)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gf = \z. Cx(&1) * hecke p 2 f z + Cx(&p + &1) * f z` THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) gf` ASSUME_TAC THENL
   [EXPAND_TAC "gf" THEN MATCH_MP_TAC CUSP_FORM_GAMMA0_LINEAR THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> hecke p 2 gf z = Cx(&p + &1) * gf z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN EXPAND_TAC "gf" THEN
    REWRITE_TAC[MATCH_MP HECKE_LINEAR (ASSUME `~(p = 0)`); ETA_AX] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM REAL_OF_NUM_ADD; CX_POW;
                CX_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN upper_halfplane
      ==> gf z = Cx(&0)` (LABEL_TAC "gz") THENL
   [MP_TAC(SPECL [`N:num`; `p:num`; `gf:complex->complex`; `Cx(&p + &1)`]
      HECKE_PRIME_EIGENVALUE_NORM_LT_GAMMA0) THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC(TAUT `~q ==> (~p ==> q) ==> p`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `f:complex->complex`; `--Cx(&p + &1)`]
    HECKE_PRIME_EIGENVALUE_NORM_LT_GAMMA0) THEN
  ASM_REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX] THEN
  MATCH_MP_TAC(TAUT `r /\ ~q ==> (~p /\ r ==> q) ==> p`) THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "gz" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "gf" THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The image of the variable X_l under gamma0_hecke_proj N, and the          *)
(* natural numbers of the Hecke algebra.                                     *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_PROJ_HECKE_GEN = prove
 (`!N l. prime l
         ==> gamma0_hecke_proj N (hecke_gen l) = gamma0_hecke_proj_gen N l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_hecke_proj; hecke_gen] THEN
  MATCH_MP_TAC POLY_EXTEND_VAR THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  REWRITE_TAC[gamma0_hecke_proj_gen] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_U;
    MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T] THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY]);;

let GAMMA0_HECKE_ALGEBRA_OF_NUM = prove
 (`!N sp n. ring_of_num (gamma0_hecke_algebra N sp) n =
            heckerest N (\f z. Cx(&n) * f z)`,
  REWRITE_TAC[GAMMA0_HECKE_ALGEBRA_GENERATED; RING_OF_NUM_SUBRING_GENERATED;
              GAMMA0_HECKE_RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* The image of X_p X_p - (p + 1)^2 in the Hecke algebra of the cusp forms   *)
(* is a regular element. On a cusp form u it is T_p T_p u - (p + 1)^2 u on   *)
(* the upper half plane; if a x = 0 in the algebra, then a kills the cusp    *)
(* form x f for every f, so x f is zero on the upper half plane, and x = 0.  *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_T_SQ_SUB_REGULAR = prove
 (`!(N:num) (p:num).
     ~(N = 0) /\ prime p /\ ~(p divides N)
     ==> ring_regular (gamma0_hecke_algebra N {})
          (gamma0_hecke_proj N
            (ring_sub hecke_alg
              (ring_mul hecke_alg (hecke_gen p) (hecke_gen p))
              (ring_of_num hecke_alg ((p + 1) EXP 2))))`,
  let tsq = prove
   (`!N p (u:complex->complex) z.
        ~(N = 0) /\ prime p /\ ~(p divides N) /\
        cusp_form 2 (congruence_subgroup_0 N) u /\ z IN upper_halfplane
        ==> gamma0_hecke_proj N
             (ring_sub hecke_alg
               (ring_mul hecke_alg (hecke_gen p) (hecke_gen p))
               (ring_of_num hecke_alg ((p + 1) EXP 2))) u z =
            hecke p 2 (hecke p 2 u) z - Cx(&((p + 1) EXP 2)) * u z`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `hecke_gen p IN ring_carrier hecke_alg` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    ASSUME_TAC(SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                   RING_MUL; RING_OF_NUM]) THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_PROJ_HECKE_GEN] THEN
    ASM_REWRITE_TAC[gamma0_hecke_proj_gen] THEN
    REWRITE_TAC[ring_sub; GAMMA0_HECKE_ALGEBRA_CLAUSES;
                GAMMA0_HECKE_ALGEBRA_OF_NUM] THEN
    SUBGOAL_THEN
     `cusp_form 2 (congruence_subgroup_0 N) (heckerest N (hecke p 2) u)`
     ASSUME_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_CUSP THEN
      EXISTS_TAC `{}:num->bool` THEN MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_T THEN
      ASM_REWRITE_TAC[NOT_IN_EMPTY];
      ALL_TAC] THEN
    ASM_SIMP_TAC[HECKEREST_UHP] THEN
    SUBGOAL_THEN
     `hecke p 2 (heckerest N (hecke p 2) u) z = hecke p 2 (hecke p 2 u) z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HECKE_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HECKEREST_UHP THEN ASM_REWRITE_TAC[];
      CONV_TAC COMPLEX_RING]) in
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `a = gamma0_hecke_proj N
         (ring_sub hecke_alg
           (ring_mul hecke_alg (hecke_gen p) (hecke_gen p))
           (ring_of_num hecke_alg ((p + 1) EXP 2)))` THEN
  SUBGOAL_THEN `a IN ring_carrier(gamma0_hecke_algebra N {})` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `hecke_alg` THEN
    REWRITE_TAC[GAMMA0_HECKE_PROJ_HOMOMORPHISM] THEN
    MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_OF_NUM] THEN
    MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_regular; ring_zerodivisor; NOT_EXISTS_THM] THEN
  X_GEN_TAC `x:(complex->complex)->complex->complex` THEN
  REWRITE_TAC[TAUT `~(p /\ ~q /\ r) <=> p /\ r ==> q`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ax")) THEN
  MP_TAC(SPECL [`N:num`; `{}:num->bool`;
                `x:(complex->complex)->complex->complex`]
    GAMMA0_HECKE_ALGEBRA_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 N)
       ((x:(complex->complex)->complex->complex) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_CUSP THEN
    EXISTS_TAC `{}:num->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `p:num`;
                `(x:(complex->complex)->complex->complex) f`]
    HECKE_PRIME_SQUARE_EIGEN_ZERO_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `p:num`;
                `(x:(complex->complex)->complex->complex) f`; `w:complex`]
    tsq) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ax" (fun th -> REWRITE_TAC[REWRITE_RULE
    [GAMMA0_HECKE_ALGEBRA_CLAUSES; FUN_EQ_THM] th]) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The integer c and the polynomial q. The Hecke algebra of the cusp forms   *)
(* is finitely generated as a module over the integers, so its regular       *)
(* element a of the last theorem is integral and has a multiple q' a = c     *)
(* with c a nonzero integer; q' is the image of some q in hecke_alg, and     *)
(* gamma0_hecke_proj N is a ring homomorphism.                               *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_PROJ_T_SQ_SUB_DIVIDES_INTEGER = prove
 (`!(N:num) (p:num).
     ~(N = 0) /\ prime p /\ ~(p divides N)
     ==> ?(c:int) q.
            ~(c = &0) /\ q IN ring_carrier hecke_alg /\
            gamma0_hecke_proj N
             (ring_sub hecke_alg
               (ring_mul hecke_alg q
                 (ring_sub hecke_alg
                   (ring_mul hecke_alg (hecke_gen p) (hecke_gen p))
                   (ring_of_num hecke_alg ((p + 1) EXP 2))))
               (ring_of_int hecke_alg c)) =
            ring_0 (gamma0_hecke_algebra N {})`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `t0 = ring_sub hecke_alg
          (ring_mul hecke_alg (hecke_gen p) (hecke_gen p))
          (ring_of_num hecke_alg ((p + 1) EXP 2))` THEN
  SUBGOAL_THEN `t0 IN ring_carrier hecke_alg` ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN MATCH_MP_TAC RING_SUB THEN
    REWRITE_TAC[RING_OF_NUM] THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[hecke_gen; hecke_alg; POLY_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  ASSUME_TAC(SPEC `N:num` GAMMA0_HECKE_PROJ_HOMOMORPHISM) THEN
  MP_TAC(SPECL [`N:num`; `p:num`] GAMMA0_HECKE_ALGEBRA_T_SQ_SUB_REGULAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`gamma0_hecke_algebra N {}`; `gamma0_hecke_proj N t0`]
    RING_REGULAR_INTEGRAL_DIVIDES_INTEGER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC INTEGRAL_ELEMENT_FINITELY_GENERATED_INTEGER_MODULE THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GAMMA0_HECKE_ALGEBRA_FINITELY_GENERATED THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_REGULAR_IN_CARRIER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int` (X_CHOOSE_THEN
    `q':(complex->complex)->complex->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`N:num`; `q':(complex->complex)->complex->complex`]
    GAMMA0_HECKE_PROJ_SURJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(num->num)->int` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`c:int`; `q:(num->num)->int`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th;
                 RING_MUL; RING_OF_INT; RING_SUB_REFL]));;

the_interface := mg_hecke_tsq_regular_saved_interface;;
type_invention_error := mg_hecke_tsq_regular_saved_tie;;
