(* ========================================================================= *)
(* Newform notions.                                                          *)
(*                                                                           *)
(* HECKEREL_AGREE_COPRIME, NORMNEW_GAMMA0_NORMALIZED_EIGENFORM,              *)
(* gamma0_is_newform, GAMMA0_NORMALIZED_EIGENFORM_AGREE and                  *)
(* GAMMA0_IS_NEWFORM_IFF_NORMNEW (the bridge to the library's normnew). Then *)
(* the other definitions and lemmas: gamma0_good_eigensystem_at,             *)
(* gamma0_is_newform_at, gamma0_newform_bad_prime_coeff,                     *)
(* frey_modular_rep_of_new_level_le, frey_congruence_enlargement;            *)
(* GAMMA0_GOOD_EIGENSYSTEM_AT_REFL, GAMMA0_IS_NEWFORM_GOOD_EIGENSYSTEM,      *)
(* GAMMA0_IS_NEWFORM_NORMALIZED_EIGENFORM, GAMMA0_IS_NEWFORM_NONZERO,        *)
(* GAMMA0_IS_NEWFORM_IS_NEWFORM_AT. Two tactic quotations of                 *)
(* HECKEREL_AGREE_COPRIME are typed ((p:num) divides N) so that its proof    *)
(* also runs under the int and real priorities.                              *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 9 theorems of this file are kept.    *)

needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/transcendentals.ml";;
needs "FLT/ecnotions.ml";;
needs "FLT/mfnotions.ml";;
needs "FLT/mf_newform_transport.ml";;

let HECKEREL_AGREE_COPRIME = prove
 (`!N k chi chi' a b.
        heckerel chi k a /\ heckerel chi' k b /\
        a 1 = Cx(&1) /\ b 1 = Cx(&1) /\
        (!p. prime p /\ ~(p divides N) ==> chi p = chi' p /\ a p = b p)
        ==> !n. ~(n = 0) /\ coprime(n,N) ==> a n = b n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[heckerel] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. 1 < n ==> coprime(n,N) ==> (a:num->complex) n = b n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INDUCT_COPRIME THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `coprime(m:num,N) /\ coprime(n,N)` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `coprime(m * n:num,N)` THEN CONV_TAC NUMBER_RULE;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[EXP] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((p:num) divides N)` ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(p EXP r,N)` THEN
      ASM_SIMP_TAC[COPRIME_LEXP; PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s. (a:num->complex) (p EXP s) = b (p EXP s) /\
          a (p EXP (s + 1)) = b (p EXP (s + 1))`
    (fun th -> REWRITE_TAC[th]) THEN
    INDUCT_TAC THENL
     [REWRITE_TAC[EXP; ADD_CLAUSES; EXP_1] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    REWRITE_TAC[ADD1] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`p:num`; `s + 1`] (ASSUME
     `!p r. prime p /\ 1 <= r
            ==> (a:num->complex) (p EXP (r + 1)) =
                a p * a (p EXP r) -
                (chi:num->complex) p * Cx (&p) pow (k - 1) *
                a (p EXP (r - 1))`)) THEN
    MP_TAC(SPECL [`p:num`; `s + 1`] (ASSUME
     `!p r. prime p /\ 1 <= r
            ==> (b:num->complex) (p EXP (r + 1)) =
                b p * b (p EXP r) -
                (chi':num->complex) p * Cx (&p) pow (k - 1) *
                b (p EXP (r - 1))`)) THEN
    REWRITE_TAC[ARITH_RULE `1 <= s + 1 /\ (s + 1) - 1 = s`;
                ASSUME `prime p`] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(SPEC `p:num` (ASSUME
     `!p. prime p /\ ~(p divides N)
          ==> (chi:num->complex) p = chi' p /\ (a:num->complex) p = b p`)) THEN
    REWRITE_TAC[ASSUME `prime p`; ASSUME `~((p:num) divides N)`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_CASES_TAC `n = 1` THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `1 < n` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_MESON_TAC[]]);;

let NORMNEW_GAMMA0_NORMALIZED_EIGENFORM = prove
 (`!N k f. ~(N = 0) /\ 1 <= k /\ normnew N k f
           ==> gamma0_normalized_eigenform N k f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_0 N) f /\
      ~(!z. z IN upper_halfplane ==> f z = Cx(&0)) /\
                qcoefficient (&1) f 1 = Cx(&1)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[normnew; newform; IN_NEWSPACE]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`]
    GAMMA0_EIGENFORM_NORMALIZE) THEN
  ASM_REWRITE_TAC[COMPLEX_INV_1; COMPLEX_MUL_LID; ETA_AX] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  EXISTS_TAC `qcoefficient (&1) f p` THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`] NORMNEW_HECKE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    MP_TAC(SPECL [`N:num`; `k:num`; `f:complex->complex`; `p:num`]
      NEWFORM_UOP) THEN
    ASM_SIMP_TAC[]]);;

let gamma0_is_newform = new_definition
 `gamma0_is_newform N k (f:complex->complex) <=>
    gamma0_normalized_eigenform N k f /\
    !M g. M divides N /\ ~(M = N) /\ gamma0_normalized_eigenform M k g
          ==> ~(!l. prime l /\ ~(l divides N)
                    ==> qcoefficient (&1) g l = qcoefficient (&1) f l)`;;

let GAMMA0_NORMALIZED_EIGENFORM_AGREE = prove
 (`!N M k f g.
        ~(N = 0) /\ M divides N /\ gamma0_normalized_eigenform N k f /\
        gamma0_normalized_eigenform M k g /\
        (!l. prime l /\ ~(l divides N)
         ==> qcoefficient (&1) g l = qcoefficient (&1) f l)
        ==> !n. ~(n = 0) /\ coprime(n,N)
                ==> qcoefficient (&1) g n = qcoefficient (&1) f n`,
  REWRITE_TAC[gamma0_normalized_eigenform] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC HECKEREL_AGREE_COPRIME THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `chi_0 M`; `chi_0 N`] THEN
  ASM_REWRITE_TAC[ETA_AX] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[chi_0; PRIME_COPRIME_EQ] THEN
  ASM_MESON_TAC[DIVIDES_TRANS]);;

let GAMMA0_IS_NEWFORM_IFF_NORMNEW = prove
 (`!N k f. ~(N = 0) /\ 1 <= k
           ==> (gamma0_is_newform N k f <=> normnew N k f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_is_newform] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "NEW")) THEN
    SUBGOAL_THEN `cusp_form k (congruence_subgroup_0 N) f /\
        qcoefficient (&1) f 1 = Cx(&1)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GAMMA0_NORMALIZED_EIGENFORM_NONZERO) THEN
    SUBGOAL_THEN
     `!n z. ~(n = 0) /\ coprime(n,N) /\ z IN upper_halfplane
            ==> hecke n k f z = qcoefficient (&1) f n * f z`
    (LABEL_TAC "H") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_HECKE THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `k:num` NEWFORM_OF_EIGEN) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`N:num`; `f:complex->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      EXISTS_TAC `qcoefficient (&1) f n` THEN REPEAT STRIP_TAC THEN
      USE_THEN "H" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:num` (X_CHOOSE_THEN `h:complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "HH"))))) THEN
    SUBGOAL_THEN
     `!n. ~(n = 0) /\ coprime(n,N)
         ==> qcoefficient (&1) h n = qcoefficient (&1) f n`
    (LABEL_TAC "A") THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC o
        REWRITE_RULE[NOT_FORALL_THM; NOT_IMP] o check (fun th ->
          is_neg(concl th) && is_forall(rand(concl th)))) THEN
      MATCH_MP_TAC(GEN_ALL(COMPLEX_RING
       `~(w = Cx(&0)) /\ a * w = b * w ==> a = b`)) THEN
      EXISTS_TAC `(f:complex->complex) z` THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS `hecke n k f z` THEN CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "HH" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        USE_THEN "H" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
    ASM_CASES_TAC `M:num = N` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(SPECL [`N:num`; `k:num`; `h:complex->complex`;
                    `f:complex->complex`] STRONG_MULTIPLICITY_ONE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "HH" ACCEPT_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_TAC THEN
      REWRITE_TAC[normnew; newform] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MP_TAC(SPECL [`N:num`; `k:num`] FSPACE_NEWSPACE) THEN
        ASM_REWRITE_TAC[fspace] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
        EXISTS_TAC `h:complex->complex` THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[normnew; newform];
        REPEAT STRIP_TAC THEN EXISTS_TAC `qcoefficient (&1) f n` THEN
        REPEAT STRIP_TAC THEN USE_THEN "H" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "NEW" (MP_TAC o SPECL [`M:num`; `h:complex->complex`]) THEN
    ASM_SIMP_TAC[NORMNEW_GAMMA0_NORMALIZED_EIGENFORM] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN REPEAT STRIP_TAC THEN
    USE_THEN "A" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[NORMNEW_GAMMA0_NORMALIZED_EIGENFORM] THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `g:complex->complex`] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(M = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `M:num`; `k:num`; `f:complex->complex`;
                `g:complex->complex`] GAMMA0_NORMALIZED_EIGENFORM_AGREE) THEN
  ASM_SIMP_TAC[NORMNEW_GAMMA0_NORMALIZED_EIGENFORM] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`N:num`; `M:num`; `k:num`; `f:complex->complex`;
                `g:complex->complex`] STRONG_MULTIPLICITY_ONE_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[gamma0_normalized_eigenform]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `k:num`; `g:complex->complex`; `n:num`;
                  `z:complex`] GAMMA0_NORMALIZED_EIGENFORM_HECKE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `coprime(n:num,N)` THEN UNDISCH_TAC `(M:num) divides N` THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> F`) THEN
  MATCH_MP_TAC GAMMA0_NORMALIZED_EIGENFORM_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`M:num`; `k:num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A normalized eigenform of level M has the a(l) of f at the primes l not   *)
(* dividing N. The level N of f is an explicit argument.                     *)
(* ------------------------------------------------------------------------- *)

let gamma0_good_eigensystem_at = new_definition
 `gamma0_good_eigensystem_at N (f:complex->complex) M <=>
    ?g. gamma0_normalized_eigenform M 2 g /\
        !l. prime l /\ ~(l divides N)
            ==> qcoefficient (&1) g l = qcoefficient (&1) f l`;;

(* ------------------------------------------------------------------------- *)
(* gamma0_is_newform (weight 2) through gamma0_good_eigensystem_at.          *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_IS_NEWFORM_GOOD_EIGENSYSTEM = prove
 (`!N (f:complex->complex).
        gamma0_is_newform N 2 f <=>
        gamma0_normalized_eigenform N 2 f /\
        !M. M divides N /\ ~(M = N) ==> ~gamma0_good_eigensystem_at N f M`,
  REWRITE_TAC[gamma0_is_newform; gamma0_good_eigensystem_at] THEN SMT_TAC[]);;
