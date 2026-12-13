(* ========================================================================= *)
(* Patching. The limit is done in coordinates with Koenig's lemma, and the   *)
(* file is core commutative algebra, independent of Multivariate.            *)
(*                                                                           *)
(* The first two sections are generic. Inverse systems of finite sets        *)
(* indexed by num (INVERSE_SYSTEM_FINITE_SELECTION,                          *)
(* INVERSE_SYSTEM_FINITE_NONEMPTY, INVERSE_SYSTEM_FINITE_SURJECTIVE,         *)
(* DECREASING_FINITE_NONEMPTY_COMMON), and selection by finite invariants:   *)
(* if each k-th equivalence on the indices has a finite complete invariant,  *)
(* some u with k <= u k has u k and u k' k-equivalent for k <= k'            *)
(* (FINITE_INVARIANTS_COMPATIBLE_SEQUENCE, with FINITE_INVARIANT_FAMILY for  *)
(* families of maps compatible with equivalences). Adic completeness:        *)
(* elements congruent modulo every power are equal and Cauchy families       *)
(* converge (ADICALLY_COMPLETE_SEPARATED_EQ,                                 *)
(* ADICALLY_COMPLETE_LIMIT_FAMILY); compatible cosets of a decreasing chain  *)
(* of ideals have a common element (ADICALLY_COMPLETE_DECREASING_COSETS),    *)
(* with r/j^n finite when r is Noetherian and r/j finite                     *)
(* (FINITE_QUOTIENT_RING_IDEAL_POW, from ANT/ideal_norm.ml), adic limits of  *)
(* ring maps are ring maps (RING_HOMOMORPHISM_ADIC_LIMIT), onto when they    *)
(* are onto modulo every power (RING_HOMOMORPHISM_ADIC_SURJECTIVE), and      *)
(* epimorphic images keep completeness and finite quotients                  *)
(* (RING_EPIMORPHISM_ADIC_IMAGE).                                            *)
(*                                                                           *)
(* The third section is generic commutative algebra: rings and power series  *)
(* (u is in the maximal ideal when                                           *)
(* (1 + u)^(p^k) = 1 and p is in it (MAXIMAL_IDEAL_ADD_1_POW_PRIME_POWER, by *)
(* Frobenius in the residue field), the constant term as a ring map,         *)
(* (X_i) = {f | f(0) = 0}, l[[s]] local, Noetherian and complete with finite *)
(* quotients, O-algebra endomorphisms of l[[s]] are local, maps from l[[s]]  *)
(* to a local ring lift along an epimorphism                                 *)
(* (POWSER_RING_LIFT_ALONG_EPIMORPHISM), the maximal ideal and, over a DVR,  *)
(* a regular sequence generating it); freeness from weakly regular sequences *)
(* over regular local rings (REGULAR_LOCAL_WEAKLY_REGULAR_FREE) and its      *)
(* transports; modules: coordinates in a finite basis or through a free      *)
(* epimorphism, a finite basis indexed by the numbers below its size         *)
(* (MODULE_BASIS_INDEXED_ISOMORPHISM), ideal products for an action twisted  *)
(* by an endomorphism of                                                     *)
(* the scalars and, through a section of a free epimorphism onto the twisted *)
(* module, coordinates of the action that are additive, multiplicative and   *)
(* unital modulo the kernel (TWISTED_COORDINATE_CALCULUS), the expansion of  *)
(* a vector in the standard basis (FREE_MODULE_GROUP_SUM_BASIS), adic        *)
(* congruences of linear combinations (MODULE_IDEAL_POW_GROUP_SUM_DIV,       *)
(* SUBMODULE_GROUP_SUM_SMUL_DIV, MODULE_IDEAL_PRODUCT_RESTRICT_SCALARS_SMUL, *)
(* MODULE_IDEAL_POW_RESTRICT_SCALARS_SMUL) and the limit of a sequence of    *)
(* bases of a module over a complete local ring                              *)
(* (MODULE_ISOMORPHISM_FREE_MODULE_ADIC_LIMIT) and, for finite levels, of    *)
(* spanning families whose relations modulo m^(s n) lie in m^(s n), with     *)
(* n <= s n (MODULE_ISOMORPHISM_FREE_MODULE_LIMIT_MOD; spanning modulo m is  *)
(* spanning, MODULE_SPAN_MOD_MAXIMAL_LOCAL), the finite-module bound         *)
(* m^|M/N| M SUBSET N over a local ring                                      *)
(* (MODULE_IDEAL_POW_CARD_QUOTIENT_SUBSET), the count CARD(O/j)^n of the     *)
(* cosets of K when n elements span modulo K with relations modulo K exactly *)
(* in j (MODULE_CARD_COSETS_SPANNING); and finite invariants of families of  *)
(* maps into finite quotients.                                               *)
(*                                                                           *)
(* The fourth section defines the structures: patching_level l r (R,hR) M J  *)
(* (N,ph,ps,pr,d,b), with B = l[[X_i : i < r]] (the names ph, ps and pr      *)
(* stand for phi, psi and pi), patching_ideal l r p n for the ideal ((1 +    *)
(* X_j)^(p^n) - 1) of the n-th level, and patching_datum.                    *)
(*                                                                           *)
(* The fifth section has the levels at a general ideal J. Through the basis, *)
(* c |-> sum ph(c_i) b_i maps B^d onto N with the action twisted by ph, with *)
(* kernel in J^d (PATCHING_LEVEL_TWISTED_EPIMORPHISM); ps(ph f) = hR(f(0))   *)
(* (PATCHING_LEVEL_PS_PH); M = O^d through the pr(b_i), so d = rank_O M      *)
(* (PATCHING_LEVEL_O_COORDINATES, PATCHING_LEVEL_RANK), and when the         *)
(* constant terms of J lie in an ideal kc of O, the O-relations of the       *)
(* pr(b_i) lie in kc (PATCHING_LEVEL_O_COORDINATES_MOD); and the bounds      *)
(* m_B^K N SUBSET m_B^k N_ph and m_B^K M SUBSET m_O^k M hold with K          *)
(* independent of the level (PATCHING_LEVEL_UNIFORM_BOUND,                   *)
(* PATCHING_LEVEL_M_BOUND, and PATCHING_M_BOUND_SPANNING through any family  *)
(* spanning M), so the action in coordinates mod m_B^k depends only on f mod *)
(* m_B^K (PATCHING_LEVEL_ACTION_CONTINUOUS). At a level with target          *)
(* M/m^t M, t <> 0, and the constant terms of J in m^t, lifts of the cosets  *)
(* pr x satisfy the identities of the level modulo m^t M                     *)
(* (PATCHING_LEVEL_QUOTIENT_REPRESENTATIVES), span M, with O-relations       *)
(* modulo m^t M in m^t (PATCHING_LEVEL_QUOTIENT_LIFTS,                       *)
(* PATCHING_LEVEL_QUOTIENT_LIFTS_SMUL), and d = rank_O M when M is free      *)
(* over O (PATCHING_LEVEL_RANK_MOD). For the ideals of a datum, J_n SUBSET   *)
(* m_B^(n+1) and J_n SUBSET (X_i) (PATCHING_IDEAL_SUBSET); with the          *)
(* constants in m^(n+1) added, the ideal stays in m_B^(n+1) and its constant *)
(* terms lie in m^(n+1) (PATCHING_IDEAL_CONSTANTS_SUBSET).                   *)
(*                                                                           *)
(* The sixth section builds a patching datum from level data, with B/J'_n    *)
(* in place of the group algebras O[Delta_n]: O-algebra maps gam_n : B ->>   *)
(* R_n onto a local ring and io_n : B -> R_n killing J'_n = ((1 +            *)
(* X_i)^(p^(k n i)) - 1), with                                               *)
(* n <= k n i; eps_n : R_n ->> R killing the io_n(X_i); a module M_n over    *)
(* R_n spanned through io_n by b_n, with sum io_n(c_i) b_n,i = 0 exactly     *)
(* when every c_i is in J'_n; and lam_n : M_n ->> M with kernel              *)
(* (io_n X_i) M_n. For J'_n SUBSET J SUBSET (X_i) the quotient M_n / J M_n   *)
(* is a level at J, with ph lifting io_n along gam_n                         *)
(* (PATCHING_LEVEL_OF_LEVEL_DATA), and the relations of M_n may form any     *)
(* ideal Ir with J'_n SUBSET Ir SUBSET J when eps_n(io_n J) kills M          *)
(* (PATCHING_LEVEL_OF_LEVEL_DATA_GEN, which gives the levels with targets    *)
(* M/m^(n+1) M); at the ideals J_n of patching_ideal these levels make a     *)
(* datum (PATCHING_DATUM_OF_LEVEL_DATA), and finite level data, with         *)
(* relations J'_n plus the constants in m^(n+1) and lam_n onto M/m^(n+1) M,  *)
(* give the levels of a datum at finite levels, at J_n plus the same         *)
(* constants (PATCHING_DATUM_OF_LEVEL_DATA_FIN).                             *)
(*                                                                           *)
(* The seventh section is the selection step of the limit: levels at J_n     *)
(* SUBSET m_B^n with choices of coordinates have a subsequence u, k <= u     *)
(* k, on which ph, ps, the action in coordinates and the coordinates of      *)
(* the pr(b_i) agree modulo the k-th powers of m_B, of m_R = ps_0(m_B) and   *)
(* of m_O (PATCHING_LEVELS_COMPATIBLE_SUBSEQUENCE; with a target M_n per     *)
(* level, PATCHING_LEVELS_COMPATIBLE_SUBSEQUENCE_GEN).                       *)
(*                                                                           *)
(* The eighth section takes the limit on that subsequence. The limit ph' of  *)
(* ph and the limit of the action in coordinates make B^d a B-module N' in   *)
(* which ph'(a) acts as a (PATCHING_LEVELS_LIMIT_ACTION), and the limit ps'  *)
(* of ps is an epimorphism from B onto R with ps'(c) = hR c and              *)
(* ps'(ph' X_i) = 0 (PATCHING_LEVELS_LIMIT_RING); both also hold with a      *)
(* target M_n for each level (PATCHING_LEVELS_LIMIT_ACTION_GEN,              *)
(* PATCHING_LEVELS_LIMIT_RING_GEN). The images pr(b_i) converge to an        *)
(* O-basis of M, which gives pr' from N' onto M with                         *)
(* pr'(f x) = ps'(f) pr'(x) and kernel (X_i) N'                              *)
(* (PATCHING_LEVELS_LIMIT_MODULE); so a patching datum has a level at bot    *)
(* (PATCHING_DATUM_LEVEL_BOT). At finite levels, with targets M/m^(n+1) M,   *)
(* ideals J_n whose constant terms lie in m^(n+1) and M free over O with a   *)
(* fixed basis, lifts of the pr(b_i) converge to an O-basis of M in the      *)
(* same way (PATCHING_LEVELS_LIMIT_MODULE_FIN), and such a datum has a       *)
(* level at bot too (PATCHING_DATUM_LEVEL_BOT_FIN).                          *)
(*                                                                           *)
(* The last section is the endgame at a level at bot. Through the basis b, c *)
(* |-> sum ph(c_i) b_i is an isomorphism from B^d onto N with the action     *)
(* twisted by ph (PATCHING_LEVEL_BOT_TWISTED_ISOMORPHISM), so (w, ph X_i) is *)
(* weakly regular on N and N is free over B (PATCHING_LEVEL_BOT_FREE). Then  *)
(* M is free over R, faithful, and ker ps = (ph X_i)                         *)
(* (PATCHING_LEVEL_FREE_AND_KER_EQ_SPAN), and a compatible R ->> T is an     *)
(* isomorphism, with M free over T and                                       *)
(* T = B/(ph X_i) (PATCHING_LEVEL_BIJECTIVE_AND_FREE_OF_SURJECTIVE); for a   *)
(* datum, through                                                            *)
(* its level at bot, a compatible R ->> T is an isomorphism, M is free over  *)
(* R and over T, and T = B/(f_1,...,f_r) as an O-algebra                     *)
(* (PATCHING_DATUM_BIJECTIVE_AND_FREE_OF_SURJECTIVE), and the same for a     *)
(* datum at finite levels                                                    *)
(* (PATCHING_DATUM_BIJECTIVE_AND_FREE_OF_SURJECTIVE_FIN).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 72 of the 86 theorems of this file are kept.  *)

needs "Algebra/completion.ml";;
needs "Algebra/completelocal.ml";;
needs "Algebra/cohenmacaulay.ml";;
needs "Algebra/flatness.ml";;
needs "ANT/ideal_norm.ml";;

(* ------------------------------------------------------------------------- *)
(* Inverse systems of finite sets indexed by num (generic). The selection    *)
(* lemma picks, level by level, an infinite set of indices on which x n k is *)
(* constant; the nonempty inverse limit follows by applying it to compatible *)
(* finite sequences built downward from arbitrary points of the D n. A       *)
(* decreasing sequence of subsets of a finite set is constant somewhere      *)
(* before its cardinality. Equivalences with finite complete invariants: a   *)
(* family of maps compatible with equivalences on finite-invariant domains   *)
(* and codomains has finitely many behaviours, and nested finite partitions  *)
(* of the indices give a subsequence that is compatible at every level.      *)
(* ------------------------------------------------------------------------- *)

let INVERSE_SYSTEM_FINITE_SELECTION = prove
 (`!(D:num->A->bool) (f:num->A->A) (x:num->num->A).
        (!k. FINITE(D k)) /\
        (!n k. k <= n ==> x n k IN D k) /\
        (!n k. SUC k <= n ==> f k (x n (SUC k)) = x n k)
        ==> ?y. (!k. y k IN D k /\ f k (y(SUC k)) = y k) /\
                (!k. INFINITE {n | k <= n /\ !j. j <= k ==> x n j = y j})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!s k. ?t. INFINITE s /\ (!n. n IN s ==> k <= n)
              ==> t SUBSET s /\ INFINITE t /\
                  ?c. !n. n IN t ==> (x:num->num->A) n k = c`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\n. (x:num->num->A) n k`; `s:num->bool`]
      FINITE_IMAGE_INFINITE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `(D:num->A->bool) k` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `{n | n IN s /\ (x:num->num->A) n k = x a k}` THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [SET_TAC[]; EXISTS_TAC `(x:num->num->A) a k`] THEN
      SIMP_TAC[IN_ELIM_THM]];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `g:(num->bool)->num->num->bool` THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`(g:(num->bool)->num->num->bool) (:num) 0`;
                 `\t k. (g:(num->bool)->num->num->bool)
                          {n | n IN t /\ SUC k <= n} (SUC k)`]
         num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `iset:num->num->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. INFINITE((iset:num->num->bool) k) /\ (!n. n IN iset k ==> k <= n)
        ==> iset(SUC k) SUBSET iset k /\ INFINITE(iset(SUC k)) /\
            (!n. n IN iset(SUC k) ==> SUC k <= n) /\
            ?c. !n. n IN iset(SUC k) ==> (x:num->num->A) n (SUC k) = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`{n | n IN (iset:num->num->bool) k /\ SUC k <= n}`; `SUC k`]) THEN
    ANTS_TAC THENL
     [SIMP_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `{n | n IN (iset:num->num->bool) k /\ SUC k <= n} =
                    iset k DIFF {n | n < SUC k}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; NOT_LT]; ALL_TAC] THEN
      MATCH_MP_TAC INFINITE_DIFF_FINITE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. INFINITE((iset:num->num->bool) k) /\ (!n. n IN iset k ==> k <= n) /\
        ?c. !n. n IN iset k ==> (x:num->num->A) n k = c`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(:num)`; `0`]) THEN
      REWRITE_TAC[num_INFINITE; LE_0; IN_UNIV] THEN MESON_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->A` STRIP_ASSUME_TAC o
    REWRITE_RULE[RIGHT_AND_EXISTS_THM; SKOLEM_THM; FORALL_AND_THM]) THEN
  SUBGOAL_THEN `!k. (iset:num->num->bool)(SUC k) SUBSET iset k` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!j k. j <= k ==> (iset:num->num->bool) k SUBSET iset j`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `y:num->A` THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN `?n. n IN (iset:num->num->bool)(SUC k)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[INFINITE_NONEMPTY; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    SUBGOAL_THEN
     `n IN (iset:num->num->bool) k /\ SUC k <= n /\
      (x:num->num->A) n (SUC k) = y(SUC k) /\ x n k = y k`
    STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `k:num` THEN MATCH_MP_TAC INFINITE_SUPERSET THEN
    EXISTS_TAC `(iset:num->num->bool) k` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]]);;

let INVERSE_SYSTEM_FINITE_NONEMPTY = prove
 (`!(D:num->A->bool) (f:num->A->A).
        (!k. FINITE(D k) /\ ~(D k = {})) /\
        (!k a. a IN D(SUC k) ==> f k a IN D k)
        ==> ?y. !k. y k IN D k /\ f k (y(SUC k)) = y k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!n a. ?w. a IN (D:num->A->bool) n
              ==> w n = a /\ (!k. k <= n ==> w k IN D k) /\
                  (!k. SUC k <= n ==> (f:num->A->A) k (w(SUC k)) = w k)`
  MP_TAC THENL
   [REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN INDUCT_TAC THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THENL
     [EXISTS_TAC `(\k. a):num->A` THEN
      ASM_REWRITE_TAC[LE; ARITH_RULE `~(SUC k <= 0)`] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `(f:num->A->A) n a`) THEN ASM_SIMP_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:num->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `\k. if k = SUC n then a else (w:num->A) k` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `k:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        X_GEN_TAC `k:num` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[ARITH_RULE `SUC k = SUC n <=> k = n`] THEN
        SUBGOAL_THEN `~(k = SUC n)` (fun th -> REWRITE_TAC[th]) THENL
         [ASM_ARITH_TAC; ALL_TAC] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `w:num->A->num->A` THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`D:num->A->bool`; `f:num->A->A`;
                 `\n. (w:num->A->num->A) n (@a. a IN D n)`]
         INVERSE_SYSTEM_FINITE_SELECTION) THEN
  ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!n. (@a. a IN (D:num->A->bool) n) IN D n` ASSUME_TAC THENL
   [GEN_TAC THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC[MEMBER_NOT_EMPTY];
    ASM_MESON_TAC[]]);;

let DECREASING_FINITE_NONEMPTY_COMMON = prove
 (`!s:num->A->bool.
        (!n. FINITE(s n) /\ ~(s n = {})) /\ (!n. s(SUC n) SUBSET s n)
        ==> ?a. !n. a IN s n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:num->A->bool`; `\n:num a:A. a`]
    INVERSE_SYSTEM_FINITE_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `y:num->A`) THEN EXISTS_TAC `(y:num->A) 0` THEN
  SUBGOAL_THEN `!n. (y:num->A) n = y 0` (fun th -> ASM_MESON_TAC[th]) THEN
  INDUCT_TAC THEN ASM_MESON_TAC[]);;

let DECREASING_FINITE_SETS_STABILIZE = prove
 (`!s:num->A->bool.
        FINITE(s 0) /\ (!n. s(SUC n) SUBSET s n)
        ==> ?n. n <= CARD(s 0) /\ s(SUC n) = s n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. (s:num->A->bool) n SUBSET s 0` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_MESON_TAC[SUBSET_REFL; SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. FINITE((s:num->A->bool) n)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN
  PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. n <= SUC(CARD((s:num->A->bool) 0)) ==> CARD(s n) + n <= CARD(s 0)`
  (MP_TAC o SPEC `SUC(CARD((s:num->A->bool) 0))`) THENL
   [ALL_TAC; ARITH_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[ADD_CLAUSES; LE_REFL]; ALL_TAC] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `!n. ~(n <= CARD((s:num->A->bool) 0) /\ s(SUC n) = s n)` THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `n <= CARD((s:num->A->bool) 0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `CARD((s:num->A->bool)(SUC n)) < CARD(s n)` MP_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[PSUBSET];
    UNDISCH_TAC
     `n <= SUC(CARD((s:num->A->bool) 0)) ==> CARD(s n) + n <= CARD(s 0)` THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]]);;

let FINITE_INVARIANT_FAMILY = prove
 (`!(s:X->bool) (E:X->X->bool) (gx:X->V) (t:Y->bool) (E':Y->Y->bool)
    (gy:Y->W) (S:num->bool) (fm:num->X->Y).
        FINITE(IMAGE gx s) /\
        (!x x'. x IN s /\ x' IN s /\ gx x = gx x' ==> E x x') /\
        FINITE(IMAGE gy t) /\
        (!y y'. y IN t /\ y' IN t /\ gy y = gy y' ==> E' y y') /\
        (!y y'. E' y y' ==> E' y' y) /\
        (!y y' y''. E' y y' /\ E' y' y'' ==> E' y y'') /\
        (!n x. n IN S /\ x IN s ==> fm n x IN t) /\
        (!n x x'. n IN S /\ x IN s /\ x' IN s /\ E x x'
                  ==> E' (fm n x) (fm n x'))
        ==> ?G:num->V->W.
                FINITE(IMAGE G S) /\
                !n n'. n IN S /\ n' IN S /\ G n = G n'
                       ==> !x. x IN s ==> E' (fm n x) (fm n' x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\n. RESTRICTION (IMAGE (gx:X->V) s)
          (\v. (gy:Y->W) ((fm:num->X->Y) n (@x. x IN s /\ gx x = v)))` THEN
  SUBGOAL_THEN
   `!v. v IN IMAGE (gx:X->V) s
        ==> (@x. x IN s /\ gx x = v) IN s /\ gx(@x. x IN s /\ gx x = v) = v`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f:V->W | (!v. v IN IMAGE (gx:X->V) s ==> f v IN IMAGE (gy:Y->W) t) /\
                (!v. ~(v IN IMAGE gx s) ==> f v = ARB)}` THEN
    ASM_SIMP_TAC[FINITE_FUNSPACE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `z:X` THEN DISCH_TAC THEN ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `n':num`] THEN STRIP_TAC THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `(gx:X->V) x`) THEN
  REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN `(gx:X->V) x IN IMAGE gx s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE]; ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `x0 = @x':X. x' IN s /\ gx x' = (gx:X->V) x` THEN
  SUBGOAL_THEN `(x0:X) IN s /\ (gx:X->V) x0 = gx x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(E':Y->Y->bool) ((fm:num->X->Y) n x0) (fm n' x0)`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `gy:Y->W`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(E:X->X->bool) x x0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `gx:X->V`)) (concl th) && is_forall(concl th) &&
      not(can (find_term ((=) `IMAGE:(X->V)->(X->bool)->V->bool`)) (concl th))))
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(E':Y->Y->bool) ((fm:num->X->Y) n x) (fm n x0) /\
    (E':Y->Y->bool) ((fm:num->X->Y) n' x) (fm n' x0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `E:X->X->bool`)) (concl th) &&
      can (find_term ((=) `fm:num->X->Y`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[]]);;

let FINITE_INVARIANTS_COMPATIBLE_SEQUENCE = prove
 (`!R:num->num->num->bool.
        (!k n n'. R k n n' ==> R k n' n) /\
        (!k n n' n''. R k n n' /\ R k n' n'' ==> R k n n'') /\
        (!k n. k <= n ==> R k n n) /\
        (!k n n'. R (SUC k) n n' ==> R k n n') /\
        (!k. ?g:num->A. FINITE(IMAGE g {n | k <= n}) /\
                        !n n'. k <= n /\ k <= n' /\ g n = g n' ==> R k n n')
        ==> ?u. (!k. k <= u k) /\ !k k'. k <= k' ==> R k (u k) (u k')`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k n n'. k <= n /\ R k n n'
             ==> {m | k <= m /\ (R:num->num->num->bool) k n m} =
                 {m | k <= m /\ R k n' m}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\k. {{m | k <= m /\ (R:num->num->num->bool) k n m} | n | k <= n}`;
    `\k c. {m | k <= m /\ (R:num->num->num->bool) k (@n. n IN c) m}`]
   INVERSE_SYSTEM_FINITE_NONEMPTY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `k:num` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `g:num->A` STRIP_ASSUME_TAC o
          SPEC `k:num`) THEN
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `IMAGE (\v. {m | k <= m /\
                          (R:num->num->num->bool) k
                            (@n. k <= n /\ (g:num->A) n = v) m})
                (IMAGE g {n | k <= n})` THEN
        ASM_SIMP_TAC[FINITE_IMAGE] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `n:num` THEN DISCH_TAC THEN
        EXISTS_TAC `(g:num->A) n` THEN
        CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]] THEN
        SUBGOAL_THEN `k <= (@n'. k <= n' /\ (g:num->A) n' = g n) /\
                      g(@n'. k <= n' /\ (g:num->A) n' = g n) = g n`
        STRIP_ASSUME_TAC THENL
         [CONV_TAC SELECT_CONV THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC `{m | k <= m /\ (R:num->num->num->bool) k k m}` THEN
        EXISTS_TAC `k:num` THEN REWRITE_TAC[LE_REFL]];
      MAP_EVERY X_GEN_TAC [`k:num`; `c:num->bool`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `@n'. n' IN (c:num->bool)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(@n'. n' IN (c:num->bool)) IN c` MP_TAC THENL
       [CONV_TAC SELECT_CONV THEN EXISTS_TAC `n:num` THEN
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[LE_REFL];
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->num->bool` MP_TAC) THEN
  REWRITE_TAC[FORALL_AND_THM; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "D") (LABEL_TAC "C")) THEN
  EXISTS_TAC `\k. @n. n IN (y:num->num->bool) k` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!k. (@n. n IN (y:num->num->bool) k) IN y k /\
        k <= (@n. n IN y k) /\
        y k = {m | k <= m /\ (R:num->num->num->bool) k (@n. n IN y k) m}`
  (LABEL_TAC "Y") THENL
   [X_GEN_TAC `k:num` THEN
    USE_THEN "D" (X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC o SPEC `k:num`) THEN
    SUBGOAL_THEN `(@n. n IN (y:num->num->bool) k) IN y k` ASSUME_TAC THENL
     [CONV_TAC SELECT_CONV THEN EXISTS_TAC `n0:num` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(@n. n IN (y:num->num->bool) k) IN y k` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (y:num->num->bool)(SUC k) SUBSET y k` ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `n:num` THEN
    USE_THEN "Y" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
      [CONJUNCT2(CONJUNCT2(SPEC `SUC k` th))]) THEN
    USE_THEN "C" (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [GSYM(SPEC `k:num` th)]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `SUC k <= n ==> k <= n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k k'. k <= k' ==> (y:num->num->bool) k' SUBSET y k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
    SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "Y" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `k':num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(@n. n IN (y:num->num->bool) k') IN y k` MP_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t x:num. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `(y:num->num->bool) k'` THEN ASM_SIMP_TAC[] THEN
    USE_THEN "Y" (fun th -> REWRITE_TAC[CONJUNCT1(SPEC `k':num` th)]);
    ALL_TAC] THEN
  USE_THEN "Y" (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [CONJUNCT2(CONJUNCT2(SPEC `k:num` th))]) THEN
  SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Adic completeness (generic). Elements congruent modulo every power are    *)
(* equal, and Cauchy families have limits. R7e, the core: compatible cosets  *)
(* of a decreasing chain of ideals have a common element in a complete ring  *)
(* with finite quotients r/m^n; the m^N-cosets meeting every x q form an     *)
(* inverse system of nonempty finite sets, and a compatible choice           *)
(* converges. A map that is an adic limit of ring maps is a ring map; a ring *)
(* map that maps powers into powers and is onto modulo every power is onto;  *)
(* and an epimorphic image of a complete Noetherian ring is complete at the  *)
(* image ideal, with image powers and finite quotients.                      *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_SEPARATED_EQ = prove
 (`!r j (a:A) b.
        ring_ideal r j /\ adically_complete r j /\
        a IN ring_carrier r /\ b IN ring_carrier r /\
        (!k. ring_sub r a b IN ideal_pow r j k)
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `a:A`; `b:A`] RING_SUB_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[RING_SUB]);;

let ADICALLY_COMPLETE_LIMIT_FAMILY = prove
 (`!r j (s:X->bool) (x:X->num->A).
        ring_ideal r j /\ adically_complete r j /\
        (!e k. e IN s ==> x e k IN ring_carrier r) /\
        (!e k. e IN s ==> ring_sub r (x e (SUC k)) (x e k) IN ideal_pow r j k)
        ==> ?z. !e. e IN s
                    ==> z e IN ring_carrier r /\
                        !k. ring_sub r (z e) (x e k) IN ideal_pow r j k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN
  X_GEN_TAC `e:X` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

let ADICALLY_COMPLETE_DECREASING_COSETS = prove
 (`!r m (J:num->A->bool) x.
        ring_ideal r m /\ adically_complete r m /\
        (!n. FINITE(ring_carrier(quotient_ring r (ideal_pow r m n)))) /\
        (!q. ring_ideal r (J q) /\ J(SUC q) SUBSET J q /\
             ?n. ideal_pow r m n SUBSET J q) /\
        (!q. x q IN ring_carrier(quotient_ring r (J q)) /\ x(SUC q) SUBSET x q)
        ==> ?z. z IN ring_carrier r /\ !q. z IN x q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. ?a:A. a IN ring_carrier r /\
                     (x:num->A->bool) q = ring_coset r ((J:num->A->bool) q) a`
  MP_TAC THENL
   [X_GEN_TAC `q:num` THEN
    UNDISCH_TAC `!q. (x:num->A->bool) q IN
                     ring_carrier(quotient_ring r ((J:num->A->bool) q))` THEN
    DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!N. ?c. c IN ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) N)) /\
            !q. ~(c INTER (x:num->A->bool) q = {})`
  ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN
    MP_TAC(ISPEC
     `\q. {c | c IN ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) N)) /\
               ~(c INTER (x:num->A->bool) q = {})}`
     DECREASING_FINITE_NONEMPTY_COMMON) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) N))` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        EXISTS_TAC
         `ring_coset r (ideal_pow r (m:A->bool) N) ((a:num->A) q)` THEN
        ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
        CONJ_TAC THENL
         [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
          EXISTS_TAC `(a:num->A) q` THEN REWRITE_TAC[IN_INTER] THEN
          ASM_SIMP_TAC[IN_RING_COSET_SELF; RING_IDEAL_IDEAL_POW]]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N c. c IN ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) (SUC N)))
          ==> ring_coset r (ideal_pow r m N) (@y:A. y IN c) IN
              ring_carrier(quotient_ring r (ideal_pow r m N)) /\
              c SUBSET ring_coset r (ideal_pow r m N) (@y. y IN c)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:A` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) (SUC N)`; `b:A`]
      RING_COSET_CHOICE) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    ABBREV_TAC `y0 = @y:A. y IN ring_coset r (ideal_pow r m (SUC N)) b` THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset r (ideal_pow r m (SUC N)) (b:A) =
                  ring_coset r (ideal_pow r m (SUC N)) y0`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW];
      MATCH_MP_TAC RING_COSET_MONO THEN ASM_SIMP_TAC[IDEAL_POW_SUC_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\N. {c | c IN ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) N)) /\
              !q. ~(c INTER (x:num->A->bool) q = {})}`;
    `\N c. ring_coset r (ideal_pow r (m:A->bool) N) (@y:A. y IN c)`]
   INVERSE_SYSTEM_FINITE_NONEMPTY) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `N:num` THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         `ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) N))` THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
        GEN_REWRITE_TAC I [GSYM MEMBER_NOT_EMPTY] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN FIRST_ASSUM(ACCEPT_TAC o SPEC `N:num`)];
      MAP_EVERY X_GEN_TAC [`N:num`; `c:A->bool`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `c:A->bool`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `!q. ~((c:A->bool) INTER (x:num->A->bool) q = {})` THEN
      UNDISCH_TAC `(c:A->bool) SUBSET
                   ring_coset r (ideal_pow r (m:A->bool) N) (@y:A. y IN c)` THEN
      ABBREV_TAC
       `d = ring_coset r (ideal_pow r (m:A->bool) N) (@y:A. y IN c)` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cosq:num->A->bool`
    (STRIP_ASSUME_TAC o REWRITE_RULE[FORALL_AND_THM])) THEN
  SUBGOAL_THEN `!N. (cosq:num->A->bool)(SUC N) SUBSET cosq N` ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`N:num`; `(cosq:num->A->bool)(SUC N)`] o
      check (is_imp o snd o strip_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!N. ?b:A. b IN ring_carrier r /\ cosq N = ring_coset r (ideal_pow r m N) b`
  MP_TAC THENL
   [X_GEN_TAC `N:num` THEN
    UNDISCH_TAC
     `!k. (cosq:num->A->bool) k IN
          ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) k))` THEN
    DISCH_THEN(MP_TAC o SPEC `N:num`) THEN
    SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(!N y:A. y IN cosq N ==> y IN ring_carrier r) /\
    (!N y1 y2:A. y1 IN cosq N /\ y2 IN cosq N
                 ==> ring_sub r y1 y2 IN ideal_pow r m N) /\
    (!N y:A. y IN cosq N ==> cosq N = ring_coset r (ideal_pow r m N) y)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> r) /\ (p /\ r ==> q) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_COSET; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW;
                    SUBSET];
      DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(MESON[IN_RING_COSET]
       `!r j x y:A. (ring_ideal r j \/ j subring_of r) /\
                    x IN ring_carrier r /\ y IN ring_carrier r /\
                    x IN ring_coset r j y
                    ==> ring_coset r j x = ring_coset r j y`) THEN
      ASM_SMT_TAC[RING_IDEAL_IDEAL_POW];
      STRIP_TAC THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) N`; `y1:A`; `y2:A`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!N. (@y:A. y IN (cosq:num->A->bool) N) IN cosq N`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC `(b:num->A) N` THEN
    ASM_SIMP_TAC[IN_RING_COSET_SELF; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `\N. @y:A. y IN (cosq:num->A->bool) N` o
             CONJUNCT2) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!N. (z:A) IN (cosq:num->A->bool) N` ASSUME_TAC THENL
   [X_GEN_TAC `N:num` THEN
    SUBGOAL_THEN `(cosq:num->A->bool) N =
                  ring_coset r (ideal_pow r (m:A->bool) N) (@y:A. y IN cosq N)`
    (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) N`; `z:A`;
                   `@y:A. y IN (cosq:num->A->bool) N`] RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_COSET_CHOICE; RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_RING_COSET_SELF; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
  SUBGOAL_THEN `?n. ideal_pow r (m:A->bool) n SUBSET (J:num->A->bool) q`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?w:A. w IN (cosq:num->A->bool) n /\ w IN (x:num->A->bool) q`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `!k q. ~((cosq:num->A->bool) k INTER (x:num->A->bool) q = {})` THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `q:num`]) THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:A) IN ring_carrier r /\ ring_sub r z w IN (J:num->A->bool) q`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  UNDISCH_TAC `(w:A) IN (x:num->A->bool) q` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[IN_RING_COSET] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_COSET_EQ]);;

let RING_HOMOMORPHISM_ADIC_LIMIT = prove
 (`!r s j (h:num->A->B) f.
        ring_ideal s j /\ adically_complete s j /\
        (!k. ring_homomorphism(r,s) (h k)) /\
        (!x. x IN ring_carrier r
             ==> f x IN ring_carrier s /\
                 !k. ring_sub s (f x) (h k x) IN ideal_pow s j k)
        ==> ring_homomorphism(r,s) f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM; TAUT
   `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B ring`; `j:B->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!a b:B. a IN ring_carrier s /\ b IN ring_carrier s /\
            (!k. ring_sub s a b IN ideal_pow s j k) ==> a = b`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:B ring`; `a:B`; `b:B`] RING_SUB_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x. x IN ring_carrier r ==> (h:num->A->B) k x IN ring_carrier s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. ring_ideal s (ideal_pow s (j:B->bool) k)` ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_0] THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN `ring_0 s = (h:num->A->B) k (ring_0 r)` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_0]; ASM_SIMP_TAC[RING_0]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_1] THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN `ring_1 s = (h:num->A->B) k (ring_1 r)` SUBST1_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_1]; ASM_SIMP_TAC[RING_1]];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `ring_sub s ((f:A->B) (ring_neg r x)) (ring_neg s (f x)) =
      ring_add s (ring_sub s (f (ring_neg r x))
                  ((h:num->A->B) k (ring_neg r x)))
                 (ring_sub s (f x) (h k x))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(h:num->A->B) k (ring_neg r x) = ring_neg s (h k x)` SUBST1_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `!a b c:B. a IN ring_carrier s /\ b IN ring_carrier s /\
                  c IN ring_carrier s
                  ==> ring_sub s a (ring_neg s b) =
                      ring_add s (ring_sub s a (ring_neg s c))
                                 (ring_sub s b c)`) THEN
      ASM_SIMP_TAC[RING_NEG];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[RING_NEG]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `ring_sub s ((f:A->B) (ring_add r x y)) (ring_add s (f x) (f y)) =
      ring_sub s (ring_sub s (f (ring_add r x y))
                             ((h:num->A->B) k (ring_add r x y)))
                 (ring_add s (ring_sub s (f x) (h k x))
                             (ring_sub s (f y) (h k y)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(h:num->A->B) k (ring_add r x y) = ring_add s (h k x) (h k y)`
      SUBST1_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `!a b c d e:B. a IN ring_carrier s /\ b IN ring_carrier s /\
                      c IN ring_carrier s /\ d IN ring_carrier s /\
                      e IN ring_carrier s
                  ==> ring_sub s a (ring_add s b c) =
                      ring_sub s (ring_sub s a (ring_add s d e))
                        (ring_add s (ring_sub s b d) (ring_sub s c e))`) THEN
      ASM_SIMP_TAC[RING_ADD];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[RING_ADD] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `ring_sub s ((f:A->B) (ring_mul r x y)) (ring_mul s (f x) (f y)) =
      ring_sub s (ring_sub s (f (ring_mul r x y))
                             ((h:num->A->B) k (ring_mul r x y)))
                 (ring_add s (ring_mul s (f x) (ring_sub s (f y) (h k y)))
                             (ring_mul s (ring_sub s (f x) (h k x)) (h k y)))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `(h:num->A->B) k (ring_mul r x y) = ring_mul s (h k x) (h k y)`
      SUBST1_TAC THENL [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
      MATCH_MP_TAC(RING_RULE
       `!a b c d e:B. a IN ring_carrier s /\ b IN ring_carrier s /\
                      c IN ring_carrier s /\ d IN ring_carrier s /\
                      e IN ring_carrier s
                  ==> ring_sub s a (ring_mul s b c) =
                      ring_sub s (ring_sub s a (ring_mul s d e))
                        (ring_add s (ring_mul s b (ring_sub s c e))
                                    (ring_mul s (ring_sub s b d) e))`) THEN
      ASM_SIMP_TAC[RING_MUL];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SIMP_TAC[]]]]);;

let RING_HOMOMORPHISM_ADIC_SURJECTIVE = prove
 (`!r s (j:A->bool) (q:B->bool) h.
        ring_ideal r j /\ adically_complete r j /\
        (!n. FINITE(ring_carrier(quotient_ring r (ideal_pow r j n)))) /\
        ring_ideal s q /\ adically_complete s q /\
        ring_homomorphism(r,s) h /\
        (!n. IMAGE h (ideal_pow r j n) SUBSET ideal_pow s q n) /\
        (!y n. y IN ring_carrier s
               ==> ?x. x IN ring_carrier r /\
                       ring_sub s (h x) y IN ideal_pow s q n)
        ==> ring_epimorphism(r,s) h`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ring_epimorphism] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `j:A->bool`;
    `\n. {x | x IN ring_carrier r /\ (h:A->B) x IN ideal_pow s q n}`;
    `\n. {x | x IN ring_carrier r /\
              ring_sub s ((h:A->B) x) y IN ideal_pow s q n}`]
    ADICALLY_COMPLETE_DECREASING_COSETS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `n:num` THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
        EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
        MP_TAC(ISPECL [`s:B ring`; `q:B->bool`; `n:num`]
          IDEAL_POW_SUC_SUBSET) THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        EXISTS_TAC `n:num` THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl) o
          check (can (find_term ((=) `IMAGE:(A->B)->(A->bool)->(B->bool)`)) o
                 concl)) THEN
        MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) n`]
          RING_IDEAL_IMP_SUBSET) THEN
        REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_ideal r {x | x IN ring_carrier r /\ (h:A->B) x IN ideal_pow s q n}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `s:B ring` THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`s:B ring`; `q:B->bool`; `n:num`]
        IDEAL_POW_SUC_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:B`; `n:num`] o
      check (is_imp o snd o strip_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier r` THENL
     [ASM_SIMP_TAC[IN_RING_COSET; RING_COSET_EQ] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[RING_SUB] THEN
      FIRST_ASSUM(fun th ->
                  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) THEN
      SUBGOAL_THEN `(h:A->B) x IN ring_carrier s /\ h a IN ring_carrier s`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      EQ_TAC THEN DISCH_TAC THENL
       [MATCH_MP_TAC RING_IDEAL_SUB_TRANS THEN EXISTS_TAC `y:B` THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
        SUBGOAL_THEN
         `ring_sub s ((h:A->B) x) y =
          ring_add s (ring_sub s (h x) (h a)) (ring_sub s (h a) y)`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_RULE
           `ring_add r (ring_sub r x y) (ring_sub r y z) = ring_sub r x z:B`];
          MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
          ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]];
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `!s t x:A. s SUBSET t /\ ~(x IN t) ==> ~(x IN s)`) THEN
      EXISTS_TAC `ring_carrier r:A->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_COSET THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]];
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_SEPARATED_EQ THEN
    MAP_EVERY EXISTS_TAC [`s:B ring`; `q:B->bool`] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let RING_EPIMORPHISM_ADIC_IMAGE = prove
 (`!r s (f:A->B) j.
        noetherian_ring r /\ ring_ideal r j /\ adically_complete r j /\
        (!k. FINITE(ring_carrier(quotient_ring r (ideal_pow r j k)))) /\
        ring_epimorphism(r,s) f
        ==> ring_ideal s (IMAGE f j) /\
            adically_complete s (IMAGE f j) /\
            (!k. IMAGE f (ideal_pow r j k) = ideal_pow s (IMAGE f j) k) /\
            (!k. FINITE(ring_carrier(quotient_ring s
                          (ideal_pow s (IMAGE f j) k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal s (IMAGE (f:A->B) j)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ring_homomorphism(r,s) (f:A->B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. IMAGE (f:A->B) (ideal_pow r j k) = ideal_pow s (IMAGE f j) k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `j:A->bool`; `k:num`]
      IDEAL_POW_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_GENERATED_RING_IDEAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC IDEAL_GENERATED_RING_IDEAL THEN
    MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`; `j:A->bool`]
      ADICALLY_COMPLETE_FINITE_ALGEBRA) THEN
    ASM_SIMP_TAC[FINITE_ALGEBRA_EPIMORPHISM; IDEAL_GENERATED_RING_IDEAL];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o SPEC `k:num` o check (is_forall o concl) o
    check (fun th -> can (find_term ((=) `IMAGE:(A->B)->(A->bool)->B->bool`))
                        (concl th))) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c. ring_coset s (IMAGE (f:A->B) (ideal_pow r j k))
                 (f(@x:A. x IN c)))
          (ring_carrier(quotient_ring r (ideal_pow r (j:A->bool) k)))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  SUBGOAL_THEN `ring_ideal s (IMAGE (f:A->B) (ideal_pow r j k))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x:A. x IN ring_carrier r /\ (f:A->B) x = y`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_epimorphism]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_coset r (ideal_pow r (j:A->bool) k) x` THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (j:A->bool) k`; `x:A`]
    RING_COSET_CHOICE) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  ABBREV_TAC `x0 = @z:A. z IN ring_coset r (ideal_pow r j k) x` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(f:A->B) x0 IN ring_carrier s` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `IMAGE (f:A->B) (ideal_pow r j k)`;
                 `y:B`; `(f:A->B) x0`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `(f:A->B) x = y` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`] RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP th (CONJ (ASSUME `(x:A) IN ring_carrier r`)
                                      (ASSUME `(x0:A) IN ring_carrier
                                               r`)))]) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  MP_TAC(ISPECL [`r:A ring`; `x0:A`; `x:A`] RING_NEG_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_NEG; RING_IDEAL_IDEAL_POW]);;

(* ------------------------------------------------------------------------- *)
(* Generic commutative algebra: rings and power series over a local ring,    *)
(* power series over a DVR as regular local rings, freeness from weakly      *)
(* regular sequences, transport of weak regularity, coordinates in a finite  *)
(* basis or through a free epimorphism, twisted actions and their            *)
(* coordinates through a section, the finite-module bound, adic congruences  *)
(* of linear combinations and limits of bases, bases over epimorphic         *)
(* scalars, and finite invariants of families of maps into finite quotients. *)
(* ------------------------------------------------------------------------- *)

let SET_OF_LIST_OF_SEQ = prove
 (`!(f:num->A) n. set_of_list(list_of_seq f n) = IMAGE f {i | i < n}`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; set_of_list; SET_OF_LIST_APPEND] THEN
  REWRITE_TAC[LT; EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM; IN_INSERT;
              NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let ALL_LIST_OF_SEQ = prove
 (`!P (f:num->A) n. ALL P (list_of_seq f n) <=> !i. i < n ==> P(f i)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[list_of_seq; ALL; ALL_APPEND; LT] THEN MESON_TAC[]);;

let RING_SUB_IDEAL_EQUIV = prove
 (`!r j:A->bool.
        ring_ideal r j
        ==> (!x. x IN ring_carrier r ==> ring_sub r x x IN j) /\
            (!x y. x IN ring_carrier r /\ y IN ring_carrier r /\
                   ring_sub r x y IN j ==> ring_sub r y x IN j) /\
            (!x y z. x IN ring_carrier r /\ y IN ring_carrier r /\
                     z IN ring_carrier r /\
                     ring_sub r x y IN j /\ ring_sub r y z IN j
                     ==> ring_sub r x z IN j)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0];
    MP_TAC(ISPECL [`r:A ring`; `x:A`; `y:A`] RING_NEG_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_NEG];
    SUBGOAL_THEN `ring_sub r x z = ring_add r (ring_sub r x y)
                  (ring_sub r y z):A`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r x y z:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                    z IN ring_carrier r
                    ==> ring_sub r x z =
                        ring_add r (ring_sub r x y) (ring_sub r y z)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_RING_IDEAL_ADD]]]);;

let RING_EPIMORPHISM_LOCAL_IMAGE_UNIQUE = prove
 (`!r s (f:A->B) g m.
        local_ring r /\ maximal_ideal r m /\
        ring_epimorphism(r,s) f /\ ring_epimorphism(r,s) g
        ==> IMAGE f m = IMAGE g m`,
  SUBGOAL_THEN
   `!r s (f:A->B) g m.
        local_ring r /\ maximal_ideal r m /\
        ring_epimorphism(r,s) f /\ ring_epimorphism(r,s) g
        ==> IMAGE f m SUBSET IMAGE g m`
   (fun th -> MESON_TAC[th; SUBSET_ANTISYM]) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_epimorphism] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:A. x IN ring_carrier r /\ ~(x IN m) ==> ring_unit r x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool) /\ ~(ring_1 r IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IMP_PROPER_IDEAL;
                  PROPER_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->B) x IN ring_carrier s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?z:A. z IN ring_carrier r /\ (g:A->B) z = (f:A->B) x`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(z:A) IN m` THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit s ((g:A->B) z)` MP_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `?y:A. y IN ring_carrier r /\ (f:A->B) y = v`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit r (ring_sub r (ring_1 r) (ring_mul r x (y:A)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(ring_1 r IN (m:A->bool))` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 r = ring_add r (ring_sub r (ring_1 r) (ring_mul r x y))
                            (ring_mul r x (y:A))`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(x:A) IN ring_carrier r` THEN
      UNDISCH_TAC `(y:A) IN ring_carrier r` THEN RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `trivial_ring(s:B ring)` MP_TAC THENL
   [REWRITE_TAC[GSYM RING_UNIT_0] THEN
    SUBGOAL_THEN
     `ring_0 s = (f:A->B) (ring_sub r (ring_1 r) (ring_mul r x y))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`]
        RING_HOMOMORPHISM_MUL) THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `f:A->B`]
        RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_1; RING_MUL] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_REFL THEN
      REWRITE_TAC[RING_1];
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `r:A ring` THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[trivial_ring] THEN DISCH_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `g:A->B`] RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(f:A->B) x IN ring_carrier s` THEN
    ASM_REWRITE_TAC[IN_SING]]);;

let RING_POW_ADD_1_IDEAL_POW = prove
 (`!r m (x:A) p a.
        ring_ideal r m /\ ring_of_num r p IN m /\ x IN ideal_pow r m (SUC a)
        ==> ring_sub r (ring_pow r (ring_add r (ring_1 r) x) p) (ring_1 r)
            IN ideal_pow r m (SUC(SUC a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. ?q. q IN ring_carrier r /\
            ring_pow r (ring_add r (ring_1 r) x) t =
            ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_of_num r t) x))
                       (ring_mul r (ring_mul r x x) (q:A))`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `ring_0 r:A` THEN
      REWRITE_TAC[RING_0; RING_POW_0; RING_OF_NUM_0] THEN
      UNDISCH_TAC `(x:A) IN ring_carrier r` THEN RING_TAC;
      FIRST_X_ASSUM(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `ring_add r (ring_of_num r t) (ring_add r q (ring_mul r x (q:A)))` THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
      ASM_REWRITE_TAC[ring_pow; ring_of_num] THEN
      MP_TAC(ISPECL [`r:A ring`; `t:num`] RING_OF_NUM) THEN
      UNDISCH_TAC `(q:A) IN ring_carrier r` THEN
      UNDISCH_TAC `(x:A) IN ring_carrier r` THEN
      SPEC_TAC(`ring_of_num r t:A`,`u:A`) THEN RING_TAC];
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC o SPEC `p:num`)] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r (ring_add r (ring_add r (ring_1 r)
                                     (ring_mul r (ring_of_num r p) x))
                           (ring_mul r (ring_mul r x x) q))
               (ring_1 r) =
    ring_add r (ring_mul r (ring_of_num r p) x)
               (ring_mul r (ring_mul r x x) (q:A))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `p:num`] RING_OF_NUM) THEN
    UNDISCH_TAC `(q:A) IN ring_carrier r` THEN
    UNDISCH_TAC `(x:A) IN ring_carrier r` THEN
    SPEC_TAC(`ring_of_num r p:A`,`u:A`) THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `SUC(SUC a) = 1 + SUC a` SUBST1_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN ASM_SIMP_TAC[IDEAL_POW_1];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_pow r (m:A->bool) (SUC a + SUC a)` THEN
    ASM_SIMP_TAC[RING_MUL_IN_IDEAL_POW] THEN
    MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let MAXIMAL_IDEAL_ADD_1_POW_PRIME_POWER = prove
 (`!(S:S ring) (mS:S->bool) p k (u:S).
        maximal_ideal S mS /\ prime p /\ ring_of_num S p IN mS /\
        u IN ring_carrier S /\
        ring_pow S (ring_add S (ring_1 S) u) (p EXP k) = ring_1 S
        ==> u IN mS`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = quotient_ring (S:S ring) mS` THEN
  SUBGOAL_THEN `ring_ideal (S:S ring) mS` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field (Q:(S->bool) ring)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(S,Q) (ring_coset (S:S ring) mS)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char (Q:(S->bool) ring) = p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Q:(S->bool) ring`; `p:num`] RING_CHAR_DIVIDES_PRIME) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    EXPAND_TAC "Q" THEN ASM_SIMP_TAC[QUOTIENT_RING] THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_OF_NUM; RING_0; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset S mS (u:S) IN ring_carrier (Q:(S->bool) ring) /\
    ring_coset S mS (ring_add S (ring_1 S) u) IN ring_carrier Q`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `S:S ring` THEN ASM_SIMP_TAC[RING_ADD; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coset S mS (u:S) = ring_0 (Q:(S->bool) ring)` MP_TAC THENL
   [ALL_TAC;
    EXPAND_TAC "Q" THEN ASM_SIMP_TAC[QUOTIENT_RING; RING_COSET_EQ; RING_0;
                                     RING_SUB_RZERO]] THEN
  SUBGOAL_THEN
   `ring_coset S mS (u:S) =
    ring_sub Q (ring_coset S mS (ring_add S (ring_1 S) u)) (ring_1 Q)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(S,Q) (ring_coset (S:S ring) mS)` THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_1 th)] THEN
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_ADD;
                   RING_1]) THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(RING_RULE
     `!S u:S. u IN ring_carrier S
              ==> ring_sub S (ring_add S (ring_1 S) u) (ring_1 S) = u`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:(S->bool) ring`; `k:num`]
    RING_ENDOMORPHISM_FROBENIUS_ITERATE) THEN
  ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Q:(S->bool) ring`;
                 `ring_sub Q (ring_coset S mS (ring_add S (ring_1 S) (u:S)))
                    (ring_1 Q)`;
                 `p EXP k`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_SUB; RING_1] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  FIRST_ASSUM((fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th); RING_1]) o
    check (fun t -> try can (find_term ((=) `p EXP k`)) (concl t) &&
                        fst(dest_const(fst(strip_comb(concl t)))) =
                        "ring_homomorphism"
                    with Failure _ -> false)) THEN
  UNDISCH_TAC `ring_homomorphism(S,Q) (ring_coset (S:S ring) mS)` THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th); RING_ADD; RING_1] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
  ASM_SIMP_TAC[RING_POW_ONE; RING_SUB_REFL; RING_1]);;

let POWSER_RING_MAXIMAL_IDEAL_GENERATED = prove
 (`!(l:L ring) (s:V->bool) m g.
        local_ring l /\ maximal_ideal l m /\ g SUBSET m /\
        ideal_generated l g = m /\ FINITE s
        ==> ideal_generated (powser_ring l s)
              (IMAGE (poly_const l) g UNION IMAGE (poly_var l) s) =
            {p | p IN ring_carrier(powser_ring l s) /\ p monomial_1 IN m} /\
            maximal_ideal (powser_ring l s)
              {p | p IN ring_carrier(powser_ring l s) /\ p monomial_1 IN m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `maximal_ideal (powser_ring l s)
      {p | p IN ring_carrier(powser_ring (l:L ring) (s:V->bool)) /\
           p monomial_1 IN m}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (l:L ring) (s:V->bool)`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_SIMP_TAC[LOCAL_POWSER_RING] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[RING_UNIT_POWSER_RING; EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `p:(V->num)->L` THEN
    ASM_CASES_TAC `(p:(V->num)->L) IN ring_carrier(powser_ring l s)` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `m:L->bool`]
           LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POWSER_RING; IN_ELIM_THM;
                                ring_powerseries]) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(m:L->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[POWSER_CONST; POWSER_VAR; POLY_VAR_MONOMIAL_1] THEN
    REWRITE_TAC[poly_const] THEN
    ASM_SMT_TAC[SUBSET; IN_RING_IDEAL_0; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:(V->num)->L` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `s:V->bool`; `p:(V->num)->L`]
    POWSER_DECOMPOSITION_VARS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:V->(V->num)->L` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC) THEN
  ABBREV_TAC `I0 = ideal_generated (powser_ring l s)
      (IMAGE (poly_const l) g UNION IMAGE (poly_var (l:L ring))
       (s:V->bool))` THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (l:L ring) (s:V->bool)) I0`
    ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "I0" THEN
    MATCH_MP_TAC(SET_RULE
     `!s t (x:(V->num)->L). x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_generated (powser_ring (l:L ring) (s:V->bool))
                  (IMAGE (poly_const l) (g:L->bool))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `powser_ring (l:L ring) (s:V->bool)`;
                     `poly_const (l:L ring):L->(V->num)->L`; `g:L->bool`]
        IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
      REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(SET_RULE
       `(x:(V->num)->L) IN s ==> s SUBSET t ==> x IN t`) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SMT_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[]];
    MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:V` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "I0" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR; IN_UNION] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]);;

let POWSER_RING_COMPLETE_LOCAL_FINITE = prove
 (`!(l:L ring) m (s:V->bool).
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        adically_complete l m /\ FINITE(ring_carrier(quotient_ring l m)) /\
        FINITE s
        ==> local_ring(powser_ring l s) /\
            noetherian_ring(powser_ring l s) /\
            maximal_ideal (powser_ring l s)
              {p | p IN ring_carrier(powser_ring l s) /\ p monomial_1 IN m} /\
            adically_complete (powser_ring l s)
              {p | p IN ring_carrier(powser_ring l s) /\ p monomial_1 IN m} /\
            !k. FINITE(ring_carrier(quotient_ring (powser_ring l s)
                  (ideal_pow (powser_ring l s)
                    {p | p IN ring_carrier(powser_ring l s) /\
                         p monomial_1 IN m} k)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOCAL_POWSER_RING; NOETHERIAN_POWSER_RING;
               ADICALLY_COMPLETE_POWSER_RING] THEN
  MP_TAC(ISPECL [`l:L ring`; `s:V->bool`; `m:L->bool`; `m:L->bool`]
    POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[SUBSET_REFL; IDEAL_GENERATED_RING_IDEAL] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `mB = {p | p IN ring_carrier(powser_ring (l:L ring) (s:V->bool)) /\
              p monomial_1 IN (m:L->bool)}` THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (l:L ring) (s:V->bool)) mB`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  GEN_TAC THEN MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
  ASM_SIMP_TAC[NOETHERIAN_POWSER_RING] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c. ring_coset (powser_ring (l:L ring) (s:V->bool)) mB
                 (poly_const l (@x:L. x IN c)))
          (ring_carrier(quotient_ring l m))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `q:(V->num)->L` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:(V->num)->L) monomial_1 IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:(V->num)->L) IN ring_carrier(powser_ring l s)` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  EXISTS_TAC `ring_coset l m ((q:(V->num)->L) monomial_1)` THEN
  CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `(q:(V->num)->L) monomial_1` THEN
                  ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `(q:(V->num)->L) monomial_1`]
    RING_COSET_CHOICE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x0 = @x:L. x IN ring_coset l m ((q:(V->num)->L) monomial_1)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `poly_const l (x0:L) IN ring_carrier(powser_ring (l:L ring) (s:V->bool))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (l:L ring) (s:V->bool)`; `mB:((V->num)->L)->bool`;
                 `q:(V->num)->L`; `poly_const l (x0:L):(V->num)->L`]
    RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXPAND_TAC "mB" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(ISPECL [`l:L ring`; `s:V->bool`]
    RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
  DISCH_THEN(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
  REWRITE_TAC[poly_const] THEN
  MP_TAC(ISPECL [`l:L ring`; `x0:L`; `(q:(V->num)->L) monomial_1`]
    RING_NEG_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[IN_RING_IDEAL_NEG]);;

let POWSER_RING_ALGEBRA_ENDOMORPHISM_LOCAL = prove
 (`!(l:L ring) m (s:V->bool) (ph:((V->num)->L)->(V->num)->L).
        local_ring l /\ maximal_ideal l m /\ FINITE s /\
        ring_homomorphism(powser_ring l s,powser_ring l s) ph /\
        (!c. c IN ring_carrier l ==> ph(poly_const l c) = poly_const l c)
        ==> IMAGE ph {q | q IN ring_carrier(powser_ring l s) /\
                          q monomial_1 IN m} SUBSET
            {q | q IN ring_carrier(powser_ring l s) /\ q monomial_1 IN m}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `s:V->bool`; `m:L->bool`; `m:L->bool`]
    POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_SIMP_TAC[SUBSET_REFL; IDEAL_GENERATED_RING_IDEAL;
               MAXIMAL_IMP_RING_IDEAL] THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier(powser_ring (l:L ring) (s:V->bool)) /\
              q monomial_1 IN m}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (l:L ring) (s:V->bool)) mB`
  ASSUME_TAC THENL [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:L->bool) SUBSET ring_carrier l /\ ~(ring_1 l IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET;
                  MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:L. x IN ring_carrier l /\ ~(x IN m) ==> ring_unit l x`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `m:L->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `s:V->bool`]
    RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN DISCH_TAC THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
   [SYM th]) o check (fun th -> is_eq(concl th) &&
     is_comb(lhs(concl th)) &&
     fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ideal_generated"))
  THEN
  MP_TAC(ISPECL [`powser_ring (l:L ring) (s:V->bool)`;
                 `powser_ring (l:L ring) (s:V->bool)`;
                 `ph:((V->num)->L)->(V->num)->L`;
                 `IMAGE (poly_const (l:L ring)) m UNION
                  IMAGE (poly_var l) (s:V->bool)`]
    IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; POWSER_CONST;
                    POWSER_VAR] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
               `t SUBSET u ==> s SUBSET t ==> s SUBSET
                (u:((V->num)->L)->bool)`) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_UNION; TAUT
              `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:L) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EXPAND_TAC "mB" THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; POWSER_CONST] THEN
    ASM_REWRITE_TAC[poly_const];
    ALL_TAC] THEN
  X_GEN_TAC `v:V` THEN DISCH_TAC THEN
  ABBREV_TAC `a = (ph:((V->num)->L)->(V->num)->L) (poly_var l v)` THEN
  SUBGOAL_THEN `(a:(V->num)->L) IN ring_carrier(powser_ring l s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (l:L ring) (s:V->bool)` THEN
    ASM_REWRITE_TAC[POWSER_VAR];
    ALL_TAC] THEN
  EXPAND_TAC "mB" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:(V->num)->L) monomial_1 IN ring_carrier l` ASSUME_TAC THENL
   [UNDISCH_TAC `(a:(V->num)->L) IN ring_carrier(powser_ring l s)` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit l ((a:(V->num)->L) monomial_1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = ring_inv l ((a:(V->num)->L) monomial_1)` THEN
  SUBGOAL_THEN `(c:L) IN ring_carrier l /\ ring_mul l c
                ((a:(V->num)->L) monomial_1) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[RING_INV; RING_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_const (l:L ring) c IN ring_carrier(powser_ring l (s:V->bool)) /\
    poly_var (l:L ring) (v:V) IN ring_carrier(powser_ring l s)`
  STRIP_ASSUME_TAC THENL
  [ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR]; ALL_TAC] THEN
  ABBREV_TAC
   `u = ring_sub (powser_ring l s) (ring_1 (powser_ring l s))
          (ring_mul (powser_ring l s) (poly_const l c)
                    (poly_var (l:L ring) (v:V)))` THEN
  SUBGOAL_THEN `(u:(V->num)->L) IN ring_carrier(powser_ring l s)` ASSUME_TAC
  THENL [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL];
         ALL_TAC] THEN
  (let CT = ISPECL [`l:L ring`; `s:V->bool`]
              RING_HOMOMORPHISM_POWSER_CONSTANT_TERM in
   let CTSUB = BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB CT)
   and CTMUL = BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL CT)
   and CT1 = BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 CT) in
   SUBGOAL_THEN `(u:(V->num)->L) monomial_1 = ring_1 l` ASSUME_TAC THENL
    [EXPAND_TAC "u" THEN
     ASM_SIMP_TAC[CTSUB; CTMUL; CT1; RING_MUL; RING_1] THEN
     REWRITE_TAC[POLY_VAR_MONOMIAL_1; poly_const] THEN
     ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_1];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `(ph:((V->num)->L)->(V->num)->L) u =
     ring_sub (powser_ring l s) (ring_1 (powser_ring l s))
       (ring_mul (powser_ring l s) (poly_const l c) a)`
   ASSUME_TAC THENL
    [EXPAND_TAC "u" THEN
     (let h = ASSUME `ring_homomorphism(powser_ring (l:L ring) (s:V->bool),
                       powser_ring l s) (ph:((V->num)->L)->(V->num)->L)` in
      SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB h;
               MATCH_MP RING_HOMOMORPHISM_MUL h;
               MATCH_MP RING_HOMOMORPHISM_1 h; RING_1; RING_MUL;
               ASSUME `poly_const (l:L ring) c IN
                       ring_carrier(powser_ring l (s:V->bool))`;
               ASSUME `poly_var (l:L ring) (v:V) IN
                       ring_carrier(powser_ring l s)`]) THEN
     ASM_SIMP_TAC[];
     ALL_TAC] THEN
   FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     is_eq(concl th) && rhs(concl th) = `u:(V->num)->L`)) THEN
   SUBGOAL_THEN `ring_unit (powser_ring l s) (u:(V->num)->L)` ASSUME_TAC
   THENL [ASM_REWRITE_TAC[RING_UNIT_POWSER_RING; RING_UNIT_1]; ALL_TAC] THEN
   SUBGOAL_THEN
    `ring_unit (powser_ring l s) ((ph:((V->num)->L)->(V->num)->L) u)`
   MP_TAC THENL
    [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
     EXISTS_TAC `powser_ring (l:L ring) (s:V->bool)` THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   ASM_REWRITE_TAC[RING_UNIT_POWSER_RING] THEN
   ASM_SIMP_TAC[CTSUB; CTMUL; CT1; RING_MUL; RING_1] THEN
   REWRITE_TAC[poly_const] THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN
   REWRITE_TAC[RING_UNIT_0; TRIVIAL_RING_10] THEN DISCH_TAC THEN
   UNDISCH_TAC `~(ring_1 l IN (m:L->bool))` THEN ASM_REWRITE_TAC[] THEN
   MATCH_MP_TAC IN_RING_IDEAL_0 THEN ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]));;

let POWSER_RING_LIFT_ALONG_EPIMORPHISM = prove
 (`!(l:L ring) m r (S:S ring) mS (hn:L->S) (gam:((num->num)->L)->S)
    (io:((num->num)->L)->S).
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        local_ring S /\ maximal_ideal S mS /\ ring_homomorphism(l,S) hn /\
        ring_epimorphism(powser_ring l {i:num | i < r},S) gam /\
        (!c. c IN ring_carrier l ==> gam(poly_const l c) = hn c) /\
        ring_homomorphism(powser_ring l {i:num | i < r},S) io /\
        (!c. c IN ring_carrier l ==> io(poly_const l c) = hn c) /\
        (!i. i < r ==> io(poly_var l i) IN mS)
        ==> ?ph. ring_homomorphism(powser_ring l {i:num | i < r},
                                   powser_ring l {i:num | i < r}) ph /\
                 (!c. c IN ring_carrier l ==> ph(poly_const l c) =
                  poly_const l c) /\
                 (!f. f IN ring_carrier(powser_ring l {i:num | i < r})
                      ==> gam(ph f) = io f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `{i:num | i < r}`]
    POWSER_RING_COMPLETE_LOCAL_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier (B:((num->num)->L) ring) /\
              q monomial_1 IN (m:L->bool)}` THEN
  SUBGOAL_THEN `ring_ideal (B:((num->num)->L) ring) mB /\ ring_ideal
                (S:S ring) mS`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier B /\ (gam:((num->num)->L)->S) x IN mS} = mB`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`; `S:S ring`;
                   `gam:((num->num)->L)->S`; `mS:S->bool`]
      MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE) THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `{x | x IN ring_carrier B /\
                     (gam:((num->num)->L)->S) x IN mS}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (gam:((num->num)->L)->S) mB = mS` ASSUME_TAC THENL
   [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) o
      check (fun t -> try is_eq(concl t) &&
                          can (find_term ((=) `gam:((num->num)->L)->S`))
                            (lhs(concl t))
                      with Failure _ -> false)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:S` THEN
    EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:S) IN ring_carrier S` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`S:S ring`; `mS:S->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check
                (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
       "ring_epimorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:S` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:(num->num)->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:(num->num)->L` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:((num->num)->L) ring`; `S:S ring`;
                 `gam:((num->num)->L)->S`; `mB:((num->num)->L)->bool`]
    RING_EPIMORPHISM_ADIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?x. i < r
            ==> x IN ring_carrier B /\
                (gam:((num->num)->L)->S) x =
                (io:((num->num)->L)->S) (poly_var l i)`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(io:((num->num)->L)->S) (poly_var (l:L ring) i) IN ring_carrier S`
    MP_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(io:((num->num)->L)->S) (poly_var (l:L ring) i) IN
      IMAGE (gam:((num->num)->L)->S) (ring_carrier B)`
    MP_TAC THENL
     [FIRST_ASSUM((fun th ->
                   REWRITE_TAC[CONJUNCT2(REWRITE_RULE[ring_epimorphism] th)]) o
        check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) = "ring_epimorphism" &&
              can (find_term ((=) `gam:((num->num)->L)->S`)) (concl th)
          with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `xl:num->(num->num)->L` o
      REWRITE_RULE[SKOLEM_THM])] THEN
  SUBGOAL_THEN `!i. i IN {i:num | i < r} ==> (xl:num->(num->num)->L) i IN mB`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun t -> try is_eq(concl t) &&
                         can (find_term ((=) `gam:((num->num)->L)->S`))
                           (lhs(concl t))
                     with Failure _ -> false)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(l,B) (poly_const (l:L ring):L->(num->num)->L)`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONST];
    ALL_TAC] THEN
  EXISTS_TAC
   `powser_extend (l:L ring,B) mB (poly_const l) (xl:num->(num->num)->L)` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `B:((num->num)->L) ring`;
                   `mB:((num->num)->L)->bool`;
                   `poly_const (l:L ring):L->(num->num)->L`; `{i:num | i < r}`;
                   `xl:num->(num->num)->L`]
                     RING_HOMOMORPHISM_POWSER_EXTEND) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `B:((num->num)->L) ring`;
                   `mB:((num->num)->L)->bool`;
                   `poly_const (l:L ring):L->(num->num)->L`; `{i:num | i < r}`;
                   `xl:num->(num->num)->L`; `c:L`] POWSER_EXTEND_CONST) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    X_GEN_TAC `f:(num->num)->L` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `powser_extend (l:L ring,S:S ring) mS (hn:L->S)
        (\i. (io:((num->num)->L)->S) (poly_var l i)) (f:(num->num)->L)` THEN
    CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`l:L ring`; `S:S ring`; `mS:S->bool`; `hn:L->S`; `{i:num | i < r}`;
        `\i. (io:((num->num)->L)->S) (poly_var (l:L ring) i)`;
        `\p. (gam:((num->num)->L)->S)
               (powser_extend (l:L ring,B) mB (poly_const l)
                  (xl:num->(num->num)->L) p)`;
        `f:(num->num)->L`] POWSER_EXTEND_UNIQUE)) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN
   `ring_homomorphism(B,B)
      (powser_extend (l:L ring,B) mB (poly_const l) (xl:num->(num->num)->L)) /\
    (!c. c IN ring_carrier l
         ==> powser_extend (l,B) mB (poly_const l) xl (poly_const l c) =
             poly_const l c) /\
    (!v. v IN {i:num | i < r}
         ==> powser_extend (l,B) mB (poly_const l) xl (poly_var l v) = xl v)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `B:((num->num)->L) ring`;
                     `mB:((num->num)->L)->bool`;
                     `poly_const (l:L ring):L->(num->num)->L`;
                     `{i:num | i < r}`;
                     `xl:num->(num->num)->L`]
                       RING_HOMOMORPHISM_POWSER_EXTEND) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `B:((num->num)->L) ring`;
                     `mB:((num->num)->L)->bool`;
                     `poly_const (l:L ring):L->(num->num)->L`;
                     `{i:num | i < r}`;
                     `xl:num->(num->num)->L`; `c:L`] POWSER_EXTEND_CONST) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      X_GEN_TAC `v:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `B:((num->num)->L) ring`;
                     `mB:((num->num)->L)->bool`;
                     `poly_const (l:L ring):L->(num->num)->L`;
                     `{i:num | i < r}`;
                     `xl:num->(num->num)->L`; `v:num`] POWSER_EXTEND_VAR) THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `(\p. (gam:((num->num)->L)->S)
           (powser_extend (l:L ring,B) mB (poly_const l)
            (xl:num->(num->num)->L) p)) =
    gam o powser_extend (l,B) mB (poly_const l) xl`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC
    `B:((num->num)->L) ring` THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
      CONV_TAC SYM_CONV THEN
  MP_TAC(BETA_RULE(ISPECL
     [`l:L ring`; `S:S ring`; `mS:S->bool`; `hn:L->S`; `{i:num | i < r}`;
      `\i. (io:((num->num)->L)->S) (poly_var (l:L ring) i)`;
      `io:((num->num)->L)->S`; `f:(num->num)->L`] POWSER_EXTEND_UNIQUE)) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[IN_ELIM_THM]]]);;

let POWSER_RING_DVR_REGULAR_SEQUENCE = prove
 (`!(l:L ring) r w.
        PID l /\ local_ring l /\ ~field l /\
        maximal_ideal l (ideal_generated l {w}) /\ w IN ring_carrier l
        ==> regular_local_ring (powser_ring l {i:num | i < r}) /\
            krull_dim (powser_ring l {i:num | i < r}) = r + 1 /\
            maximal_ideal (powser_ring l {i:num | i < r})
              (ideal_generated (powser_ring l {i:num | i < r})
                 (set_of_list
                    (CONS (poly_const l w) (list_of_seq (poly_var l) r)))) /\
            module_regular_sequence (powser_ring l {i:num | i < r})
              (ring_module (powser_ring l {i:num | i < r}))
              (CONS (poly_const l w) (list_of_seq (poly_var l) r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:L ring` REGULAR_LOCAL_RING_PID) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < r}`]
    REGULAR_LOCAL_POWSER_RING_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < r}`; `ideal_generated l {w:L}`;
                 `{w:L}`] POWSER_RING_MAXIMAL_IDEAL_GENERATED) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; SING_SUBSET] THEN ANTS_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[set_of_list; SET_OF_LIST_OF_SEQ; IMAGE_CLAUSES] THEN
  REWRITE_TAC[SET_RULE `{a:A} UNION s = a INSERT s`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REGULAR_LOCAL_RING_REGULAR_SEQUENCE THEN
  EXISTS_TAC
   `{p | p IN ring_carrier (powser_ring l {i:num | i < r}) /\
         p monomial_1 IN ideal_generated (l:L ring) {w}}` THEN
  ASM_REWRITE_TAC[LENGTH; LENGTH_LIST_OF_SEQ; ALL; ALL_LIST_OF_SEQ;
                  set_of_list; SET_OF_LIST_OF_SEQ; IMAGE_CLAUSES] THEN
  REWRITE_TAC[IN_ELIM_THM; POWSER_CONST; POWSER_VAR; POLY_VAR_MONOMIAL_1] THEN
  REWRITE_TAC[poly_const] THEN
  SIMP_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_INC; SING_SUBSET; IN_SING] THEN ARITH_TAC);;

let REGULAR_LOCAL_WEAKLY_REGULAR_FREE = prove
 (`!r m (M:B group#(A->B->B)) l.
        regular_local_ring r /\ maximal_ideal r m /\
        module r M /\ finitely_generated_module r M /\
        ~(group_carrier(FST M) = {group_id(FST M)}) /\
        ALL (\a. a IN m) l /\ krull_dim r <= LENGTH l /\
        module_weakly_regular r M l
        ==> ?s. FINITE s /\ module_basis r M s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `noetherian_ring (r:A ring) /\ local_ring r`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[regular_local_ring]; ALL_TAC] THEN
  MATCH_MP_TAC MAXIMAL_COHEN_MACAULAY_REGULAR_LOCAL_FREE THEN
  ASM_REWRITE_TAC[maximal_cohen_macaulay_module] THEN
  SUBGOAL_THEN `(@m. maximal_ideal r m) = (m:A->bool)` SUBST1_TAC THENL
   [ASM_MESON_TAC[local_ring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `M:B group#(A->B->B)`]
    MODULE_DEPTH_LE_MODULE_KRULL_DIM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`] MODULE_KRULL_DIM_LE) THEN
  ASM_SIMP_TAC[FINITE_KRULL_DIM_NOETHERIAN_LOCAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `m:A->bool`]
    MODULE_DEPTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:A list` o CONJUNCT1) THEN
  ANTS_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  ASM_REWRITE_TAC[module_regular_sequence] THEN
  MP_TAC(ISPECL [`l:A list`; `r:A ring`; `m:A->bool`;
                 `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`;
                 `{group_id(FST(M:B group#(A->B->B)))}`]
    MODULE_SEQ_SPAN_PROPER) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN ASM_SIMP_TAC[SUBMODULE_TRIVIAL; PAIR] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(M:B group#(A->B->B))`;
                 `SND(M:B group#(A->B->B))`] SUBMODULE_TRIVIAL) THEN
  ASM_REWRITE_TAC[PAIR]);;

let MODULE_WEAKLY_REGULAR_FROM_RESTRICT_SCALARS = prove
 (`!r r' (h:A->C) G (e:C->B->B) n l.
        ring_homomorphism(r,r') h /\ ALL (\a. a IN ring_carrier r) l
        ==> (module_weakly_regular_from r (G,\a. e (h a)) n l <=>
             module_weakly_regular_from r' (G,e) n (MAP h l))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[module_weakly_regular_from; MAP; ALL] THEN
  X_GEN_TAC `n:B->bool` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> ONCE_REWRITE_TAC[MATCH_MP th
    (CONJ (ASSUME `ring_homomorphism(r:A ring,r':C ring) h`)
          (ASSUME `ALL (\a:A. a IN ring_carrier r) t`))]) THEN
  REWRITE_TAC[module_regular_mod] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let MODULE_WEAKLY_REGULAR_FROM_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) (M':C group#(A->C->C)) f n l.
        module r M /\ module r M' /\
        module_isomorphism r (M,M') f /\ n SUBSET group_carrier(FST M)
        ==> (module_weakly_regular_from r M n l <=>
             module_weakly_regular_from r M' (IMAGE f n) l)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`;
                       `G':C group`; `e':A->C->C`; `f:B->C`] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[module_weakly_regular_from] THEN
  X_GEN_TAC `n:B->bool` THEN
  REWRITE_TAC[module_isomorphism; module_homomorphism; GROUP_ISOMORPHISM] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(h:A) IN ring_carrier r` THENL
   [ALL_TAC; ASM_REWRITE_TAC[module_regular_mod]] THEN
  SUBGOAL_THEN
   `(!x y. x IN group_carrier G /\ y IN group_carrier G
           ==> (f:B->C) (group_mul G x y) = group_mul G' (f x) (f y)) /\
    (!z. z IN group_carrier G ==> (e:A->B->B) h z IN group_carrier G) /\
    (!z. z IN group_carrier G ==> f (e h z) = (e':A->C->C) h (f z)) /\
    (!z'. z' IN group_carrier G' ==> ?z. z IN group_carrier G /\ f z = z')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[group_homomorphism];
      ASM_SMT_TAC[MODULE_SMUL];
      ASM_MESON_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:B->C)
      (group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G))) =
    group_setmul G' (IMAGE f n) (IMAGE ((e':A->C->C) h) (group_carrier G'))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_setmul; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`(f:B->C) x`; `(e':A->C->C) h ((f:B->C) z)`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[FUN_IN_IMAGE];
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM SET_TAC[];
        ASM_SMT_TAC[SUBSET]];
      X_GEN_TAC `y:B` THEN DISCH_TAC THEN X_GEN_TAC `w:C` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:C`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` (CONJUNCTS_THEN2 ASSUME_TAC
        (SUBST1_TAC o SYM))) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `group_mul G (y:B) ((e:A->B->B) h z)` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[SUBSET];
        REWRITE_TAC[IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [`y:B`; `(e:A->B->B) h z`] THEN
        ASM_SMT_TAC[FUN_IN_IMAGE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G)) SUBSET
    group_carrier G`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; group_setmul; FORALL_IN_GSPEC; FORALL_IN_IMAGE;
                IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    ASM_SMT_TAC[GROUP_MUL; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `group_setmul G n (IMAGE ((e:A->B->B) h) (group_carrier G))`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[module_isomorphism; module_homomorphism;
                    GROUP_ISOMORPHISM] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[module_regular_mod] THEN ASM_REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?z:B. z IN group_carrier G /\ (f:B->C) z = y`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    UNDISCH_TAC `!x. x IN group_carrier G /\ (e:A->B->B) h x IN n ==>
                 x IN n` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(e':A->C->C) h ((f:B->C) z) IN IMAGE f n` THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP (SPEC `z:B` th)
       (ASSUME `(z:B) IN group_carrier G`))]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(e:A->B->B) h z = x` (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `!x y. x IN group_carrier G /\ y IN group_carrier G /\
                       (f:B->C) x = f y ==> x = y` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM SET_TAC[]];
    X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:B->C) z IN IMAGE f n` MP_TAC THENL
     [UNDISCH_TAC `!x. x IN group_carrier G' /\ (e':A->C->C) h x IN IMAGE f n
                       ==> x IN IMAGE (f:B->C) n` THEN
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_ASSUM((fun th -> REWRITE_TAC[GSYM(MATCH_MP (SPEC `z:B` th)
         (ASSUME `(z:B) IN group_carrier G`))]) o
         check (fun th -> can (find_term ((=) `e':A->C->C`)) (concl th) &&
                          is_forall(concl th))) THEN
      CONJ_TAC THENL [ASM SET_TAC[]; MATCH_MP_TAC FUN_IN_IMAGE THEN
                      ASM_REWRITE_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(z:B) = x` (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC `!x y. x IN group_carrier G /\ y IN group_carrier G /\
                         (f:B->C) x = f y ==> x = y` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]]);;

let MODULE_WEAKLY_REGULAR_FROM_FREE_MODULE = prove
 (`!r (k:K->bool) j (l:A list).
        ring_ideal r j /\ ALL (\a. a IN ring_carrier r) l /\
        module_weakly_regular_from r (ring_module r) j l
        ==> module_weakly_regular_from r (free_module r k)
              (module_ideal_product r (free_module r k) j
                 (group_carrier(FST(free_module r k)))) l`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[module_weakly_regular_from; ALL] THEN
  X_GEN_TAC `j:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_setmul (FST(ring_module r)) j
      (IMAGE (SND(ring_module r) (h:A)) (group_carrier(FST(ring_module r)))) =
    ideal_generated r (j UNION {h})`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MP_TAC(ISPECL [`r:A ring`; `FST(ring_module(r:A ring))`;
                   `SND(ring_module(r:A ring))`; `j:A->bool`; `[h:A]`]
      MODULE_SEQ_SPAN_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[PAIR; MODULE_RING_MODULE; ALL; set_of_list] THEN
    REWRITE_TAC[module_seq_span; MODULE_IDEAL_PRODUCT_RING_MODULE] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN
    ASM_SIMP_TAC[IDEAL_PROD_CARRIER; RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `FST(free_module (r:A ring) (k:K->bool))`;
                 `SND(free_module (r:A ring) (k:K->bool))`;
                 `j:A->bool`; `[h:A]`]
      MODULE_SEQ_SPAN_IDEAL_PRODUCT) THEN
  ASM_REWRITE_TAC[PAIR; MODULE_FREE_MODULE; ALL; set_of_list] THEN
  REWRITE_TAC[module_seq_span] THEN DISCH_THEN SUBST1_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]] THEN
  UNDISCH_TAC `module_regular_mod r (ring_module r) j (h:A)` THEN
  REWRITE_TAC[module_regular_mod] THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE] THEN
  REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; FREE_MODULE; IN_ELIM_THM] THEN
  DISCH_TAC THEN X_GEN_TAC `x:K->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:K->bool`; `x:K->A`; `i:K`]
    FREE_MODULE_COORDINATE) THEN
  ASM_REWRITE_TAC[FREE_MODULE]);;

let MODULE_BASIS_IDEAL_PRODUCT = prove
 (`!r (M:B group#(A->B->B)) E j (c:B->A).
        module r M /\ FINITE E /\ module_basis r M E /\ ring_ideal r j /\
        (!x. x IN E ==> c x IN ring_carrier r)
        ==> (group_sum (FST M) E (\x. SND M (c x) x) IN
             module_ideal_product r M j (group_carrier(FST M)) <=>
             !x. x IN E ==> c x IN j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `M:B group#(A->B->B)`; `E:B->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `th = \c:B->A. group_sum (FST(M:B group#(A->B->B))) E
                              (\x. SND M (c x) x)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_sum (FST M) E (\x. SND M (c x) x) =
    (th:(B->A)->B) (RESTRICTION E c)`
  SUBST1_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (E:B->bool)`;
                 `M:B group#(A->B->B)`; `th:(B->A)->B`; `j:A->bool`;
                 `group_carrier(FST(free_module (r:A ring) (E:B->bool)))`]
    MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; MODULE_ISOMORPHISM_IMP_HOMOMORPHISM;
               RING_IDEAL_IMP_SUBSET; SUBSET_REFL] THEN
  SUBGOAL_THEN
   `IMAGE (th:(B->A)->B) (group_carrier(FST(free_module r E))) =
    group_carrier(FST(M:B group#(A->B->B))) /\
    (!x y. x IN group_carrier(FST(free_module r E)) /\
           y IN group_carrier(FST(free_module r E)) /\ th x = th y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_isomorphism r (free_module r E,M) (th:(B->A)->B)` THEN
    REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE] THEN
  SUBGOAL_THEN `RESTRICTION E (c:B->A) IN group_carrier(FST(free_module r E))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICTION_IN_FREE_MODULE]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:B->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `RESTRICTION E (c:B->A) = y` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[RESTRICTION]) THEN ASM_MESON_TAC[]];
    DISCH_TAC THEN EXISTS_TAC `RESTRICTION E (c:B->A)` THEN
    ASM_SIMP_TAC[RESTRICTION]]);;

let MODULE_BASIS_RING_EPIMORPHISM = prove
 (`!(R:R ring) (Tr:U ring) (u:R->U) (G:X group) e eT s.
        module R (G,e) /\ module Tr (G,eT) /\ ring_epimorphism(R,Tr) u /\
        (!x m. x IN ring_carrier R /\ m IN group_carrier G
               ==> eT (u x) m = e x m) /\
        module_basis R (G,e) s
        ==> module_basis Tr (G,eT) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_basis]) THEN
  REWRITE_TAC[module_basis] THEN CONJ_TAC THENL
   [(UNDISCH_TAC `module_independent R (G:X group,e:R->X->X) s` THEN
  REWRITE_TAC[module_independent] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`t:X->bool`; `c:X->U`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?c':X->R. !x. x IN t ==> c' x IN ring_carrier R /\ (u:R->U) (c' x) = c x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_epimorphism(R:R ring,Tr:U ring) u` THEN
    REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `(c:X->U) x` o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`t:X->bool`; `c':X->R`] o
    check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ring_0(R:R ring)`)) (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `group_sum G t (\x. (eT:U->X->X) ((c:X->U) x) x) =
                 group_id G` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:X) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `!x m. x IN ring_carrier R /\ m IN group_carrier G
                       ==> (eT:U->X->X) ((u:R->U) x) m = (e:R->X->X) x m` THEN
    DISCH_THEN(MP_TAC o SPECL [`(c':X->R) x`; `x:X`]) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:X->U) x = (u:R->U) ((c':X->R) x)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `ring_epimorphism(R:R ring,Tr:U ring) u` THEN
  SIMP_TAC[ring_epimorphism; ring_homomorphism]) THEN (STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `(u:R->U) ((c':X->R) x)` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN
    UNDISCH_TAC `!x. x IN t ==> (c':X->R) x IN ring_carrier R /\
                                (u:R->U) (c' x) = (c:X->U) x` THEN
    DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `(c':X->R) x = ring_0 R` SUBST1_TAC THENL
     [UNDISCH_TAC `!x. x IN t ==> (c':X->R) x = ring_0 R` THEN
      DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_SIMP_TAC[MODULE_SPAN_SUBSET] THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
    REWRITE_TAC[MODULE_SPAN_SUPERSET_GEN] THEN
    MP_TAC(ISPECL [`Tr:U ring`; `(G:X group,eT:U->X->X)`; `s:X->bool`]
      SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`a:R`; `x:X`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:X) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[MODULE_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(MP (SPECL [`a:R`; `x:X`] th)
       (CONJ (ASSUME `(a:R) IN ring_carrier R`)
        (ASSUME `(x:X) IN group_carrier G`)))]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM;
                  RING_HOMOMORPHISM_IN_CARRIER]]);;

let MODULE_HOMOMORPHISM_FREE_MODULE_IDEAL_PRODUCT = prove
 (`!r (k:K->bool) (M:B group#(A->B->B)) (f:(K->A)->B) j j' c.
        module r M /\
        module_homomorphism r (free_module r k,M) f /\
        IMAGE f (group_carrier(FST(free_module r k))) = group_carrier(FST M) /\
        ring_ideal r j' /\ j SUBSET j' /\
        (!c. c IN group_carrier(FST(free_module r k)) /\
             f c = group_id(FST M)
             ==> !i. i IN k ==> c i IN j) /\
        c IN group_carrier(FST(free_module r k))
        ==> (f c IN module_ideal_product r M j' (group_carrier(FST M)) <=>
             !i. i IN k ==> c i IN j')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `free_module (r:A ring) (k:K->bool)`;
                 `M:B group#(A->B->B)`; `f:(K->A)->B`; `j':A->bool`;
                 `group_carrier(FST(free_module (r:A ring) (k:K->bool)))`]
    MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; RING_IDEAL_IMP_SUBSET; SUBSET_REFL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:K->A` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_div (FST(free_module (r:A ring) (k:K->bool))) c y`) THEN
    FIRST_ASSUM(ASSUME_TAC o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
    ASM_SIMP_TAC[GROUP_DIV; GROUP_DIV_REFL] THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN
      ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FUN_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[FREE_MODULE_INV_DIV] THEN
    DISCH_TAC THEN X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:K`) THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(c:K->A) i IN ring_carrier r /\ (y:K->A) i IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[FREE_MODULE_COORDINATE]; ALL_TAC] THEN
    SUBGOAL_THEN `(c:K->A) i = ring_add r (ring_sub r (c i) (y i)) (y i)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(c:K->A) i IN ring_carrier r` THEN
      UNDISCH_TAC `(y:K->A) i IN ring_carrier r` THEN RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM SET_TAC[]];
    DISCH_TAC THEN EXISTS_TAC `c:K->A` THEN ASM_REWRITE_TAC[]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_TRIVIAL_KERNEL = prove
 (`!r (k:K->bool) (M:B group#(A->B->B)) (f:(K->A)->B).
        module r M /\ module_homomorphism r (free_module r k,M) f /\
        IMAGE f (group_carrier(FST(free_module r k))) = group_carrier(FST M) /\
        (!c. c IN group_carrier(FST(free_module r k)) /\ f c = group_id(FST M)
             ==> !i. i IN k ==> c i IN {ring_0 r})
        ==> module_isomorphism r (free_module r k,M) f`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[group_epimorphism; GROUP_MONOMORPHISM_ALT] THEN
  X_GEN_TAC `c:K->A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:K->A`) THEN ASM_REWRITE_TAC[IN_SING] THEN
  DISCH_TAC THEN
  UNDISCH_TAC `(c:K->A) IN group_carrier(FST(free_module r (k:K->bool)))` THEN
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP;
              IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM] THEN
  STRIP_TAC THEN X_GEN_TAC `i:K` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let MODULE_BASIS_INDEXED_ISOMORPHISM = prove
 (`!r (M:B group#(A->B->B)) s.
        module r M /\ FINITE s /\ module_basis r M s
        ==> ?e. (!i. i < CARD s ==> e i IN group_carrier(FST M)) /\
                module_isomorphism r (free_module r {i:num | i < CARD s},M)
                  (\a. group_sum (FST M) {i:num | i < CARD s}
                         (\i. SND M (a i) (e i)))`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `G:B group`; `e:A->B->B`; `s:B->bool`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`{i:num | i < CARD(s:B->bool)}`; `s:B->bool`]
    CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->B` (X_CHOOSE_THEN `g:B->num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(s:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_INDEPENDENT_IMP_SUBSET THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
    ASM_MESON_TAC[module_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:B group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:num->B) {i:num | i < CARD(s:B->bool)} = s`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. group_sum G s (\y. (e:A->B->B) ((c:B->A) y) y) =
        group_sum G {i:num | i < CARD(s:B->bool)}
          (\i. e (c ((f:num->B) i)) (f i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL [`G:B group`; `f:num->B`; `\y. (e:A->B->B) ((c:B->A) y) y`;
                   `{i:num | i < CARD(s:B->bool)}`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  EXISTS_TAC `f:num->B` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_FREE_MODULE_TRIVIAL_KERNEL THEN
  ASM_REWRITE_TAC[FST; SND] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `s:B->bool`; `x:B`]
      MODULE_BASIS_COORDINATES) THEN
    ASM_REWRITE_TAC[FST; SND] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `RESTRICTION {i:num | i < CARD(s:B->bool)}
        (\i. (c:B->A) ((f:num->B) i))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < CARD(s:B->bool) ==> (a:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < CARD(s:B->bool)}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN s ==> (a:num->A) ((g:B->num) y) = ring_0 r`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [module_independent] o
      CONJUNCT1 o GEN_REWRITE_RULE I [module_basis] o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "module_basis"
        with Failure _ -> false)) THEN
    DISCH_THEN(MP_TAC o
               SPECL [`s:B->bool`; `\y. (a:num->A) ((g:B->num) y)`]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBSET_REFL] THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      rhs(concl th) = `group_id (G:B group)` then
      MP_TAC(BETA_RULE th) else failwith "no") THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ASM_SMT_TAC[]]);;

let MODULE_IDEAL_PRODUCT_TWISTED_GENERATED = prove
 (`!r (G:B group) (e:A->B->B) (h:A->A) g.
        module r (G,e) /\ ring_homomorphism(r,r) h /\ g SUBSET ring_carrier r
        ==> module_ideal_product r (G,e) (ideal_generated r (IMAGE h g))
              (group_carrier G) =
            module_ideal_product r (G,\a. e (h a)) (ideal_generated r g)
              (group_carrier G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (G:B group,(\a. (e:A->B->B) ((h:A->A) a)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->A) a IN ring_carrier r`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `Rt = module_ideal_product r (G:B group,(\a. (e:A->B->B) ((h:A->A) a)))
           (ideal_generated r g) (group_carrier G)` THEN
  SUBGOAL_THEN
   `submodule r (G:B group,(\a. (e:A->B->B) ((h:A->A) a))) Rt`
  ASSUME_TAC THENL
   [EXPAND_TAC "Rt" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b x. b IN ring_carrier r /\ x IN Rt ==> (e:A->B->B) b x IN Rt`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `(G:B group,(\a. (e:A->B->B) ((h:A->A) a)))`;
      `(G:B group,(\a. (e:A->B->B) ((h:A->A) a)))`; `(e:A->B->B) b`;
      `ideal_generated r (g:A->bool)`; `group_carrier G:B->bool`]
     MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[IDEAL_GENERATED_SUBSET; SUBSET_REFL; FST] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN CONJ_TAC THENL
       [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        MODULE_ASM_SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(h:A->A) a IN ring_carrier r` ASSUME_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r b ((h:A->A) a)) y` THEN
        CONJ_TAC THENL [CONV_TAC SYM_CONV THEN MODULE_ASM_SIMP_TAC[];
                        ALL_TAC] THEN
        TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r ((h:A->A) a) b) y` THEN
        CONJ_TAC THENL
         [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
          ASM_REWRITE_TAC[];
          MODULE_ASM_SIMP_TAC[]]];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(e:A->B->B) b x IN IMAGE (e b)
                    (module_ideal_product r (G,(\a. e ((h:A->A) a)))
                      (ideal_generated r g) (group_carrier G))`
    MP_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x IN s ==> (x:B) IN t`) THEN
    EXPAND_TAC "Rt" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MODULE_ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `submodule r (G:B group,(e:A->B->B)) Rt` ASSUME_TAC THENL
   [REWRITE_TAC[submodule] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `Lt = module_ideal_product r (G:B group,(e:A->B->B))
           (ideal_generated r (IMAGE (h:A->A) g)) (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G:B group,(e:A->B->B)) Lt` ASSUME_TAC THENL
   [EXPAND_TAC "Lt" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [EXPAND_TAC "Lt" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ideal_generated r (IMAGE (h:A->A) g) SUBSET
      {a | a IN ring_carrier r /\ !x:B. x IN group_carrier G ==>
       (e:A->B->B) a x IN Rt}`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      EXPAND_TAC "Rt" THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `(\a. (e:A->B->B) ((h:A->A) a))`;
                     `ideal_generated r (g:A->bool)`;
                     `group_carrier G:B->bool`; `a:A`; `x:B`]
        MODULE_IDEAL_PRODUCT_INC) THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[IN_SUBGROUP_ID; SUBMODULE_IMP_SUBGROUP];
        X_GEN_TAC `a:A` THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
        MODULE_ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[IN_SUBGROUP_INV; SUBMODULE_IMP_SUBGROUP];
        MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[] THEN
        ASM_SMT_TAC[IN_SUBGROUP_MUL; SUBMODULE_IMP_SUBGROUP];
        MAP_EVERY X_GEN_TAC [`b:A`; `a:A`] THEN STRIP_TAC THEN
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN MODULE_ASM_SIMP_TAC[]]];
    EXPAND_TAC "Rt" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN ASM_SMT_TAC[submodule];
      MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN STRIP_TAC THEN
      EXPAND_TAC "Lt" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
      MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `IMAGE (h:A->A) (ideal_generated r g)` THEN
      ASM_SIMP_TAC[IDEAL_GENERATED_BY_HOMOMORPHIC_IMAGE; FUN_IN_IMAGE]]]);;

let SUBMODULE_TWISTED_MODULE_IDEAL_PRODUCT = prove
 (`!r (G:B group) (e:A->B->B) (h:A->A) j.
        module r (G,e) /\ ring_homomorphism(r,r) h /\ j SUBSET ring_carrier r
        ==> submodule r (G,e)
             (module_ideal_product r (G,\a. e (h a)) j (group_carrier G))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module r (G:B group,(\a. (e:A->B->B) ((h:A->A) a)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (h:A->A) a IN ring_carrier r`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ABBREV_TAC
   `Rt = module_ideal_product r (G:B group,(\a. (e:A->B->B) ((h:A->A) a)))
           j (group_carrier G)` THEN
  SUBGOAL_THEN `submodule r (G:B group,(\a. (e:A->B->B) ((h:A->A) a))) Rt`
  ASSUME_TAC THENL
   [EXPAND_TAC "Rt" THEN ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `x:B`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `(G:B group,(\a. (e:A->B->B) ((h:A->A) a)))`;
    `(G:B group,(\a. (e:A->B->B) ((h:A->A) a)))`; `(e:A->B->B) b`;
    `j:A->bool`; `group_carrier G:B->bool`]
   MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; FST] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN CONJ_TAC THENL
     [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      MODULE_ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:A`; `y:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(h:A->A) a IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r b ((h:A->A) a)) y` THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV THEN MODULE_ASM_SIMP_TAC[];
                      ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r ((h:A->A) a) b) y` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
        ASM_REWRITE_TAC[];
        MODULE_ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(e:A->B->B) b x IN IMAGE (e b)
                  (module_ideal_product r (G,(\a. e ((h:A->A) a)))
                    j (group_carrier G))`
  MP_TAC THENL
   [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x IN s ==> (x:B) IN t`) THEN
  EXPAND_TAC "Rt" THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MODULE_ASM_SIMP_TAC[]);;

let TWISTED_COORDINATE_CALCULUS = prove
 (`!B (N:Y group#(A->Y->Y)) (ph:A->A) (k:num->bool) J (th:(num->A)->Y) crd.
        module B N /\ ring_homomorphism(B,B) ph /\ ring_ideal B J /\
        module_homomorphism B (free_module B k,(FST N,\a. SND N (ph a))) th /\
        (!c. c IN group_carrier(FST(free_module B k)) /\ th c = group_id(FST N)
             ==> !i. i IN k ==> c i IN J) /\
        (!x. x IN group_carrier(FST N)
             ==> crd x IN group_carrier(FST(free_module B k)) /\ th(crd x) = x)
        ==> (!f c. f IN ring_carrier B /\
                   c IN group_carrier(FST(free_module B k))
                   ==> crd(SND N f (th c)) IN
                       group_carrier(FST(free_module B k))) /\
            (!f c c'. f IN ring_carrier B /\
                      c IN group_carrier(FST(free_module B k)) /\
                      c' IN group_carrier(FST(free_module B k))
                      ==> !i. i IN k
                              ==> ring_sub B
                                   (crd(SND N f
                                     (th(group_mul (FST(free_module B
                                                        k)) c c'))) i)
                                   (ring_add B (crd(SND N f (th c)) i)
                                               (crd(SND N f (th c'))
                                                i)) IN J) /\
            (!f g c. f IN ring_carrier B /\ g IN ring_carrier B /\
                     c IN group_carrier(FST(free_module B k))
                     ==> !i. i IN k
                             ==> ring_sub B
                                  (crd(SND N (ring_add B f g) (th c)) i)
                                  (ring_add B (crd(SND N f (th c)) i)
                                              (crd(SND N g (th c)) i)) IN J) /\
            (!f g c. f IN ring_carrier B /\ g IN ring_carrier B /\
                     c IN group_carrier(FST(free_module B k))
                     ==> !i. i IN k
                             ==> ring_sub B
                                  (crd(SND N (ring_mul B f g) (th c)) i)
                                  (crd(SND N f (th(crd(SND N g (th c))))) i)
                                 IN J) /\
            (!c. c IN group_carrier(FST(free_module B k))
                 ==> !i. i IN k
                         ==> ring_sub B (crd(SND N (ring_1 B) (th c)) i) (c i)
                             IN J) /\
            (!a c. a IN ring_carrier B /\
                   c IN group_carrier(FST(free_module B k))
                   ==> !i. i IN k
                           ==> ring_sub B (crd(SND N (ph a) (th c)) i)
                                          (ring_mul B a (c i)) IN J)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(FST(free_module (B:A ring) k))
        ==> (th:(num->A)->Y) c IN group_carrier(FST(N:Y group#(A->Y->Y)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a c. a IN ring_carrier B /\ c IN
    group_carrier(FST(free_module (B:A ring) k))
          ==> (th:(num->A)->Y) (SND(free_module (B:A ring) k) a c) =
              SND (N:Y group#(A->Y->Y)) ((ph:A->A) a) (th c)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `module_homomorphism B
      (free_module (B:A ring) k,
       (FST N,\a. SND (N:Y group#(A->Y->Y)) ((ph:A->A) a)))
                          (th:(num->A)->Y)` THEN
    SIMP_TAC[MODULE_HOMOMORPHISM_GEN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN group_carrier(FST(free_module (B:A ring) k)) /\
          v IN group_carrier(FST(free_module (B:A ring) k)) /\
          (th:(num->A)->Y) u = th v
          ==> !i. i IN k ==> ring_sub B ((u:num->A) i) (v i) IN J`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_div (FST(free_module (B:A ring) k)) (u:num->A) v` o check (fun t ->
       can (find_term (fun x -> try fst(dest_const x) = "group_id"
                                with Failure _ -> false)) (concl t) &&
       is_forall(concl t))) THEN
    FIRST_ASSUM((fun t -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV t;
      GROUP_DIV; GROUP_DIV_REFL]) o check (fun t ->
        fst(dest_const(fst(strip_comb(concl t)))) = "group_homomorphism")) THEN
    REWRITE_TAC[FREE_MODULE_INV_DIV] THEN MATCH_MP_TAC MONO_FORALL THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `(i:num) IN k` THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f c. f IN ring_carrier B /\ c IN
    group_carrier(FST(free_module (B:A ring) k))
          ==> SND (N:Y group#(A->Y->Y)) f ((th:(num->A)->Y) c) IN
              group_carrier(FST(N:Y group#(A->Y->Y)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`B:A ring`; `FST(N:Y group#(A->Y->Y))`;
                   `SND(N:Y group#(A->Y->Y))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(N:Y group#(A->Y->Y)))
        ==> !i. i IN k ==> (crd:Y->num->A) x i IN ring_carrier B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `k:num->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:A ring`; `FST(N:Y group#(A->Y->Y))`;
                 `SND(N:Y group#(A->Y->Y))`] MODULE_SMUL_MUL) THEN
  MP_TAC(ISPECL [`B:A ring`; `FST(N:Y group#(A->Y->Y))`;
                 `SND(N:Y group#(A->Y->Y))`] MODULE_ADD_SMUL) THEN
  MP_TAC(ISPECL [`B:A ring`; `FST(N:Y group#(A->Y->Y))`;
                 `SND(N:Y group#(A->Y->Y))`] MODULE_MUL_SMUL) THEN
  MP_TAC(ISPECL [`B:A ring`; `FST(N:Y group#(A->Y->Y))`;
                 `SND(N:Y group#(A->Y->Y))`] MODULE_1_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`f:A`; `c:num->A`; `c':num->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(crd:Y->num->A) (SND (N:Y group#(A->Y->Y)) f ((th:(num->A)->Y)
         (group_mul (FST(free_module (B:A ring) k)) c c')))`;
      `group_mul (FST(free_module (B:A ring) k))
         ((crd:Y->num->A) (SND (N:Y group#(A->Y->Y)) f ((th:(num->A)->Y) c)))
         (crd (SND (N:Y group#(A->Y->Y)) f (th c')))`]
     (ASSUME `!u v. u IN group_carrier(FST(free_module (B:A ring) k)) /\
                    v IN group_carrier(FST(free_module (B:A ring) k)) /\
                    (th:(num->A)->Y) u = th v
                    ==> !i. i IN k ==> ring_sub B ((u:num->A) i)
                      (v i) IN J`)) THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN
    FIRST_ASSUM((fun t -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL t;
      GROUP_MUL]) o check (fun t ->
        fst(dest_const(fst(strip_comb(concl t)))) = "group_homomorphism")) THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`f:A`; `g:A`; `c:num->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(crd:Y->num->A)
       (SND (N:Y group#(A->Y->Y)) (ring_add B f g) ((th:(num->A)->Y) c))`;
      `group_mul (FST(free_module (B:A ring) k))
         ((crd:Y->num->A) (SND (N:Y group#(A->Y->Y)) f ((th:(num->A)->Y) c)))
         (crd (SND (N:Y group#(A->Y->Y)) g (th c)))`]
     (ASSUME `!u v. u IN group_carrier(FST(free_module (B:A ring) k)) /\
                    v IN group_carrier(FST(free_module (B:A ring) k)) /\
                    (th:(num->A)->Y) u = th v
                    ==> !i. i IN k ==> ring_sub B ((u:num->A) i)
                      (v i) IN J`)) THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_ADD] THEN
    FIRST_ASSUM((fun t -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL t;
      GROUP_MUL]) o check (fun t ->
        fst(dest_const(fst(strip_comb(concl t)))) = "group_homomorphism")) THEN
    REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
    SIMP_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`f:A`; `g:A`; `c:num->A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(crd:Y->num->A)
       (SND (N:Y group#(A->Y->Y)) (ring_mul B f g) ((th:(num->A)->Y) c))`;
      `(crd:Y->num->A)
       (SND (N:Y group#(A->Y->Y)) f
        ((th:(num->A)->Y) (crd (SND (N:Y group#(A->Y->Y)) g (th c)))))`]
     (ASSUME `!u v. u IN group_carrier(FST(free_module (B:A ring) k)) /\
                    v IN group_carrier(FST(free_module (B:A ring) k)) /\
                    (th:(num->A)->Y) u = th v
                    ==> !i. i IN k ==> ring_sub B ((u:num->A) i)
                      (v i) IN J`)) THEN
    ASM_SIMP_TAC[RING_MUL];
    X_GEN_TAC `c:num->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(crd:Y->num->A)
       (SND (N:Y group#(A->Y->Y)) (ring_1 B) ((th:(num->A)->Y) c))`; `c:num->A`]
     (ASSUME `!u v. u IN group_carrier(FST(free_module (B:A ring) k)) /\
                    v IN group_carrier(FST(free_module (B:A ring) k)) /\
                    (th:(num->A)->Y) u = th v
                    ==> !i. i IN k ==> ring_sub B ((u:num->A) i)
                      (v i) IN J`)) THEN
    ASM_SIMP_TAC[RING_1];
    MAP_EVERY X_GEN_TAC [`a:A`; `c:num->A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(ph:A->A) a IN ring_carrier B` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(crd:Y->num->A)
       (SND (N:Y group#(A->Y->Y)) ((ph:A->A) a) ((th:(num->A)->Y) c))`;
      `SND(free_module (B:A ring) k) (a:A) (c:num->A)`]
     (ASSUME `!u v. u IN group_carrier(FST(free_module (B:A ring) k)) /\
                    v IN group_carrier(FST(free_module (B:A ring) k)) /\
                    (th:(num->A)->Y) u = th v
                    ==> !i. i IN k ==> ring_sub B ((u:num->A) i)
                      (v i) IN J`)) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`B:A ring`; `FST(free_module (B:A ring) (k:num->bool))`;
                   `SND(free_module (B:A ring) (k:num->bool))`]
                     MODULE_SMUL) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun t -> ASM_SIMP_TAC[t]) THEN
    REWRITE_TAC[FREE_MODULE] THEN SIMP_TAC[RESTRICTION]]);;

let MODULE_IDEAL_POW_SUBSET_FINITE_REPRESENTATIVES = prove
 (`!r m (M:B group#(A->B->B)) s t.
        local_ring r /\ maximal_ideal r m /\ module r M /\ submodule r M s /\
        FINITE t /\ t SUBSET group_carrier(FST M) /\
        (!x. x IN group_carrier(FST M)
             ==> ?y. y IN t /\ group_div (FST M) x y IN s)
        ==> module_ideal_pow r M m (CARD t) SUBSET s`,
  REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`r:A ring`; `m:A->bool`; `G:B group`; `e:A->B->B`;
                       `s:B->bool`; `t:B->bool`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC
   `S = \i. group_setmul G s (module_ideal_pow r (G,e:A->B->B) m i)` THEN
  SUBGOAL_THEN
   `(!i. submodule r (G,e:A->B->B) (S i)) /\
    (!i. (s:B->bool) SUBSET S i) /\
    (!i. module_ideal_pow r (G,e:A->B->B) m i SUBSET S i) /\
    (!i. S(SUC i) SUBSET (S:num->B->bool) i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW];
      REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`x:B`; `group_id G:B`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_ID THEN
        MATCH_MP_TAC SUBMODULE_IMP_SUBGROUP THEN
        MAP_EVERY EXISTS_TAC [`r:A ring`; `e:A->B->B`] THEN
        ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_RID THEN
        ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]];
      REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN X_GEN_TAC `x:B` THEN
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`group_id G:B`; `x:B`] THEN
      ASM_SIMP_TAC[IN_SUBGROUP_ID] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
      ASM_MESON_TAC[SUBMODULE_MODULE_IDEAL_POW; SUBMODULE_IMP_SUBSET;
                    SUBSET];
      MATCH_MP_TAC GROUP_SETMUL_MONO THEN REWRITE_TAC[SUBSET_REFL] THEN
      MATCH_MP_TAC MODULE_IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\i. {y:B | y IN t /\ y IN (S:num->B->bool) i}`
    DECREASING_FINITE_SETS_STABILIZE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:B->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      GEN_TAC THEN UNDISCH_TAC `!i. (S:num->B->bool)(SUC i) SUBSET S i` THEN
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?bt:B->bool. bt = {y | y IN t /\ y IN (S:num->B->bool) i}`
  (X_CHOOSE_TAC `bt:B->bool`) THENL [MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(bt:B->bool) /\ bt SUBSET group_carrier G /\
    bt SUBSET (S:num->B->bool) i`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:B->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {y:B | y IN t /\ y IN (S:num->B->bool) 0} <= CARD(t:B->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN (S:num->B->bool) i ==> ?y. y IN bt /\ group_div G x y IN s`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC
     `!x:B. x IN group_carrier G ==> ?y. y IN t /\ group_div G x y IN s` THEN
    DISCH_THEN(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `(y:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `y = group_mul G (group_inv G (group_div G x y)) (x:B)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[GROUP_RULE
       `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
                  ==> y = group_mul G (group_inv G (group_div G x y)) x`];
      SUBGOAL_THEN `((S:num->B->bool) i) subgroup_of G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP]; ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `!i. (s:B->bool) SUBSET (S:num->B->bool) i` THEN
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:num->B->bool) i SUBSET S(SUC i)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o
      check (fun th -> can (find_term ((=) `bt:B->bool`)) (concl th) &&
                       is_forall(concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:B) IN (S:num->B->bool)(SUC i)` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:B) IN bt` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `{y:B | y IN t /\ y IN (S:num->B->bool) (SUC i)} =
        {y | y IN t /\ y IN S i}` THEN
      SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `x = group_mul G (group_div G x y) (y:B)` SUBST1_TAC THENL
     [ASM_SMT_TAC[GROUP_RULE
       `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
                  ==> x = group_mul G (group_div G x y) y`];
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN
      ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; SUBSET]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `bt:B->bool`)) THEN
  SUBGOAL_THEN
   `(S:num->B->bool) i SUBSET
    group_setmul G s (module_span r (G,e:A->B->B) bt)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_GROUP_SETMUL] THEN X_GEN_TAC `x:B` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o
      check (fun th -> can (find_term ((=) `bt:B->bool`)) (concl th) &&
                       is_forall(concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`group_div G x (y:B)`; `y:B`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t x:B. s SUBSET t /\ x IN s ==> x IN t`) THEN
      EXISTS_TAC `bt:B->bool` THEN ASM_SIMP_TAC[MODULE_SPAN_SUPERSET];
      MATCH_MP_TAC(GROUP_RULE
       `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
                  ==> x = group_mul G (group_div G x y) y`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e:A->B->B) bt SUBSET (S:num->B->bool) i`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (G,e:A->B->B) (module_span r (G,e) bt) /\
    submodule r (G,e:A->B->B)
      (module_ideal_product r (G,e) m (module_span r (G,e) bt))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBMODULE_MODULE_SPAN; SUBMODULE_MODULE_IDEAL_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e:A->B->B) m
      (group_setmul G s (module_span r (G,e) bt)) SUBSET
    group_setmul G s (module_ideal_product r (G,e) m (module_span r (G,e) bt))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MINIMAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBMODULE_GROUP_SETMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `x:B`] THEN
    REWRITE_TAC[IN_GROUP_SETMUL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:B) IN group_carrier G /\ (w:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`(e:A->B->B) a u`; `(e:A->B->B) a w`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[submodule];
      MATCH_MP_TAC MODULE_IDEAL_PRODUCT_INC THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN MODULE_ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product r (G,e:A->B->B) m (module_ideal_pow r (G,e) m i)
    SUBSET group_setmul G s
             (module_ideal_product r (G,e) m (module_span r (G,e) bt))`
  ASSUME_TAC THENL
   [TRANS_TAC SUBSET_TRANS
     `module_ideal_product r (G,e:A->B->B) m
        (group_setmul G s (module_span r (G,e) bt))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_SUBSET THEN
    TRANS_TAC SUBSET_TRANS `(S:num->B->bool) i` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_span r (G,e:A->B->B) bt SUBSET
    group_setmul G s
      (module_ideal_product r (G,e) m (module_span r (G,e) bt))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:B) IN (S:num->B->bool)(SUC i)` MP_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `(S:num->B->bool) i SUBSET S(SUC i)`)) THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `module_span r (G,e:A->B->B) bt SUBSET (S:num->B->bool) i`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "S" THEN ASM_SIMP_TAC[MODULE_IDEAL_POW_SUC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(v:B) IN group_setmul G s
        (module_ideal_product r (G,e:A->B->B) m (module_span r (G,e) bt))`
    MP_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `module_ideal_product r (G,e:A->B->B) m (module_ideal_pow r (G,e) m i)
        SUBSET group_setmul G s
             (module_ideal_product r (G,e) m (module_span r (G,e) bt))`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_GROUP_SETMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`group_mul G u (u':B)`; `q:B`] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_MUL] THEN
    SUBGOAL_THEN
     `(u:B) IN group_carrier G /\ (u':B) IN group_carrier G /\
      (q:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
        ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`;
                 `bt:B->bool`; `s:B->bool`]
    MODULE_DETERMINANT_TRICK_RELATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (a:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN m` ASSUME_TAC THENL
     [UNDISCH_TAC `m = {x:A | x IN ring_carrier r /\ ~ring_unit r x}` THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_1 r IN (m:A->bool)` MP_TAC THENL
     [SUBGOAL_THEN `ring_1 r = ring_sub r a (ring_sub r (a:A) (ring_1 r))`
      SUBST1_TAC THENL
       [UNDISCH_TAC `(a:A) IN ring_carrier r` THEN RING_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
      ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module_span r (G,e:A->B->B) bt SUBSET s` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `x = (e:A->B->B) (ring_inv r a) (e a x)` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(e:A->B->B) (ring_mul r (ring_inv r a) a) x` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_LINV] THEN MODULE_ASM_SIMP_TAC[];
        MODULE_ASM_SIMP_TAC[RING_INV]];
      UNDISCH_TAC `submodule r (G,e:A->B->B) s` THEN
      REWRITE_TAC[submodule] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S:num->B->bool) i SUBSET s` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(x:B) IN group_setmul G s (module_span r (G,e:A->B->B) bt)`
    MP_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `(S:num->B->bool) i SUBSET
        group_setmul G s (module_span r (G,e:A->B->B) bt)`)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_GROUP_SETMUL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME
       `module_span r (G,e:A->B->B) bt SUBSET s`)) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC SUBSET_TRANS `module_ideal_pow r (G,e:A->B->B) m i` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ASM SET_TAC[]]);;

let MODULE_CARD_COSETS_SPANNING = prove
 (`!(l:L ring) j (G:X group) (e:L->X->X) K n (v:num->X).
        ring_ideal l j /\ FINITE(ring_carrier(quotient_ring l j)) /\
        module l (G,e) /\ K subgroup_of G /\
        (!i. i < n ==> v i IN group_carrier G) /\
        (!x. x IN group_carrier G
             ==> ?a. a IN group_carrier(FST(free_module l {i:num | i < n})) /\
                     group_div G x
                       (group_sum G {i:num | i < n} (\i. e (a i) (v i)))
                       IN K) /\
        (!a. a IN group_carrier(FST(free_module l {i:num | i < n}))
             ==> (group_sum G {i:num | i < n} (\i. e (a i) (v i)) IN K <=>
                  !i. i < n ==> a i IN j))
        ==> CARD {right_coset G K x |x| x IN group_carrier G} =
            CARD(ring_carrier(quotient_ring l j)) EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `th = \a. group_sum (G:X group) {i:num | i < n}
               (\i. (e:L->X->X) (a i) ((v:num->X) i))` THEN
  SUBGOAL_THEN
   `group_homomorphism (FST(free_module l {i:num | i < n}),G:X group)
      (th:(num->L)->X)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) {i:num | i < n}`;
                   `(G:X group,e:L->X->X)`; `th:(num->L)->X`]
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "th" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(FST(free_module l {i:num | i < n}))
        ==> (th:(num->L)->X) a IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism")) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(FST(free_module l {i:num | i < n}))
        ==> !i. i < n ==> (a:num->L) i IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < n}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a a'. a IN group_carrier(FST(free_module l {i:num | i < n})) /\
           a' IN group_carrier(FST(free_module l {i:num | i < n}))
           ==> (right_coset G K ((th:(num->L)->X) a) =
                right_coset G K (th a') <=>
                !i. i < n ==> ring_sub l (a i) (a' i) IN (j:L->bool))`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:X group`; `K:X->bool`; `(th:(num->L)->X) a`;
                   `(th:(num->L)->X) a'`] RIGHT_COSET_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
                  REWRITE_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_DIV th)] THEN
      ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_DIV th)) THEN
    SUBGOAL_THEN
     `group_div G ((th:(num->L)->X) a) (th a') =
      th (group_div (FST(free_module l {i:num | i < n})) a a')`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (FST(free_module l {i:num | i < n})) a (a':num->L) IN
      group_carrier(FST(free_module l {i:num | i < n}))`
    ASSUME_TAC THENL
    [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "th" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `group_div (FST(free_module l {i:num | i < n})) a (a':num->L)` o
      check (fun th -> try let v,bod = dest_forall(concl th) in
                           is_imp bod && is_iff(rand bod)
                       with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FREE_MODULE_INV_DIV; RESTRICTION; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `S = ring_carrier(quotient_ring l (j:L->bool))` THEN
  ABBREV_TAC
   `FS = {C | (!i. i IN {i:num | i < n} ==> C i IN (S:(L->bool)->bool)) /\
              (!i. ~(i IN {i:num | i < n}) ==> C i = ARB)}` THEN
  ABBREV_TAC
   `rep = \C:num->L->bool.
    RESTRICTION {i:num | i < n} (\i. @x:L. x IN C i)` THEN
  SUBGOAL_THEN
   `!C. C IN FS
        ==> (rep:(num->L->bool)->num->L) C IN
            group_carrier(FST(free_module l {i:num | i < n})) /\
            !i. i < n ==> C i = ring_coset l j (rep C i)`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `C:num->L->bool` THEN EXPAND_TAC "FS" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. i < n ==> ?a. a IN ring_carrier l /\
                        (C:num->L->bool) i = ring_coset l j a`
    MP_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod && can (find_term ((=) `S:(L->bool)->bool`)) bod
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "S" THEN
      SIMP_TAC[QUOTIENT_RING_CARRIER; ASSUME `ring_ideal l (j:L->bool)`;
               IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
      DISCH_THEN(X_CHOOSE_TAC `a:num->L`)] THEN
    SUBGOAL_THEN
     `!i. i < n ==> (rep:(num->L->bool)->num->L) C i IN ring_carrier l /\
                    ring_sub l (rep C i) ((a:num->L) i) IN j`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN
      ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_COSET_CHOICE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "rep" THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "rep" THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`; `j:L->bool`;
                     `(rep:(num->L->bool)->num->L) C i`; `(a:num->L) i`]
        RING_COSET_EQ) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{right_coset G K x |x| x IN group_carrier G} =
    IMAGE (\C. right_coset G K
                 ((th:(num->L)->X) ((rep:(num->L->bool)->num->L) C)))
          FS`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_IMAGE] THEN
      X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:X` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod && is_exists(rand bod)
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->L` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `\i. if i < n then ring_coset l j ((a:num->L) i) else ARB` THEN
      SUBGOAL_THEN
       `(\i. if i < n then ring_coset l j ((a:num->L) i) else ARB) IN FS`
      ASSUME_TAC THENL
       [EXPAND_TAC "FS" THEN EXPAND_TAC "S" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        SIMP_TAC[QUOTIENT_RING_CARRIER; ASSUME `ring_ideal l (j:L->bool)`] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "rep" (MP_TAC o SPEC
        `\i. if i < n then ring_coset l j ((a:num->L) i) else ARB`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      TRANS_TAC EQ_TRANS `right_coset G K ((th:(num->L)->X) a)` THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`G:X group`; `K:X->bool`; `x:X`;
                       `(th:(num->L)->X) a`] RIGHT_COSET_EQ) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        UNDISCH_TAC
         `group_div (G:X group) x
            (group_sum G {i:num | i < n} (\i. (e:L->X->X) (a i) ((v:num->X) i)))
            IN K` THEN
        EXPAND_TAC "th" THEN REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "key" (fun th -> W(fun (asl,w) ->
        MP_TAC(SPECL [`a:num->L`;
                      `(rep:(num->L->bool)->num->L)
                         (\i. if i < n then ring_coset l j ((a:num->L) i)
                                else ARB)`] th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(rep:(num->L->bool)->num->L)
          (\i. if i < n then ring_coset l j ((a:num->L) i) else ARB) i IN
          ring_carrier l`
      ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:L ring`;
        `j:L->bool`;
        `(a:num->L) i`;
        `(rep:(num->L->bool)->num->L)
           (\i. if i < n then ring_coset l j ((a:num->L) i) else ARB) i`]
             RING_COSET_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_imp bod && is_eq(rand bod) &&
            can (find_term ((=) `rep:(num->L->bool)->num->L`)) (rand bod)
        with Failure _ -> false)) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `C:num->L->bool` THEN DISCH_TAC THEN
      EXISTS_TAC `(th:(num->L)->X) ((rep:(num->L->bool)->num->L) C)` THEN
      REWRITE_TAC[] THEN
      USE_THEN "rep" (MP_TAC o SPEC `C:num->L->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(S:(L->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(FS:(num->L->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "FS" THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  W(fun (asl,w) ->
      MP_TAC(PART_MATCH (lhand o rand) CARD_IMAGE_INJ (lhand w))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`C:num->L->bool`; `C':num->L->bool`] THEN
    STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `C:num->L->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "rep" (MP_TAC o SPEC `C':num->L->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "key" (MP_TAC o SPECL
      [`(rep:(num->L->bool)->num->L) C`;
       `(rep:(num->L->bool)->num->L) C'`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE)] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num < n` THENL
     [SUBST1_TAC(MP (SPEC `i:num` (ASSUME
        `!i. i < n ==> (C:num->L->bool) i =
                       ring_coset l j ((rep:(num->L->bool)->num->L) C i)`))
        (ASSUME `i:num < n`)) THEN
      SUBST1_TAC(MP (SPEC `i:num` (ASSUME
        `!i. i < n ==> (C':num->L->bool) i =
                       ring_coset l j ((rep:(num->L->bool)->num->L) C' i)`))
        (ASSUME `i:num < n`)) THEN
      MP_TAC(ISPECL [`l:L ring`; `j:L->bool`;
                     `(rep:(num->L->bool)->num->L) C i`;
                     `(rep:(num->L->bool)->num->L) C' i`] RING_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[];
      UNDISCH_TAC `(C:num->L->bool) IN FS` THEN
      UNDISCH_TAC `(C':num->L->bool) IN FS` THEN EXPAND_TAC "FS" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
      DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
                           MP_TAC th) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "FS" THEN
  ASM_SIMP_TAC[CARD_FUNSPACE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let MODULE_IDEAL_POW_GROUP_SUM = prove
 (`!r (G:B group) (e:A->B->B) j n (k:K->bool) a x.
        module r (G,e) /\
        (!i. i IN k ==> a i IN ideal_pow r j n /\ x i IN group_carrier G)
        ==> group_sum G k (\i. e (a i) (x i)) IN module_ideal_pow r (G,e) j n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:B. y IN module_ideal_pow r (G:B group,e:A->B->B) j n`;
                 `G:B group`; `k:K->bool`; `\i. (e:A->B->B) (a i) ((x:K->B) i)`]
    GROUP_SUM_CLOSED) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`; `n:num`]
    SUBMODULE_MODULE_IDEAL_POW) THEN
  ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_MUL] THEN
  X_GEN_TAC `i:K` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `(G:B group,e:A->B->B)`; `j:A->bool`; `n:num`;
                 `(a:K->A) i`; `(x:K->B) i`] MODULE_IDEAL_POW_INC) THEN
  ASM_SIMP_TAC[FST; SND]);;

let MODULE_IDEAL_POW_GROUP_SUM_DIV = prove
 (`!r (G:B group) (e:A->B->B) j n (k:K->bool) a a' x.
        module r (G,e) /\ FINITE k /\
        (!i. i IN k
             ==> a i IN ring_carrier r /\ a' i IN ring_carrier r /\
                 ring_sub r (a i) (a' i) IN ideal_pow r j n /\
                 x i IN group_carrier G)
        ==> group_div G (group_sum G k (\i. e (a i) (x i)))
                        (group_sum G k (\i. e (a' i) (x i))) IN
            module_ideal_pow r (G,e) j n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_sum G k (\i. (e:A->B->B) (a i) ((x:K->B) i)) =
    group_mul G (group_sum G k (\i. e (a' i) (x i)))
      (group_sum G k (\i. e (ring_sub r (a i) (a' i)) (x i)))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!i. i IN k
          ==> (e:A->B->B) (a i) ((x:K->B) i) =
              group_mul G (e (a' i) (x i)) (e (ring_sub r (a i) (a' i)) (x i))`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_ADD_SMUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_SUB]) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC(RING_RULE
       `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                  ==> ring_add r y (ring_sub r x y) = x`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) GROUP_SUM_MUL o rand o snd) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_SUB] THEN REWRITE_TAC[pairwise] THEN
      UNDISCH_TAC `abelian_group(G:B group)` THEN
      REWRITE_TAC[abelian_group] THEN STRIP_TAC THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_SUB];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G k (\i. (e:A->B->B) (ring_sub r (a i) (a' i)) ((x:K->B) i)) IN
    module_ideal_pow r (G,e) j n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_IDEAL_POW_GROUP_SUM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z:B. y IN group_carrier G /\ z IN group_carrier G
            ==> group_div G (group_mul G y z) y = z`
  (fun th -> ASM_SIMP_TAC[th; GROUP_SUM]) THEN
  UNDISCH_TAC `abelian_group(G:B group)` THEN
  REWRITE_TAC[abelian_group] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:B`; `z:B`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
              ==> group_div G (group_mul G y x) x = y`) THEN
  ASM_REWRITE_TAC[]);;

let SUBMODULE_GROUP_SUM_SMUL_DIV = prove
 (`!r (G:B group) (e:A->B->B) (k:K->bool) s (v:K->B) w a.
        module r (G,e) /\ submodule r (G,e) s /\ FINITE k /\
        (!i. i IN k
             ==> v i IN group_carrier G /\ w i IN group_carrier G /\
                 group_div G (w i) (v i) IN s) /\
        (!i. i IN k ==> a i IN ring_carrier r)
        ==> group_div G (group_sum G k (\i. e (a i) (w i)))
                        (group_sum G k (\i. e (a i) (v i))) IN s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_IMP_ABELIAN_GROUP) THEN
  SUBGOAL_THEN
   `group_sum G k (\i. (e:A->B->B) (a i) ((w:K->B) i)) =
    group_mul G (group_sum G k (\i. e (a i) ((v:K->B) i)))
      (group_sum G k (\i. e (a i) (group_div G (w i) (v i))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!i. i IN k
          ==> (e:A->B->B) (a i) ((w:K->B) i) =
              group_mul G (e (a i) ((v:K->B) i))
                (e (a i) (group_div G (w i) (v i)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_DIV]) THEN
      AP_TERM_TAC THEN
      UNDISCH_TAC `abelian_group(G:B group)` THEN
      REWRITE_TAC[abelian_group] THEN STRIP_TAC THEN
      REWRITE_TAC[group_div] THEN
      SUBGOAL_THEN
       `group_mul G ((w:K->B) i) (group_inv G (v i)) =
        group_mul G (group_inv G (v i)) (w i)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_RINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) GROUP_SUM_MUL o rand o snd) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      MP_TAC(ISPECL [`r:A ring`; `G:B group`; `e:A->B->B`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GROUP_DIV] THEN REWRITE_TAC[pairwise] THEN
      UNDISCH_TAC `abelian_group(G:B group)` THEN
      REWRITE_TAC[abelian_group] THEN STRIP_TAC THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_DIV];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum G k (\i. (e:A->B->B) (a i) (group_div G ((w:K->B) i) (v i))) IN s`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x:B. x IN s`; `G:B group`; `k:K->bool`;
      `\i. (e:A->B->B) ((a:K->A) i) (group_div G ((w:K->B) i) (v i))`]
     GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `submodule r (G:B group,e:A->B->B) s` THEN
    REWRITE_TAC[submodule] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN group_carrier G /\ y IN group_carrier G
            ==> group_div G (group_mul G x y) x = y`
  (fun th -> ASM_SIMP_TAC[th; GROUP_SUM]) THEN
  UNDISCH_TAC `abelian_group(G:B group)` THEN
  REWRITE_TAC[abelian_group] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(GROUP_RULE
   `!G x y:B. x IN group_carrier G /\ y IN group_carrier G
              ==> group_div G (group_mul G y x) x = y`) THEN
  ASM_REWRITE_TAC[]);;

let MODULE_IDEAL_PRODUCT_RESTRICT_SCALARS_SMUL = prove
 (`!(R:R ring) (G:X group) (e:R->X->X) (A:A ring) (h:A->R) j x y.
        module R (G,e) /\ ring_homomorphism(A,R) h /\ j SUBSET ring_carrier A /\
        x IN ring_carrier R /\
        y IN module_ideal_product A (G,\a. e (h a)) j (group_carrier G)
        ==> e x y IN module_ideal_product A (G,\a. e (h a)) j
          (group_carrier G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:A ring`; `(G:X group,\a. (e:R->X->X) ((h:A->R) a))`;
                 `(G:X group,\a. (e:R->X->X) ((h:A->R) a))`; `(e:R->X->X) x`;
                 `j:A->bool`; `group_carrier(G:X group)`]
    MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST; SUBSET_REFL] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> p /\ p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `R:R ring` THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((e:R->X->X) x) (group_carrier G) SUBSET group_carrier G`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MP_TAC(ISPECL [`R:R ring`; `G:X group`; `e:R->X->X`] MODULE_SMUL) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o ISPECL [`A:A ring`; `G:X group`;
                                `\a. (e:R->X->X) ((h:A->R) a)`; `j:A->bool`] o
               MATCH_MP MODULE_IDEAL_PRODUCT_MONO_SUBSET)] THEN
  UNDISCH_TAC
   `(y:X) IN module_ideal_product (A:A ring) (G,\a. (e:R->X->X) ((h:A->R) a)) j
               (group_carrier G)` THEN
  UNDISCH_TAC
   `IMAGE ((e:R->X->X) x)
      (module_ideal_product (A:A ring) (G,\a. e ((h:A->R) a)) j
         (group_carrier G)) =
    module_ideal_product A (G,\a. e (h a)) j
      (IMAGE (e x) (group_carrier G))` THEN
  SET_TAC[]);;

let MODULE_IDEAL_POW_RESTRICT_SCALARS_SMUL = prove
 (`!(R:R ring) (G:X group) (e:R->X->X) (l:L ring) (hR:L->R) j t x y.
        module R (G,e) /\ ring_homomorphism(l,R) hR /\ ring_ideal l j /\
        x IN ring_carrier R /\
        y IN module_ideal_pow l (G,\a. e (hR a)) j t
        ==> e x y IN module_ideal_pow l (G,\a. e (hR a)) j t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `(G:X group,\a. (e:R->X->X) ((hR:L->R) a))`;
                 `(G:X group,\a. (e:R->X->X) ((hR:L->R) a))`; `(e:R->X->X) x`;
                 `ideal_pow l (j:L->bool) t`; `group_carrier(G:X group)`]
    MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FST; SUBSET_REFL; RING_IDEAL_IMP_SUBSET;
                 RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC(TAUT `p /\ q ==> p /\ p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_HOMOMORPHISM_RESTRICT_SCALARS THEN
      EXISTS_TAC `R:R ring` THEN ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR]];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `IMAGE ((e:R->X->X) x) (group_carrier G) SUBSET group_carrier G`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MP_TAC(ISPECL [`R:R ring`; `G:X group`; `e:R->X->X`] MODULE_SMUL) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o ISPECL [`l:L ring`; `G:X group`;
                                `\a. (e:R->X->X) ((hR:L->R) a)`;
                                `ideal_pow l (j:L->bool) t`] o
               MATCH_MP MODULE_IDEAL_PRODUCT_MONO_SUBSET)] THEN
  UNDISCH_TAC `(y:X) IN module_ideal_pow (l:L ring)
               (G:X group,\a. (e:R->X->X) ((hR:L->R) a)) j t` THEN
  UNDISCH_TAC
   `IMAGE ((e:R->X->X) x)
      (module_ideal_product (l:L ring) (G,\a. e ((hR:L->R) a))
         (ideal_pow l j t) (group_carrier G)) =
    module_ideal_product l (G,\a. e (hR a)) (ideal_pow l j t)
      (IMAGE (e x) (group_carrier G))` THEN
  REWRITE_TAC[module_ideal_pow; FST] THEN SET_TAC[]);;

let MODULE_SPAN_MOD_MAXIMAL_LOCAL = prove
 (`!(l:L ring) m (G:X group) (e:L->X->X) d (v:num->X).
        local_ring l /\ maximal_ideal l m /\ module l (G,e) /\
        finitely_generated_module l (G,e) /\
        (!i. i < d ==> v i IN group_carrier G) /\
        (!x. x IN group_carrier G
             ==> ?a. a IN group_carrier(FST(free_module l {i:num | i < d})) /\
                     group_div G x
                       (group_sum G {i:num | i < d} (\i. e (a i) (v i))) IN
                     module_ideal_product l (G,e) m (group_carrier G))
        ==> IMAGE (\a. group_sum G {i:num | i < d} (\i. e (a i) (v i)))
                  (group_carrier(FST(free_module l {i:num | i < d}))) =
            group_carrier G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `th = \a. group_sum (G:X group) {i:num | i < d}
               (\i. (e:L->X->X) (a i) ((v:num->X) i))` THEN
  SUBGOAL_THEN
   `module_homomorphism l (free_module l {i:num | i < d},(G:X group,e:L->X->X))
      (th:(num->L)->X)`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(G:X group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_ideal_product l (G:X group,e:L->X->X) m (group_carrier G) SUBSET
    group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`l:L ring`; `G:X group`; `e:L->X->X`]
      SUBMODULE_IMP_SUBSET) THEN
    MATCH_MP_TAC SUBMODULE_MODULE_IDEAL_PRODUCT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(FST(free_module l {i:num | i < d}))
        ==> (th:(num->L)->X) a IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `G:X group`; `e:L->X->X`;
                 `IMAGE (th:(num->L)->X)
                    (group_carrier(FST(free_module l {i:num | i < d})))`]
    MODULE_NAKAYAMA_LOCAL) THEN
  SUBGOAL_THEN `{x | x IN ring_carrier l /\ ~ring_unit l x} = (m:L->bool)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `free_module (l:L ring) {i:num | i < d}` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE] THEN
    MP_TAC(ISPECL [`l:L ring`; `FST(free_module (l:L ring) {i:num | i < d})`;
                   `SND(free_module (l:L ring) {i:num | i < d})`]
      SUBMODULE_CARRIER) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[group_setmul; SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `z:X` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:X` (X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_MUL THEN
    UNDISCH_TAC `(x:X) IN IMAGE (th:(num->L)->X)
                   (group_carrier(FST(free_module l {i:num | i < d})))` THEN
    REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[group_setmul; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:X` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:X` o check (fun th ->
    try let v,bod = dest_forall(concl th) in
        is_imp bod && is_exists(rand bod)
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->L` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`(th:(num->L)->X) a`; `group_div (G:X group) x ((th:(num->L)->X) a)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `a:num->L` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC
     `group_div (G:X group) x
        (group_sum G {i:num | i < d} (\i. (e:L->X->X) (a i) ((v:num->X) i))) IN
      module_ideal_product l (G,e) m (group_carrier G)` THEN
    EXPAND_TAC "th" THEN REWRITE_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABELIAN_GROUP_MUL_DIV_CANCEL THEN
    ASM_SIMP_TAC[]]);;

let MODULE_ISOMORPHISM_FREE_MODULE_LIMIT_MOD = prove
 (`!(l:L ring) m (G:X group) (e:L->X->X) d (v:num->num->X) (w:num->X) s.
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        module l (G,e) /\ finitely_generated_module l (G,e) /\
        (!n i. i < d ==> v n i IN group_carrier G) /\
        (!i. i < d ==> w i IN group_carrier G) /\
        (!n. IMAGE (\a. group_sum G {i:num | i < d} (\i. e (a i) (v n i)))
                   (group_carrier(FST(free_module l {i:num | i < d}))) =
             group_carrier G) /\
        (!n. n <= s n) /\
        (!n a. a IN group_carrier(FST(free_module l {i:num | i < d})) /\
               group_sum G {i:num | i < d} (\i. e (a i) (v n i)) IN
               module_ideal_pow l (G,e) m (s n)
               ==> !i. i < d ==> a i IN ideal_pow l m (s n)) /\
        (!t i. i < d
               ==> group_div G (w i) (v t i) IN module_ideal_pow l (G,e) m t)
        ==> module_isomorphism l (free_module l {i:num | i < d},(G,e))
              (\a. group_sum G {i:num | i < d} (\i. e (a i) (w i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. submodule l (G:X group,e:L->X->X) (module_ideal_pow l (G,e) m t) /\
        (module_ideal_pow l (G:X group,e:L->X->X) m t) subgroup_of G`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `(G:X group,e:L->X->X)`; `m:L->bool`; `t:num`]
      SUBMODULE_MODULE_IDEAL_POW) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN group_carrier(FST(free_module l {i:num | i < d}))
        ==> !i. i < d ==> (a:num->L) i IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t a. a IN group_carrier(FST(free_module l {i:num | i < d}))
          ==> group_div G
                (group_sum G {i:num | i < d}
                   (\i. (e:L->X->X) (a i) ((v:num->num->X) t i)))
                (group_sum G {i:num | i < d} (\i. e (a i) ((w:num->X) i))) IN
              module_ideal_pow l (G,e) m t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `G:X group`; `e:L->X->X`; `{i:num | i < d}`;
                   `module_ideal_pow l (G:X group,e:L->X->X) m t`;
                   `w:num->X`; `(v:num->num->X) t`; `a:num->L`]
      SUBMODULE_GROUP_SUM_SMUL_DIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_div G ((v:num->num->X) t i) ((w:num->X) i) =
      group_inv G (group_div G (w i) (v t i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `!G x y:X. x IN group_carrier G /\ y IN group_carrier G
                  ==> group_div G y x = group_inv G (group_div G x y)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_FREE_MODULE_TRIVIAL_KERNEL THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FREE_MODULE; IN_ELIM_THM; FST] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `G:X group`; `e:L->X->X`; `d:num`;
                   `w:num->X`] MODULE_SPAN_MOD_MAXIMAL_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
      try let v,bod = dest_forall(concl th) in
          fst(dest_const(fst(strip_comb(lhs bod)))) = "IMAGE"
      with Failure _ -> false)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `x:X`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:num->L` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`1`; `a:num->L`] o check (fun th ->
      try let vs,bod = strip_forall(concl th) in
          length vs = 2 && is_imp bod &&
          can (find_term ((=) `w:num->X`)) bod
      with Failure _ -> false)) THEN
    ASM_SIMP_TAC[module_ideal_pow; IDEAL_POW_1; FST];
    ALL_TAC] THEN
  X_GEN_TAC `a:num->L` THEN STRIP_TAC THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN
  REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  X_GEN_TAC `k:num` THEN
  ABBREV_TAC
   `th = \a. group_sum (G:X group) {i:num | i < d}
               (\i. (e:L->X->X) (a i) ((v:num->num->X) k i))` THEN
  SUBGOAL_THEN
   `module_homomorphism l (free_module l {i:num | i < d},(G:X group,e:L->X->X))
      (th:(num->L)->X)`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_FREE_MODULE THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(th:(num->L)->X) a IN module_ideal_pow l (G:X group,e:L->X->X) m k`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `a:num->L`] o check (fun th ->
      try let vs,bod = strip_forall(concl th) in
          length vs = 2 && is_imp bod &&
          can (find_term ((=) `w:num->X`)) bod
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o BETA_RULE o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `group_id (G:X group)`)) THEN
    EXPAND_TAC "th" THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(MESON[] `(x':X) = x ==> x' IN s ==> x IN s`) THEN
    MATCH_MP_TAC(GROUP_RULE
      `!G x:X. x IN group_carrier G ==> group_div G x (group_id G) = x`) THEN
    REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[module_ideal_pow; FST] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `free_module (l:L ring) {i:num | i < d}`;
    `(G:X group,e:L->X->X)`; `th:(num->L)->X`; `ideal_pow l (m:L->bool) k`;
    `group_carrier(FST(free_module (l:L ring) {i:num | i < d}))`]
   MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBSET_REFL; FST; RING_IDEAL_IMP_SUBSET;
               RING_IDEAL_IDEAL_POW] THEN
  SUBGOAL_THEN
   `IMAGE (th:(num->L)->X) (group_carrier(FST(free_module l {i:num | i < d}))) =
    group_carrier G`
  SUBST1_TAC THENL [EXPAND_TAC "th" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE; RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->L` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`k:num`; `group_div (FST(free_module l {i:num | i < d})) a (c:num->L)`] o
    check (fun th ->
      try let vs,bod = strip_forall(concl th) in
          length vs = 2 && is_imp bod &&
          can (find_term (fun t -> try fst(dest_var t) = "s"
                                   with Failure _ -> false)) bod &&
          not(can (find_term ((=) `w:num->X`)) bod)
      with Failure _ -> false)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum G {i:num | i < d}
        (\i. (e:L->X->X)
               (group_div (FST(free_module l {i:num | i < d})) a (c:num->L) i)
               ((v:num->num->X) k i)) =
      group_id G`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `group_sum G {i:num | i < d}
          (\i. (e:L->X->X)
                 (group_div (FST(free_module l {i:num | i < d})) a (c:num->L) i)
                 ((v:num->num->X) k i)) =
        (th:(num->L)->X) (group_div (FST(free_module l {i:num | i < d})) a c)`
      SUBST1_TAC THENL [EXPAND_TAC "th" THEN REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) {i:num | i < d}`;
                     `(G:X group,e:L->X->X)`; `th:(num->L)->X`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      ASM_REWRITE_TAC[FST] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC(GROUP_RULE
        `!G x:X. x IN group_carrier G ==> group_div G x x = group_id G`) THEN
      FIRST_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; FST] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FREE_MODULE_INV_DIV; RESTRICTION; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
    `(c:num->L) j IN ring_carrier l /\ (a:num->L) j IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:num->L) j = ring_add l (ring_sub l (a j) (c j)) ((c:num->L) j)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r a c) c = a:A`]; ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
  MATCH_MP_TAC(SET_RULE `!s t x:L. x IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC `ideal_pow l (m:L->bool) (s(k:num))` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]);;

let FINITE_INVARIANT_RING_FAMILY = prove
 (`!r s (j:A->bool) (j':B->bool) (S:num->bool) (fm:num->A->B).
        ring_ideal r j /\ ring_ideal s j' /\
        FINITE(ring_carrier(quotient_ring r j)) /\
        FINITE(ring_carrier(quotient_ring s j')) /\
        (!n x. n IN S /\ x IN ring_carrier r ==> fm n x IN ring_carrier s) /\
        (!n x x'. n IN S /\ x IN ring_carrier r /\ x' IN ring_carrier r /\
                  ring_sub r x x' IN j
                  ==> ring_sub s (fm n x) (fm n x') IN j')
        ==> ?G:num->(A->bool)->(B->bool).
                FINITE(IMAGE G S) /\
                !n n'. n IN S /\ n' IN S /\ G n = G n'
                       ==> !x. x IN ring_carrier r
                               ==> ring_sub s (fm n x) (fm n' x) IN j'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(IMAGE (ring_coset r (j:A->bool)) (ring_carrier r)) /\
                FINITE(IMAGE (ring_coset s (j':B->bool)) (ring_carrier s))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `FINITE(ring_carrier(quotient_ring r (j:A->bool)))`;
      UNDISCH_TAC `FINITE(ring_carrier(quotient_ring s (j':B->bool)))`] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; SIMPLE_IMAGE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `j':B->bool`] RING_SUB_IDEAL_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_carrier r:A->bool`;
    `\x x':A. ring_sub r x x' IN j`;
    `ring_coset r (j:A->bool)`;
    `ring_carrier s:B->bool`;
    `\y y':B. y IN ring_carrier s /\ y' IN ring_carrier s /\
              ring_sub s y y' IN j'`;
    `ring_coset s (j':B->bool)`;
    `S:num->bool`; `fm:num->A->B`] FINITE_INVARIANT_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`; `x':A`] RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`y:B`; `y':B`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`s:B ring`; `j':B->bool`; `y:B`; `y':B`]
             RING_COSET_EQ) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`y:B`; `y':B`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`y:B`; `y':B`; `y'':B`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `y':B` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`n:num`; `x:A`; `x':A`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]]);;

let FINITE_INVARIANT_VECTOR_FAMILY = prove
 (`!r (j:A->bool) d (S:num->bool) (v:num->num->num->A).
        ring_ideal r j /\ FINITE(ring_carrier(quotient_ring r j)) /\
        (!n i i'. n IN S /\ i < d /\ i' < d ==> v n i i' IN ring_carrier r)
        ==> ?G:num->num->num->(A->bool).
                FINITE(IMAGE G S) /\
                !n n'. n IN S /\ n' IN S /\ G n = G n'
                       ==> !i i'. i < d /\ i' < d
                                  ==> ring_sub r (v n i i') (v n' i i') IN j`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\n. RESTRICTION {i:num | i < d}
                   (\i. RESTRICTION {i':num | i' < d}
                          (\i'. ring_coset r (j:A->bool)
                                  ((v:num->num->num->A) n i i')))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f:num->num->A->bool |
        (!i. i IN {i:num | i < d}
             ==> f i IN {g | (!i'. i' IN {i':num | i' < d}
                                   ==> g i' IN ring_carrier(quotient_ring r
                                                            j)) /\
                             (!i'. ~(i' IN {i':num | i' < d}) ==> g
                              i' = ARB)}) /\
        (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FUNSPACE THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; RESTRICTION] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `(v:num->num->num->A) n i i'` THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `n':num`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `i':num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:num` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o C AP_THM `i':num`) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`;
                   `(v:num->num->num->A) n i i'`;
                   `(v:num->num->num->A) n' i i'`]
      RING_COSET_EQ) THEN
    ASM_SIMP_TAC[]]);;

let FINITE_INVARIANT_ACTION_FAMILY = prove
 (`!r (j:A->bool) j1 d (S:num->bool) (am:num->A->(num->A)->num->A).
        ring_ideal r j /\ ring_ideal r j1 /\
        FINITE(ring_carrier(quotient_ring r j)) /\
        FINITE(ring_carrier(quotient_ring r j1)) /\
        (!n f c. n IN S /\ f IN ring_carrier r /\
                 c IN group_carrier(FST(free_module r {i:num | i < d}))
                 ==> am n f c IN
                     group_carrier(FST(free_module r {i:num | i < d}))) /\
        (!n f f' c c'.
                 n IN S /\ f IN ring_carrier r /\ f' IN ring_carrier r /\
                 c IN group_carrier(FST(free_module r {i:num | i < d})) /\
                 c' IN group_carrier(FST(free_module r {i:num | i < d})) /\
                 ring_sub r f f' IN j1 /\
                 (!i. i < d ==> ring_sub r (c i) (c' i) IN j)
                 ==> !i. i < d ==> ring_sub r (am n f c i) (am n f' c' i) IN j)
        ==> ?G:num->((A->bool)#(num->A->bool))->(num->A->bool).
                FINITE(IMAGE G S) /\
                !n n'. n IN S /\ n' IN S /\ G n = G n'
                       ==> !f c. f IN ring_carrier r /\
                                 c IN group_carrier(FST(free_module r
                                        {i:num | i < d}))
                                 ==> !i. i < d
                                         ==> ring_sub r (am n f c i)
                                                        (am n' f c i) IN j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`] RING_SUB_IDEAL_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c i. c IN group_carrier(FST(free_module r {i:num | i < d})) /\ i < d
          ==> (c:num->A) i IN ring_carrier r`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `F0 =
              group_carrier(FST(free_module (r:A ring) {i:num | i < d}))` THEN
  SUBGOAL_THEN
   `FINITE {f:num->A->bool |
              (!i. i IN {i:num | i < d}
                   ==> f i IN ring_carrier(quotient_ring r (j:A->bool))) /\
              (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:num->A. u IN F0
               ==> RESTRICTION {i:num | i < d} (\i. ring_coset r j (u i)) IN
                   {f:num->A->bool |
                     (!i. i IN {i:num | i < d}
                          ==> f i IN ring_carrier(quotient_ring r j)) /\
                     (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:num->A` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN SIMP_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `(u:num->A) i` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(i:num) IN {i:num | i < d}` THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:num->A.
      u IN F0 /\ v IN F0 /\
      RESTRICTION {i:num | i < d} (\i. ring_coset r j (u i)) =
      RESTRICTION {i:num | i < d} (\i. ring_coset r j (v i))
      ==> !i. i < d ==> ring_sub r (u i) (v i) IN j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`] THEN STRIP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C AP_THM `i:num` o check (is_eq o concl)) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `(u:num->A) i`; `(v:num->A) i`]
      RING_COSET_EQ) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{x:A#(num->A) | FST x IN ring_carrier r /\ SND x IN F0}`;
    `\x x':A#(num->A). ring_sub r (FST x) (FST x') IN j1 /\
                       !i. i < d ==> ring_sub r (SND x i) (SND x' i) IN j`;
    `\x:A#(num->A). ring_coset r (j1:A->bool) (FST x),
                    RESTRICTION {i:num | i < d}
                      (\i. ring_coset r (j:A->bool) (SND x i))`;
    `F0:(num->A)->bool`;
    `\u v:num->A. u IN F0 /\ v IN F0 /\
                  !i. i < d ==> ring_sub r (u i) (v i) IN j`;
    `\u:num->A. RESTRICTION {i:num | i < d}
                  (\i. ring_coset r (j:A->bool) (u i))`;
    `S:num->bool`;
    `\n (x:A#(num->A)). (am:num->A->(num->A)->num->A) n (FST x) (SND x)`]
   FINITE_INVARIANT_FAMILY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `ring_carrier(quotient_ring r (j1:A->bool)) CROSS
        {f:num->A->bool |
          (!i. i IN {i:num | i < d}
               ==> f i IN ring_carrier(quotient_ring r (j:A->bool))) /\
          (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}` THEN
      ASM_SIMP_TAC[FINITE_CROSS] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS; IN_ELIM_THM;
                  FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC [`f:A`; `c:num->A`] THEN STRIP_TAC THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `c:num->A` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `ARB:A->bool`)) (concl th))) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [`f:A`; `c:num->A`; `f':A`; `c':num->A`] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `j1:A->bool`; `f:A`; `f':A`]
          RING_COSET_EQ) THEN
        ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{f:num->A->bool |
          (!i. i IN {i:num | i < d}
               ==> f i IN ring_carrier(quotient_ring r (j:A->bool))) /\
          (!i. ~(i IN {i:num | i < d}) ==> f i = ARB)}` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term ((=) `ring_sub:A ring->A->A->A`)) (concl th))) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`u:num->A`; `v:num->A`; `w:num->A`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 3 &&
        can (find_term ((=) `ring_sub:A ring->A->A->A`)) (concl th))) THEN
      EXISTS_TAC `(v:num->A) i` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `f:A`; `c:num->A`; `f':A`; `c':num->A`] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
      `G:num->((A->bool)#(num->A->bool))->(num->A->bool)` THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `n':num`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`f:A`; `c:num->A`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `n':num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`f:A`; `c:num->A`]) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The patching structures. In patching_level the module N, the O-algebra    *)
(* endomorphism ph of B and the O-algebra epimorphism ps : B ->> R (R an     *)
(* O-algebra through hR) are data; pr : N ->> M is additive with pr(f x) =   *)
(* ps(f) pr(x) and kernel (ph X_i) N, and b_0, ..., b_(d-1) make N free over *)
(* B/J through ph. All levels of a datum share one carrier type.             *)
(* ------------------------------------------------------------------------- *)

let patching_level = new_definition
 `patching_level (l:L ring) r (R:R ring,hR:L->R) (M:X group#(R->X->X)) J
                 (N:Y group#(((num->num)->L)->Y->Y),ph,ps,pr,d,b:num->Y) <=>
        module (powser_ring l {i | i < r}) N /\
        ring_homomorphism
         (powser_ring l {i | i < r},powser_ring l {i | i < r}) ph /\
        (!c. c IN ring_carrier l ==> ph(poly_const l c) = poly_const l c) /\
        ring_epimorphism(powser_ring l {i | i < r},R) ps /\
        (!c. c IN ring_carrier l ==> ps(poly_const l c) = hR c) /\
        (!i. i < r ==> ps(ph(poly_var l i)) = ring_0 R) /\
        group_epimorphism(FST N,FST M) pr /\
        (!f x. f IN ring_carrier(powser_ring l {i | i < r}) /\
               x IN group_carrier(FST N)
               ==> pr(SND N f x) = SND M (ps f) (pr x)) /\
        (!x. x IN group_carrier(FST N)
             ==> (pr x = group_id(FST M) <=>
                  x IN module_ideal_product (powser_ring l {i | i < r}) N
                        (ideal_generated (powser_ring l {i | i < r})
                           {ph(poly_var l i) | i < r})
                        (group_carrier(FST N)))) /\
        (!i. i < d ==> b i IN group_carrier(FST N)) /\
        (!x. x IN group_carrier(FST N)
             ==> ?c. (!i. i < d
                          ==> c i IN ring_carrier(powser_ring l {i | i < r})) /\
                     x = group_sum (FST N) {i | i < d}
                           (\i. SND N (ph(c i)) (b i))) /\
        (!c. (!i. i < d ==> c i IN ring_carrier(powser_ring l {i | i < r}))
             ==> (group_sum (FST N) {i | i < d} (\i. SND N (ph(c i)) (b i)) =
                  group_id(FST N) <=>
                  !i. i < d ==> c i IN J))`;;

let patching_ideal = new_definition
 `patching_ideal (l:L ring) r p n =
        ideal_generated (powser_ring l {i:num | i < r})
         {ring_sub (powser_ring l {i | i < r})
            (ring_pow (powser_ring l {i | i < r})
               (ring_add (powser_ring l {i | i < r})
                  (ring_1 (powser_ring l {i | i < r})) (poly_var l j))
               (p EXP n))
            (ring_1 (powser_ring l {i | i < r})) | j | j < r}`;;

(* ------------------------------------------------------------------------- *)
(* Levels at a general ideal J: coordinates through the basis, the           *)
(* factorization ps o ph = hR o (f |-> f(0)), the O-coordinates of M,        *)
(* levels with a target M/m^t M and lifts of their cosets, and the uniform   *)
(* bounds; and the ideals of a datum.                                        *)
(* ------------------------------------------------------------------------- *)

let PATCHING_IDEAL_SUBSET = prove
 (`!(l:L ring) m r p n.
        ring_ideal l m /\ ring_of_num l p IN m
        ==> patching_ideal l r p n SUBSET
            ideal_pow (powser_ring l {i:num | i < r})
              {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                   q monomial_1 IN m} (SUC n) /\
            patching_ideal l r p n SUBSET
            {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                 q monomial_1 = ring_0 l}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < r}`]
    RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_ideal B {q | q IN ring_carrier B /\ q monomial_1 IN (m:L->bool)} /\
    ring_ideal B {q | q IN ring_carrier B /\
                      (q:(num->num)->L) monomial_1 = ring_0 l}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`B:((num->num)->L) ring`; `l:L ring`;
                     `\p:(num->num)->L. p monomial_1`; `m:L->bool`]
        RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`B:((num->num)->L) ring`; `l:L ring`;
                     `\p:(num->num)->L. p monomial_1`]
        RING_IDEAL_RING_KERNEL) THEN
      ASM_REWRITE_TAC[ring_kernel]];
    ALL_TAC] THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier B /\ (q:(num->num)->L) monomial_1 IN m}` THEN
  SUBGOAL_THEN `ring_of_num B p IN (mB:((num->num)->L)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "mB" THEN REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[BETA_RULE(MATCH_MP
      RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < r
        ==> ring_add (B:((num->num)->L) ring) (ring_1 B) (poly_var l j)
            IN ring_carrier B /\
            ring_sub B (ring_add B (ring_1 B) (poly_var l j)) (ring_1 B) =
            poly_var l j /\
            poly_var (l:L ring) j IN (mB:((num->num)->L)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_var (l:L ring) j IN ring_carrier
                  (B:((num->num)->L) ring)` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_1] THEN CONJ_TAC THENL
     [UNDISCH_TAC `poly_var (l:L ring) j IN ring_carrier
                   (B:((num->num)->L) ring)` THEN RING_TAC;
      EXPAND_TAC "mB" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; POLY_VAR_MONOMIAL_1] THEN
      ASM_SIMP_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j n. j < r
          ==> ring_sub (B:((num->num)->L) ring)
            (ring_pow B (ring_add B (ring_1 B) (poly_var l j))
                                     (p EXP n))
                         (ring_1 B) IN ideal_pow B mB (SUC n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[EXP; RING_POW_1; IDEAL_POW_1; ARITH_RULE `SUC 0 = 1`];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL] THEN
    ABBREV_TAC
     `z = ring_pow (B:((num->num)->L) ring)
            (ring_add B (ring_1 B) (poly_var (l:L ring) j)) (p EXP n)` THEN
    SUBGOAL_THEN `(z:(num->num)->L) IN ring_carrier B` ASSUME_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
    SUBGOAL_THEN
     `z = ring_add (B:((num->num)->L) ring) (ring_1 B)
      (ring_sub B z (ring_1 B))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r (z:A). z IN ring_carrier r
                  ==> z = ring_add r (ring_1 r) (ring_sub r z (ring_1 r))`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_POW_ADD_1_IDEAL_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[patching_ideal] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN `poly_var (l:L ring) j IN ring_carrier (B:((num->num)->L) ring)`
    ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; RING_ADD; RING_1] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP
    RING_HOMOMORPHISM_SUB th); BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th);
    BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th);
    BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th);
    RING_POW; RING_ADD; RING_1]) THEN
  REWRITE_TAC[POLY_VAR_MONOMIAL_1] THEN
  SIMP_TAC[RING_ADD_RZERO; RING_1; RING_POW_ONE; RING_SUB_REFL]);;

let PATCHING_IDEAL_CONSTANTS_SUBSET = prove
 (`!(l:L ring) m r p n.
        ring_ideal l m /\ ring_of_num l p IN m
        ==> ring_ideal (powser_ring l {i:num | i < r})
              (ideal_generated (powser_ring l {i:num | i < r})
                 (patching_ideal l r p n UNION
                  {poly_const l c | c | c IN ideal_pow l m (SUC n)})) /\
            ideal_generated (powser_ring l {i:num | i < r})
              (patching_ideal l r p n UNION
               {poly_const l c | c | c IN ideal_pow l m (SUC n)}) SUBSET
            ideal_pow (powser_ring l {i:num | i < r})
              {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                   q monomial_1 IN m} (SUC n) /\
            (!q. q IN ideal_generated (powser_ring l {i:num | i < r})
                        (patching_ideal l r p n UNION
                         {poly_const l c | c | c IN ideal_pow l m (SUC n)})
                 ==> q monomial_1 IN ideal_pow l m (SUC n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:num`; `p:num`; `n:num`]
    PATCHING_IDEAL_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < r}`]
    RING_HOMOMORPHISM_POWSER_CONSTANT_TERM) THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < r}`]
    RING_HOMOMORPHISM_POWSER_CONST) THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier B /\ (q:(num->num)->L) monomial_1 IN m}` THEN
  SUBGOAL_THEN `ring_ideal B (mB:((num->num)->L)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "mB" THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `l:L ring`;
                   `\p:(num->num)->L. p monomial_1`; `m:L->bool`]
      RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ideal_pow l (m:L->bool) (SUC n)
        ==> poly_const l c IN ideal_pow (B:((num->num)->L) ring) mB (SUC n) /\
            (poly_const l c:(num->num)->L) monomial_1 = c`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[poly_const]] THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `B:((num->num)->L) ring`;
      `poly_const (l:L ring):L->(num->num)->L`;
      `m:L->bool`;
      `mB:((num->num)->L)->bool`;
      `SUC n`]
      IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXPAND_TAC "mB" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `a:L` THEN DISCH_TAC THEN
      EXPAND_TAC "B" THEN REWRITE_TAC[POWSER_CONST] THEN
      REWRITE_TAC[poly_const] THEN
      ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `ideal_generated (B:((num->num)->L) ring)
        (patching_ideal l r p n UNION
         {poly_const l c | c | c IN ideal_pow l (m:L->bool) (SUC n)}) SUBSET
      {q | q IN ring_carrier B /\
           (q:(num->num)->L) monomial_1 IN ideal_pow l m (SUC n)}`
    MP_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
         [UNDISCH_TAC
           `patching_ideal (l:L ring) r p n SUBSET
            {q | q IN ring_carrier B /\
             (q:(num->num)->L) monomial_1 = ring_0 l}` THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
          ASM_SMT_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW];
          REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
          X_GEN_TAC `c:L` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
          EXPAND_TAC "B" THEN REWRITE_TAC[POWSER_CONST] THEN
          ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET; RING_IDEAL_IDEAL_POW]];
        MP_TAC(ISPECL [`B:((num->num)->L) ring`; `l:L ring`;
                       `\p:(num->num)->L. p monomial_1`;
                       `ideal_pow l (m:L->bool) (SUC n)`]
          RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
      SET_TAC[]]]);;

let PATCHING_LEVEL_TWISTED_EPIMORPHISM = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X)) J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y).
        patching_level l r (R,hR) M J (N,ph,ps,pr,d,b)
        ==> module (powser_ring l {i:num | i < r}) (FST N,\a. SND N (ph a)) /\
            module_homomorphism (powser_ring l {i:num | i < r})
              (free_module (powser_ring l {i:num | i < r}) {i:num | i < d},
               (FST N,\a. SND N (ph a)))
              (\c. group_sum (FST N) {i:num | i < d}
                     (\i. SND N (ph(c i)) (b i))) /\
            IMAGE (\c. group_sum (FST N) {i:num | i < d}
                         (\i. SND N (ph(c i)) (b i)))
                  (group_carrier(FST(free_module
                     (powser_ring l {i:num | i < r}) {i:num | i < d}))) =
            group_carrier(FST N) /\
            (!c. c IN group_carrier(FST(free_module
                        (powser_ring l {i:num | i < r}) {i:num | i < d})) /\
                 group_sum (FST N) {i:num | i < d}
                   (\i. SND N (ph(c i)) (b i)) = group_id(FST N)
                 ==> !i. i IN {i:num | i < d} ==> c i IN J)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[patching_level] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (powser_ring l {i:num | i < r})
      (FST(N:Y group#(((num->num)->L)->Y->Y)),
       \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
    ASM_REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `{i:num | i < d}`;
                   `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `\a. SND(N:Y group#(((num->num)->L)->Y->Y))
                          ((ph:((num->num)->L)->(num->num)->L) a)`;
                   `b:num->Y`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(num->num)->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION {i:num | i < d} (c:num->(num->num)->L)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  X_GEN_TAC `c:num->(num->num)->L` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < d ==> (c:num->(num->num)->L) i IN
                  ring_carrier(powser_ring l {i:num | i < r})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num->(num->num)->L` o
   check (fun th -> is_forall(concl th) &&
     can (find_term (fun t -> try fst(dest_const t) = "group_id"
                              with Failure _ -> false)) (concl th) &&
     can (find_term (fun t -> try fst(dest_var t) = "J"
                              with Failure _ -> false)) (concl th))) THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let PATCHING_LEVEL_PS_PH = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X)) J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) f.
        patching_level l r (R,hR) M J (N,ph,ps,pr,d,b) /\
        f IN ring_carrier(powser_ring l {i:num | i < r})
        ==> ps(ph f) = hR(f monomial_1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[patching_level] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `{i:num | i < r}`; `f:(num->num)->L`]
    POWSER_DECOMPOSITION_VARS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->(num->num)->L` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `g = (ps:((num->num)->L)->R) o (ph:((num->num)->L)->(num->num)->L)` THEN
  SUBGOAL_THEN `ring_homomorphism(powser_ring (l:L ring) {i:num | i < r},
                                  R:R ring) (g:((num->num)->L)->R)`
  ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:(num->num)->L) monomial_1 IN ring_carrier l` ASSUME_TAC
  THENL
   [UNDISCH_TAC
     `(f:(num->num)->L) IN ring_carrier(powser_ring l {i:num | i < r})` THEN
    SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries];
    ALL_TAC] THEN
  ABBREV_TAC
   `S = ring_sum (powser_ring l {i:num | i < r}) {i:num | i < r}
          (\v. ring_mul (powser_ring (l:L ring) {i:num | i < r})
                 (poly_var l v) ((q:num->(num->num)->L) v))` THEN
  SUBGOAL_THEN
   `(S:(num->num)->L) IN ring_carrier(powser_ring l {i:num | i < r}) /\
    (g:((num->num)->L)->R) S = ring_0 R`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[RING_SUM] THEN
    MP_TAC(ISPECL
     [`\v. ring_mul (powser_ring (l:L ring) {i:num | i < r})
                    (poly_var l v) ((q:num->(num->num)->L) v)`;
      `{i:num | i < r}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
       `ring_homomorphism(powser_ring (l:L ring) {i:num | i < r},R:R ring)
                         (g:((num->num)->L)->R)`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `v:num` THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(powser_ring (l:L ring) {i:num | i < r},R:R ring)
                       (g:((num->num)->L)->R)`)) THEN
    DISCH_THEN(MP_TAC o SPECL [`poly_var (l:L ring) (v:num)`;
                               `(q:num->(num->num)->L) v`]) THEN
    ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(g:((num->num)->L)->R) (poly_var l v) = ring_0 R`
    SUBST1_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC RING_MUL_LZERO THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ps:((num->num)->L)->R) (ph f) = (g:((num->num)->L)->R) f`
  SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `f:(num->num)->L`))
  THEN
  MP_TAC(SPECL
   [`poly_const (l:L ring) ((f:(num->num)->L) monomial_1):(num->num)->L`;
    `S:(num->num)->L`]
   (MATCH_MP RING_HOMOMORPHISM_ADD (ASSUME
     `ring_homomorphism(powser_ring (l:L ring) {i:num | i < r},R:R ring)
                       (g:((num->num)->L)->R)`))) THEN
  ASM_REWRITE_TAC[POWSER_CONST] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(g:((num->num)->L)->R) (poly_const l ((f:(num->num)->L) monomial_1)) =
    hR(f monomial_1)`
  SUBST1_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RING_ADD_RZERO THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP
   (ASSUME `(f:(num->num)->L) monomial_1 IN ring_carrier l`) o
   check (fun th -> can (find_term ((=) `hR:L->R`)) (concl th))) THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM; POWSER_CONST]);;

let PATCHING_LEVEL_PR_SUM = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X)) J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) c.
        patching_level l r (R,hR) M J (N,ph,ps,pr,d,b) /\ module R M /\
        (!i. i < d ==> c i IN ring_carrier(powser_ring l {i:num | i < r}))
        ==> pr(group_sum (FST N) {i:num | i < d}
                 (\i. SND N (ph(c i)) (b i))) =
            group_sum (FST M) {i:num | i < d}
              (\i. SND M (hR((c i) monomial_1)) (pr(b i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [patching_level]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i:num. i < d ==> (ph:((num->num)->L)->(num->num)->L) (c i) IN
                  ring_carrier(powser_ring l {i:num | i < r})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`FST(N:Y group#(((num->num)->L)->Y->Y))`;
                 `FST(M:X group#(R->X->X))`; `pr:Y->X`; `{i:num | i < d}`;
                 `\i. SND (N:Y group#(((num->num)->L)->Y->Y))
                        ((ph:((num->num)->L)->(num->num)->L) (c i))
                        ((b:num->Y) i)`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR];
      ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP; PAIR];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < d}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM; o_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
                 `M:X group#(R->X->X)`; `J:((num->num)->L)->bool`;
                 `N:Y group#(((num->num)->L)->Y->Y)`;
                 `ph:((num->num)->L)->(num->num)->L`;
                 `ps:((num->num)->L)->R`; `pr:Y->X`; `d:num`; `b:num->Y`;
                 `(c:num->(num->num)->L) i`] PATCHING_LEVEL_PS_PH) THEN
  ASM_SIMP_TAC[]);;

let PATCHING_LEVEL_O_COORDINATES_MOD = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X)) J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) kc.
        patching_level l r (R,hR) M J (N,ph,ps,pr,d,b) /\ module R M /\
        ring_ideal l kc /\
        J SUBSET ring_carrier(powser_ring l {i:num | i < r}) /\
        (!q. q IN J ==> q monomial_1 IN kc)
        ==> ring_homomorphism(l,R) hR /\
            module l (FST M,\a. SND M (hR a)) /\
            module_homomorphism l
              (free_module l {i:num | i < d},(FST M,\a. SND M (hR a)))
              (\a. group_sum (FST M) {i:num | i < d}
                     (\i. SND M (hR(a i)) (pr(b i)))) /\
            IMAGE (\a. group_sum (FST M) {i:num | i < d}
                         (\i. SND M (hR(a i)) (pr(b i))))
                  (group_carrier(FST(free_module l {i:num | i < d}))) =
            group_carrier(FST M) /\
            (!a. a IN group_carrier(FST(free_module l {i:num | i < d})) /\
                 group_sum (FST M) {i:num | i < d}
                   (\i. SND M (hR(a i)) (pr(b i))) = group_id(FST M)
                 ==> !i. i IN {i:num | i < d} ==> a i IN kc)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              MATCH_MP PATCHING_LEVEL_TWISTED_EPIMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [patching_level] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "patching_level" with Failure _ -> false)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l:L ring,R:R ring) hR` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
    EXISTS_TAC `(ps:((num->num)->L)->R) o poly_const (l:L ring)` THEN
    ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_POWSER_CONST;
                 RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `module (l:L ring) (FST(M:X group#(R->X->X)),\a. SND M (hR a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!i:num. i < d ==> (pr:Y->X) (b i) IN
    group_carrier(FST(M:X group#(R->X->X)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_EPIMORPHISM_IMP_HOMOMORPHISM; GROUP_HOMOMORPHISM;
                  SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `{i:num | i < d}`;
                   `FST(M:X group#(R->X->X))`;
                   `\a. SND(M:X group#(R->X->X)) ((hR:L->R) a)`;
                   `\i. (pr:Y->X) ((b:num->Y) i)`]
      MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x:Y. x IN
                  group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y))) /\
                  (pr:Y->X) x = y`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `group_epimorphism(FST(N:Y group#(((num->num)->L)->Y->Y)),
                                     FST(M:X group#(R->X->X))) pr` THEN
      REWRITE_TAC[group_epimorphism; EXTENSION; IN_IMAGE] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(num->num)->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION {i:num | i < d}
                  (\i. (c:num->(num->num)->L) i monomial_1)` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(pr:Y->X) x = y` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
                     `M:X group#(R->X->X)`; `J:((num->num)->L)->bool`;
                     `N:Y group#(((num->num)->L)->Y->Y)`;
                     `ph:((num->num)->L)->(num->num)->L`;
                     `ps:((num->num)->L)->R`; `pr:Y->X`; `d:num`; `b:num->Y`;
                     `c:num->(num->num)->L`] PATCHING_LEVEL_PR_SUM) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(c:num->(num->num)->L) i IN
                    ring_carrier(powser_ring l {i:num | i < r})` MP_TAC THENL
       [ASM_SIMP_TAC[]; SIMP_TAC[POWSER_RING; IN_ELIM_THM; ring_powerseries]]];
    ALL_TAC] THEN
  X_GEN_TAC `a:num->L` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:num. i < d ==> (a:num->L) i IN ring_carrier l`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC
   `c = RESTRICTION {i:num | i < d} (\i. poly_const (l:L ring) ((a:num->L) i)):
        num->(num->num)->L` THEN
  SUBGOAL_THEN
   `(c:num->(num->num)->L) IN group_carrier(FST(free_module
      (powser_ring l {i:num | i < r}) {i:num | i < d})) /\
    (!i:num. i < d ==> c i IN ring_carrier(powser_ring l {i:num | i < r}) /\
                   c i monomial_1 = a i)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN CONJ_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; POWSER_CONST];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[POWSER_CONST] THEN REWRITE_TAC[poly_const]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST N) {i:num | i < d}
      (\i. SND N ((ph:((num->num)->L)->(num->num)->L)
                    ((c:num->(num->num)->L) i)) ((b:num->Y) i)) IN
    module_ideal_product (powser_ring l {i:num | i < r})
      (FST(N:Y group#(((num->num)->L)->Y->Y)),\a. SND N (ph a))
      (ideal_generated (powser_ring l {i:num | i < r})
         (IMAGE (poly_var l) {i:num | i < r}))
      (group_carrier(FST N))`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`powser_ring (l:L ring) {i:num | i < r}`;
      `FST(N:Y group#(((num->num)->L)->Y->Y))`;
      `SND(N:Y group#(((num->num)->L)->Y->Y))`;
      `ph:((num->num)->L)->(num->num)->L`;
      `IMAGE (poly_var (l:L ring)) {i:num | i < r}`]
     MODULE_IDEAL_PRODUCT_TWISTED_GENERATED) THEN
    ASM_SIMP_TAC[PAIR; SUBSET; FORALL_IN_IMAGE; POWSER_VAR; IN_ELIM_THM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `IMAGE (ph:((num->num)->L)->(num->num)->L)
            (IMAGE (poly_var (l:L ring)) {i:num | i < r}) =
      {ph(poly_var l i) | i < r}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[PAIR] THEN
    W(fun (asl,w) -> FIRST_X_ASSUM(MP_TAC o SPEC (lhand w) o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_iff(snd(dest_imp(snd(dest_forall(concl th)))))))) THEN
    REWRITE_TAC[GROUP_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
                   `M:X group#(R->X->X)`; `J:((num->num)->L)->bool`;
                   `N:Y group#(((num->num)->L)->Y->Y)`;
                   `ph:((num->num)->L)->(num->num)->L`;
                   `ps:((num->num)->L)->R`; `pr:Y->X`; `d:num`; `b:num->Y`;
                   `c:num->(num->num)->L`] PATCHING_LEVEL_PR_SUM) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(M:X group#(R->X->X))) {i:num | i < d}
        (\i. SND M ((hR:L->R) ((a:num->L) i)) ((pr:Y->X) ((b:num->Y) i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `jx = ideal_generated (powser_ring (l:L ring) {i:num | i < r})
           ((J:((num->num)->L)->bool) UNION
            IMAGE (poly_var l) {i:num | i < r})` THEN
  SUBGOAL_THEN
   `ring_ideal (powser_ring (l:L ring) {i:num | i < r}) jx /\
    (J:((num->num)->L)->bool) SUBSET jx /\
    ideal_generated (powser_ring (l:L ring) {i:num | i < r})
      (IMAGE (poly_var l) {i:num | i < r}) SUBSET jx`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "jx" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `(J:((num->num)->L)->bool) UNION
                  IMAGE (poly_var (l:L ring)) {i:num | i < r}` THEN
      REWRITE_TAC[SUBSET_UNION] THEN
      MATCH_MP_TAC IDEAL_GENERATED_SUBSET_CARRIER_SUBSET THEN
      ASM_REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; POWSER_VAR;
                      IN_ELIM_THM] THEN
      MESON_TAC[];
      MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (l:L ring) {i:num | i < r}`; `{i:num | i < d}`;
    `(FST(N:Y group#(((num->num)->L)->Y->Y)),
      \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
    `\c. group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) {i:num | i < d}
           (\i. SND N ((ph:((num->num)->L)->(num->num)->L) (c i))
                      ((b:num->Y) i))`;
    `J:((num->num)->L)->bool`; `jx:((num->num)->L)->bool`;
    `c:num->(num->num)->L`]
   MODULE_HOMOMORPHISM_FREE_MODULE_IDEAL_PRODUCT) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (SET_RULE
     `!x:A s t. x IN s ==> s SUBSET t ==> x IN t`) o check (fun th ->
       can (find_term (fun t -> try fst(dest_const t) = "module_ideal_product"
                                with Failure _ -> false)) (concl th))) THEN
    MATCH_MP_TAC MODULE_IDEAL_PRODUCT_MONO_IDEAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `jx SUBSET {q | q IN ring_carrier(powser_ring (l:L ring) {i:num | i < r}) /\
                   q monomial_1 IN kc}`
  MP_TAC THENL
   [EXPAND_TAC "jx" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[SUBSET];
        MP_TAC(ISPECL [`l:L ring`; `{i:num | i < r}`]
          POWSER_RING_IDEAL_GENERATED_VARS) THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                       `IMAGE (poly_var (l:L ring)) {i:num | i < r}`]
          IDEAL_GENERATED_SUBSET_CARRIER_SUBSET) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; POWSER_VAR; IN_ELIM_THM] THEN
          MESON_TAC[];
          ASM_REWRITE_TAC[]] THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_SMT_TAC[IN_RING_IDEAL_0]];
      MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `l:L ring`;
                     `\p:(num->num)->L. p monomial_1`; `kc:L->bool`]
        RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM]];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `(c:num->(num->num)->L) i`) THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let PATCHING_LEVEL_QUOTIENT_REPRESENTATIVES = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X)) t J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) prl.
        ring_ideal l m /\ module R M /\ ring_homomorphism(l,R) hR /\
        patching_level l r (R,hR)
          (quotient_module M (module_ideal_pow l (FST M,\a. SND M (hR a)) m t))
          J (N,ph,ps,pr,d,b) /\
        (!x. x IN group_carrier(FST N) ==> prl x IN pr x)
        ==> (!x. x IN group_carrier(FST N)
                 ==> prl x IN group_carrier(FST M) /\
                     pr x = right_coset (FST M)
                              (module_ideal_pow l (FST M,\a. SND M (hR a)) m t)
                              (prl x)) /\
            (!f x. f IN ring_carrier(powser_ring l {i:num | i < r}) /\
                   x IN group_carrier(FST N)
                   ==> group_div (FST M) (prl (SND N f x))
                         (SND M (ps f) (prl x))
                       IN module_ideal_pow l (FST M,\a. SND M (hR a)) m t) /\
            (!x y. x IN group_carrier(FST N) /\ y IN group_carrier(FST N)
                   ==> group_div (FST M) (prl (group_mul (FST N) x y))
                         (group_mul (FST M) (prl x) (prl y))
                       IN module_ideal_pow l (FST M,\a. SND M (hR a)) m t) /\
            (!x. x IN group_carrier(FST N)
                 ==> (prl x IN
                      module_ideal_pow l (FST M,\a. SND M (hR a)) m t <=>
                      x IN module_ideal_product
                        (powser_ring l {i:num | i < r}) N
                             (ideal_generated (powser_ring l {i:num | i < r})
                                {ph(poly_var l i) | i < r})
                             (group_carrier(FST N))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `K =
              module_ideal_pow l (FST(M:X group#(R->X->X)),
                                  \a. SND M ((hR:L->R) a)) (m:L->bool) t` THEN
  SUBGOAL_THEN `submodule (R:R ring) (M:X group#(R->X->X)) K /\
                (K:X->bool) normal_subgroup_of FST M` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
      `module (l:L ring) (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
        ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `(K:X->bool) subgroup_of FST(M:X group#(R->X->X))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL
    [`l:L ring`;
     `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
     `m:L->bool`;
     `t:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
    ASM_REWRITE_TAC[submodule] THEN SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `M:X group#(R->X->X)` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `G:X group`
                 (X_CHOOSE_THEN `e:R->X->X` SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN REWRITE_TAC[submodule] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "K" THEN
    MATCH_MP_TAC MODULE_IDEAL_POW_RESTRICT_SCALARS_SMUL THEN
    EXISTS_TAC `R:R ring` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL
     [`R:R ring`;
      `FST(M:X group#(R->X->X))`;
      `SND(M:X group#(R->X->X))`] MODULE_IMP_ABELIAN_GROUP) THEN
    ASM_SIMP_TAC[PAIR; ABELIAN_GROUP_NORMAL_SUBGROUP]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [patching_level] o
              check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                     "patching_level" with Failure _ -> false)) THEN
  SUBGOAL_THEN `(K:X->bool) SUBSET group_carrier(FST(M:X group#(R->X->X)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
    ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(K:X->bool) subgroup_of FST(M:X group#(R->X->X))`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))
        ==> (pr:Y->X->bool) x IN
            group_carrier(FST(quotient_module (M:X group#(R->X->X)) K))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
                  check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) =
      "group_epimorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))
        ==> (prl:Y->X) x IN group_carrier(FST(M:X group#(R->X->X))) /\
            (pr:Y->X->bool) x = right_coset (FST M) K (prl x)`
  (LABEL_TAC "rep") THENL
   [X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) =
                      "quotient_module" with Failure _ -> false)) (concl th) &&
      is_forall(concl th))) THEN
    ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(prl:Y->X) x IN right_coset (FST(M:X group#(R->X->X))) K y`
      ASSUME_TAC THENL
     [UNDISCH_TAC
        `(pr:Y->X->bool) x = right_coset (FST(M:X group#(R->X->X))) K y` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(prl:Y->X) x IN group_carrier(FST(M:X group#(R->X->X)))`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL
      [`FST(M:X group#(R->X->X))`;
       `K:X->bool`;
       `y:X`] RIGHT_COSET) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`FST(M:X group#(R->X->X))`;
      `K:X->bool`;
      `y:X`;
      `(prl:Y->X) x`] RIGHT_COSETS_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY;
                NOT_FORALL_THM] THEN
    EXISTS_TAC `(prl:Y->X) x` THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!f. f IN ring_carrier(powser_ring (l:L ring) {i:num | i < r})
     ==> (ps:((num->num)->L)->R) f IN ring_carrier R` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!f x. f IN ring_carrier(powser_ring (l:L ring) {i:num | i < r}) /\
     x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))
     ==> SND N f x IN group_carrier(FST N)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`powser_ring (l:L ring) {i:num | i < r}`;
      `FST(N:Y group#(((num->num)->L)->Y->Y))`;
      `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!a y. a IN ring_carrier (R:R ring) /\
     y IN group_carrier(FST(M:X group#(R->X->X)))
     ==> SND M a y IN group_carrier(FST M)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`R:R ring`;
      `FST(M:X group#(R->X->X))`;
      `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "rep" ACCEPT_TAC;
    (MAP_EVERY X_GEN_TAC [`f:(num->num)->L`; `x:Y`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `SND (N:Y group#(((num->num)->L)->Y->Y)) f x IN
                group_carrier(FST N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(pr:Y->X->bool) (SND (N:Y group#(((num->num)->L)->Y->Y)) f x) =
                SND (quotient_module (M:X group#(R->X->X)) K)
                  ((ps:((num->num)->L)->R) f) (pr x)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "rep" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `x:Y` th)
    (ASSUME `x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`)) THEN
  STRIP_ASSUME_TAC(MP (SPEC `SND (N:Y group#(((num->num)->L)->Y->Y)) f x` th)
    (ASSUME `SND (N:Y group#(((num->num)->L)->Y->Y)) f x IN
             group_carrier(FST N)`))) THEN
  ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT] THEN
  MP_TAC(ISPECL
   [`R:R ring`;
    `FST(M:X group#(R->X->X))`;
    `SND(M:X group#(R->X->X))`;
    `K:X->bool`] QUOTIENT_MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(MP_TAC o SPECL [`(ps:((num->num)->L)->R) f`; `(prl:Y->X) x`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`FST(M:X group#(R->X->X))`;
    `K:X->bool`;
    `(prl:Y->X) (SND (N:Y group#(((num->num)->L)->Y->Y)) f x)`;
    `SND (M:X group#(R->X->X)) ((ps:((num->num)->L)->R) f) ((prl:Y->X) x)`]
      RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[]);
    (MAP_EVERY X_GEN_TAC [`x:Y`; `y:Y`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul (FST(N:Y group#(((num->num)->L)->Y->Y))) x y IN
                group_carrier(FST N)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
    `(pr:Y->X->bool) (group_mul (FST(N:Y group#(((num->num)->L)->Y->Y))) x y) =
                group_mul (FST(quotient_module (M:X group#(R->X->X)) K)) (pr x)
                  (pr y)` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o
                check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) =
      "group_epimorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[group_homomorphism] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "rep" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `x:Y` th)
    (ASSUME `x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`)) THEN
  STRIP_ASSUME_TAC(MP (SPEC `y:Y` th)
    (ASSUME `y IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`)) THEN
  STRIP_ASSUME_TAC(MP
    (SPEC `group_mul (FST(N:Y group#(((num->num)->L)->Y->Y))) x y` th)
    (ASSUME `group_mul (FST(N:Y group#(((num->num)->L)->Y->Y))) x y IN
             group_carrier(FST N)`))) THEN
  ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_MUL] THEN
  MP_TAC(ISPECL
   [`FST(M:X group#(R->X->X))`;
    `K:X->bool`;
    `(prl:Y->X) (group_mul (FST(N:Y group#(((num->num)->L)->Y->Y))) x y)`;
    `group_mul (FST(M:X group#(R->X->X))) ((prl:Y->X) x) (prl y)`]
      RIGHT_COSET_EQ) THEN
  ASM_SIMP_TAC[GROUP_MUL]);
    (X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
  USE_THEN "rep" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `x:Y` th)
    (ASSUME `x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o check (fun th ->
    try let v,bod = dest_forall(concl th) in
        is_imp bod && is_iff(rand bod) &&
        can (find_term (fun t -> try fst(dest_const t) =
                        "module_ideal_product" with Failure _ -> false)) bod &&
        can (find_term (fun t -> try fst(dest_const t) =
                        "group_id" with Failure _ -> false)) bod
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP_ID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(GSYM RIGHT_COSET_EQ_SUBGROUP) THEN ASM_REWRITE_TAC[])]);;

let PATCHING_LEVEL_QUOTIENT_LIFTS = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X)) t J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) prl.
        local_ring l /\ maximal_ideal l m /\ ~(t = 0) /\
        module R M /\ ring_homomorphism(l,R) hR /\
        finitely_generated_module l (FST M,\a. SND M (hR a)) /\
        patching_level l r (R,hR)
          (quotient_module M (module_ideal_pow l (FST M,\a. SND M (hR a)) m t))
          J (N,ph,ps,pr,d,b) /\
        J SUBSET ring_carrier(powser_ring l {i:num | i < r}) /\
        (!q. q IN J ==> q monomial_1 IN ideal_pow l m t) /\
        (!x. x IN group_carrier(FST N) ==> prl x IN pr x)
        ==> (!i. i < d ==> prl(b i) IN group_carrier(FST M)) /\
            (!c. (!i. i < d
                      ==> c i IN ring_carrier(powser_ring l {i:num | i < r}))
                 ==> group_div (FST M)
                       (prl(group_sum (FST N) {i:num | i < d}
                              (\i. SND N (ph(c i)) (b i))))
                       (group_sum (FST M) {i:num | i < d}
                          (\i. SND M (hR((c i) monomial_1)) (prl(b i)))) IN
                     module_ideal_pow l (FST M,\a. SND M (hR a)) m t) /\
            IMAGE (\a. group_sum (FST M) {i:num | i < d}
                         (\i. SND M (hR(a i)) (prl(b i))))
                  (group_carrier(FST(free_module l {i:num | i < d}))) =
            group_carrier(FST M) /\
            (!a. a IN group_carrier(FST(free_module l {i:num | i < d})) /\
                 group_sum (FST M) {i:num | i < d}
                   (\i. SND M (hR(a i)) (prl(b i))) IN
                 module_ideal_pow l (FST M,\a. SND M (hR a)) m t
                 ==> !i. i < d ==> a i IN ideal_pow l m t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
                 `M:X group#(R->X->X)`; `t:num`; `J:((num->num)->L)->bool`;
                 `N:Y group#(((num->num)->L)->Y->Y)`;
                 `ph:((num->num)->L)->(num->num)->L`;
                 `ps:((num->num)->L)->R`; `pr:Y->X->bool`; `d:num`;
                 `b:num->Y`; `prl:Y->X`]
    PATCHING_LEVEL_QUOTIENT_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rep") (K ALL_TAC)) THEN
  ABBREV_TAC `K =
              module_ideal_pow l (FST(M:X group#(R->X->X)),
                                  \a. SND M ((hR:L->R) a)) (m:L->bool) t` THEN
  SUBGOAL_THEN
    `module (l:L ring) (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
      ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `submodule (R:R ring) (M:X group#(R->X->X)) K /\
                (K:X->bool) normal_subgroup_of FST M /\
                (K:X->bool) subgroup_of FST M` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(K:X->bool) subgroup_of FST(M:X group#(R->X->X))`
      ASSUME_TAC THENL
     [MP_TAC(ISPECL
      [`l:L ring`;
       `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
       `m:L->bool`;
       `t:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
      ASM_REWRITE_TAC[submodule] THEN SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `M:X group#(R->X->X)` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `G:X group`
                   (X_CHOOSE_THEN `e:R->X->X` SUBST_ALL_TAC)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN REWRITE_TAC[submodule] THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN EXPAND_TAC "K" THEN
      MATCH_MP_TAC MODULE_IDEAL_POW_RESTRICT_SCALARS_SMUL THEN
      EXISTS_TAC `R:R ring` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL
       [`R:R ring`;
        `FST(M:X group#(R->X->X))`;
        `SND(M:X group#(R->X->X))`] MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[PAIR; ABELIAN_GROUP_NORMAL_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (R:R ring) (quotient_module (M:X group#(R->X->X)) K)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module_epimorphism (R:R ring) (M:X group#(R->X->X),quotient_module M K)
      (right_coset (FST M) K)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
    [`R:R ring`;
     `FST(M:X group#(R->X->X))`;
     `SND(M:X group#(R->X->X))`;
     `K:X->bool`]
      MODULE_EPIMORPHISM_RIGHT_COSET) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `r:num`;
    `R:R ring`;
    `hR:L->R`;
    `quotient_module (M:X group#(R->X->X)) K`;
    `J:((num->num)->L)->bool`;
    `N:Y group#(((num->num)->L)->Y->Y)`;
    `ph:((num->num)->L)->(num->num)->L`;
    `ps:((num->num)->L)->R`;
    `pr:Y->X->bool`;
    `d:num`;
    `b:num->Y`;
    `ideal_pow l (m:L->bool) t`]
    PATCHING_LEVEL_O_COORDINATES_MOD) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "qspan") (LABEL_TAC "qrel"))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [patching_level] o
              check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) =
    "patching_level" with Failure _ -> false)) THEN
  SUBGOAL_THEN `!i. i < d ==> (prl:Y->X) ((b:num->Y) i) IN
                group_carrier(FST(M:X group#(R->X->X))) /\
                              (pr:Y->X->bool) (b i) =
                              right_coset (FST M) K (prl(b i))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN USE_THEN "rep" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abelian_group(FST(M:X group#(R->X->X))) /\
                abelian_group(FST(quotient_module (M:X group#(R->X->X)) K))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
      [`R:R ring`;
       `FST(M:X group#(R->X->X))`;
       `SND(M:X group#(R->X->X))`]
        MODULE_IMP_ABELIAN_GROUP);
      MP_TAC(ISPECL
       [`R:R ring`;
        `FST(quotient_module (M:X group#(R->X->X)) K)`;
        `SND(quotient_module (M:X group#(R->X->X)) K)`]
          MODULE_IMP_ABELIAN_GROUP)] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
              check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) =
    "module_epimorphism" with Failure _ -> false)) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "csmul")) THEN
  SUBGOAL_THEN
   `!s. (!i. i < d ==> s i IN ring_carrier (R:R ring))
        ==> right_coset (FST(M:X group#(R->X->X))) K
              (group_sum (FST M) {i:num | i < d}
                 (\i. SND M (s i) ((prl:Y->X) ((b:num->Y) i)))) =
            group_sum (FST(quotient_module M K)) {i:num | i < d}
              (\i. SND (quotient_module M K) (s i) ((pr:Y->X->bool) (b i)))`
  (LABEL_TAC "proj") THENL
   [X_GEN_TAC `s:num->R` THEN DISCH_TAC THEN
    SUBGOAL_THEN
      `!i. i < d ==> SND (M:X group#(R->X->X)) ((s:num->R) i)
         ((prl:Y->X) ((b:num->Y) i)) IN group_carrier(FST M)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`R:R ring`;
        `FST(M:X group#(R->X->X))`;
        `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
      ASM_SIMP_TAC[PAIR];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(M:X group#(R->X->X))`;
      `FST(quotient_module (M:X group#(R->X->X)) K)`;
      `right_coset (FST(M:X group#(R->X->X))) K`;
      `{i:num | i < d}`;
      `\i. SND (M:X group#(R->X->X)) ((s:num->R) i)
         ((prl:Y->X) ((b:num->Y) i))`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG_LT] THEN
      ASM_SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM; o_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "csmul" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
    `!c:(num->num)->L. c IN ring_carrier(powser_ring l {i:num | i < r})
                ==> c monomial_1 IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `l:L ring`;
                   `\p:(num->num)->L. p monomial_1`; `c:(num->num)->L`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier l ==> (hR:L->R) a IN ring_carrier R`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    X_GEN_TAC `c:num->(num->num)->L` THEN DISCH_TAC THEN
    ABBREV_TAC
     `x = group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) {i:num | i < d}
            (\i. SND N ((ph:((num->num)->L)->(num->num)->L)
                          ((c:num->(num->num)->L) i)) ((b:num->Y) i))` THEN
    SUBGOAL_THEN
      `(x:Y) IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`
        ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `r:num`;
      `R:R ring`;
      `hR:L->R`;
      `quotient_module (M:X group#(R->X->X)) K`;
      `J:((num->num)->L)->bool`;
      `N:Y group#(((num->num)->L)->Y->Y)`;
      `ph:((num->num)->L)->(num->num)->L`;
      `ps:((num->num)->L)->R`;
      `pr:Y->X->bool`;
      `d:num`;
      `b:num->Y`;
      `c:num->(num->num)->L`]
      PATCHING_LEVEL_PR_SUM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
    USE_THEN "proj"
      (MP_TAC o SPEC `\i. (hR:L->R) ((c:num->(num->num)->L) i monomial_1)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:Y`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    MP_TAC(ISPECL
     [`FST(M:X group#(R->X->X))`;
      `K:X->bool`;
      `(prl:Y->X) x`;
      `group_sum (FST(M:X group#(R->X->X))) {i:num | i < d}
         (\i. SND M ((hR:L->R) ((c:num->(num->num)->L) i monomial_1))
                ((prl:Y->X) ((b:num->Y) i)))`]
      RIGHT_COSET_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_SUM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    MP_TAC(ISPECL
     [`l:L ring`;
      `m:L->bool`;
      `FST(M:X group#(R->X->X))`;
      `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
      `d:num`;
      `\i. (prl:Y->X) ((b:num->Y) i)`] MODULE_SPAN_MOD_MAXIMAL_LOCAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `right_coset (FST(M:X group#(R->X->X))) K x IN
                  group_carrier(FST(quotient_module M K))`
    MP_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_MODULE_ALT; FST; QUOTIENT_GROUP; IN_ELIM_THM] THEN
      EXISTS_TAC `x:X` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "qspan"
      (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:num->L` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!i. i < d ==> (a:num->L) i IN ring_carrier l` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    UNDISCH_TAC
     `right_coset (FST(M:X group#(R->X->X))) K x =
      group_sum (FST(quotient_module M K)) {i:num | i < d}
        (\i. SND (quotient_module M K) ((hR:L->R) ((a:num->L) i))
               ((pr:Y->X->bool) ((b:num->Y) i)))` THEN
    USE_THEN "proj" (MP_TAC o SPEC `\i. (hR:L->R) ((a:num->L) i)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_sum (FST(M:X group#(R->X->X))) {i:num | i < d}
        (\i. SND M ((hR:L->R) ((a:num->L) i)) ((prl:Y->X) ((b:num->Y) i))) IN
        group_carrier(FST M)`
    ASSUME_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE `!s t x:X. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `K:X->bool` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "K" THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
      `m:L->bool`;
      `1`;
      `t:num`] MODULE_IDEAL_POW_ANTIMONO) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[module_ideal_pow; IDEAL_POW_1];
    X_GEN_TAC `a:num->L` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i. i < d ==> (a:num->L) i IN ring_carrier l` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    USE_THEN "qrel" (MP_TAC o SPEC `a:num->L`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "proj" (MP_TAC o SPEC `\i. (hR:L->R) ((a:num->L) i)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
    MP_TAC(ISPECL
     [`FST(M:X group#(R->X->X))`;
      `K:X->bool`] QUOTIENT_GROUP_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`FST(M:X group#(R->X->X))`;
      `K:X->bool`;
      `group_sum (FST(M:X group#(R->X->X))) {i:num | i < d}
         (\i. SND M ((hR:L->R) ((a:num->L) i)) ((prl:Y->X) ((b:num->Y) i)))`]
      RIGHT_COSET_EQ_SUBGROUP) THEN
    ASM_REWRITE_TAC[GROUP_SUM]]);;

let PATCHING_LEVEL_QUOTIENT_LIFTS_SMUL = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X)) t J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) prl crd f c.
        local_ring l /\ maximal_ideal l m /\ ~(t = 0) /\
        module R M /\ ring_homomorphism(l,R) hR /\
        finitely_generated_module l (FST M,\a. SND M (hR a)) /\
        patching_level l r (R,hR)
          (quotient_module M (module_ideal_pow l (FST M,\a. SND M (hR a)) m t))
          J (N,ph,ps,pr,d,b) /\
        J SUBSET ring_carrier(powser_ring l {i:num | i < r}) /\
        (!q. q IN J ==> q monomial_1 IN ideal_pow l m t) /\
        (!x. x IN group_carrier(FST N) ==> prl x IN pr x) /\
        (!x. x IN group_carrier(FST N)
             ==> crd x IN group_carrier(FST(free_module
                   (powser_ring l {i:num | i < r}) {i:num | i < d})) /\
                 group_sum (FST N) {i:num | i < d}
                   (\i. SND N (ph(crd x i)) (b i)) = x) /\
        f IN ring_carrier(powser_ring l {i:num | i < r}) /\
        c IN group_carrier(FST(free_module
               (powser_ring l {i:num | i < r}) {i:num | i < d}))
        ==> group_div (FST M)
              (group_sum (FST M) {i:num | i < d}
                 (\i. SND M (hR(crd (SND N f (group_sum (FST N) {i:num | i < d}
                                     (\i. SND N (ph(c i)) (b i)))) i
                                       monomial_1))
                        (prl(b i))))
              (SND M (ps f) (group_sum (FST M) {i:num | i < d}
                               (\i. SND M (hR((c i) monomial_1))
                                      (prl(b i))))) IN
            module_ideal_pow l (FST M,\a. SND M (hR a)) m t`,
  let SG_TRANS = prove
   (`!G s x y z:X.
        s subgroup_of G /\ x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\ group_div G x y IN s /\ group_div G y z IN s
        ==> group_div G x z IN s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_div G x z = group_mul G (group_div G x y) (group_div G y (z:X))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `!G x y z:X. x IN group_carrier G /\ y IN group_carrier G /\
                    z IN group_carrier G
                    ==> group_div G x z =
                        group_mul G (group_div G x y) (group_div G y z)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_SUBGROUP_MUL]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
                 `M:X group#(R->X->X)`; `t:num`; `J:((num->num)->L)->bool`;
                 `N:Y group#(((num->num)->L)->Y->Y)`;
                 `ph:((num->num)->L)->(num->num)->L`;
                 `ps:((num->num)->L)->R`; `pr:Y->X->bool`; `d:num`;
                 `b:num->Y`; `prl:Y->X`]
    PATCHING_LEVEL_QUOTIENT_REPRESENTATIVES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rep")
    (CONJUNCTS_THEN2 (LABEL_TAC "eqv") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
                 `M:X group#(R->X->X)`; `t:num`; `J:((num->num)->L)->bool`;
                 `N:Y group#(((num->num)->L)->Y->Y)`;
                 `ph:((num->num)->L)->(num->num)->L`;
                 `ps:((num->num)->L)->R`; `pr:Y->X->bool`; `d:num`;
                 `b:num->Y`; `prl:Y->X`]
    PATCHING_LEVEL_QUOTIENT_LIFTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prsum" o CONJUNCT1)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [patching_level] o
              check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) =
    "patching_level" with Failure _ -> false)) THEN
  ABBREV_TAC `K =
              module_ideal_pow l (FST(M:X group#(R->X->X)),
                                  \a. SND M ((hR:L->R) a)) (m:L->bool) t` THEN
  SUBGOAL_THEN `(K:X->bool) subgroup_of FST(M:X group#(R->X->X))`
    ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
      `m:L->bool`;
      `t:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
      ASM_REWRITE_TAC[PAIR];
      SIMP_TAC[submodule]];
    ALL_TAC] THEN
  ABBREV_TAC
   `th = group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) {i:num | i < d}
           (\i. SND N ((ph:((num->num)->L)->(num->num)->L)
                         ((c:num->(num->num)->L) i)) ((b:num->Y) i))` THEN
  SUBGOAL_THEN `(th:Y) IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`
    ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `SND (N:Y group#(((num->num)->L)->Y->Y)) f (th:Y) IN
                group_carrier(FST N)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
    [`powser_ring (l:L ring) {i:num | i < r}`;
     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
     `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ps:((num->num)->L)->R) f IN ring_carrier R` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `cf = (crd:Y->num->(num->num)->L)
                (SND (N:Y group#(((num->num)->L)->Y->Y)) f th)` THEN
  SUBGOAL_THEN
   `(cf:num->(num->num)->L) IN
    group_carrier(FST(free_module (powser_ring (l:L ring) {i:num | i < r})
                        {i:num | i < d})) /\
    group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) {i:num | i < d}
      (\i. SND N ((ph:((num->num)->L)->(num->num)->L) (cf i)) ((b:num->Y) i)) =
    SND N f th`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cf" THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let v,bod = dest_forall(concl th) in
          is_imp bod && can
            (find_term (fun t -> try fst(dest_var t) =
                        "crd" with Failure _ -> false)) bod
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i < d ==> (c:num->(num->num)->L) i IN
         ring_carrier(powser_ring l {i:num | i < r})) /\
    (!i. i < d ==> (cf:num->(num->num)->L) i IN
         ring_carrier(powser_ring l {i:num | i < r}))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))
                ==> (prl:Y->X) x IN group_carrier(FST(M:X group#(R->X->X)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "rep" (MP_TAC o SPEC `x:Y`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c'. (!i. i < d ==> c' i IN ring_carrier(powser_ring l {i:num | i < r}))
         ==> group_sum (FST(M:X group#(R->X->X))) {i:num | i < d}
               (\i. SND M ((hR:L->R) ((c':num->(num->num)->L) i monomial_1))
                      ((prl:Y->X) ((b:num->Y) i)))
             IN group_carrier(FST M)`
  ASSUME_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (M:X group#(R->X->X)) ((ps:((num->num)->L)->R) f)
      (group_sum (FST M) {i:num | i < d}
         (\i. SND M ((hR:L->R) ((c:num->(num->num)->L) i monomial_1))
                ((prl:Y->X) ((b:num->Y) i))))
    IN group_carrier(FST M) /\
    SND (M:X group#(R->X->X)) ((ps:((num->num)->L)->R) f) ((prl:Y->X) th) IN
    group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
    [`R:R ring`;
     `FST(M:X group#(R->X->X))`;
     `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SG_TRANS THEN
  EXISTS_TAC `(prl:Y->X) (SND (N:Y group#(((num->num)->L)->Y->Y)) f th)` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "prsum" (MP_TAC o SPEC `cf:num->(num->num)->L`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_div (FST(M:X group#(R->X->X)))
        (group_sum (FST M) {i:num | i < d}
           (\i. SND M ((hR:L->R) ((cf:num->(num->num)->L) i monomial_1))
                  ((prl:Y->X) ((b:num->Y) i))))
        (prl (SND (N:Y group#(((num->num)->L)->Y->Y)) f th)) =
      group_inv (FST M)
        (group_div (FST M) (prl (SND N f th))
           (group_sum (FST M) {i:num | i < d}
              (\i. SND M (hR (cf i monomial_1)) (prl (b i)))))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `!G x y:X. x IN group_carrier G /\ y IN group_carrier G
                  ==> group_div G y x = group_inv G (group_div G x y)`) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC SG_TRANS THEN
  EXISTS_TAC `SND (M:X group#(R->X->X)) ((ps:((num->num)->L)->R) f)
                ((prl:Y->X) th)` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL
   [`R:R ring`;
    `FST(M:X group#(R->X->X))`;
    `SND(M:X group#(R->X->X))`] MODULE_SMUL_DIV) THEN
  ASM_REWRITE_TAC[PAIR] THEN
  DISCH_THEN(fun th -> W(fun (asl,w) ->
    let x = lhand w in
    let a = rand(rator(lhand x)) and p = rand(lhand x) and q = rand(rand x) in
    MP_TAC(SPECL [a; p; q] th))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  EXPAND_TAC "K" THEN
  MATCH_MP_TAC MODULE_IDEAL_POW_RESTRICT_SCALARS_SMUL THEN
  EXISTS_TAC `R:R ring` THEN ASM_REWRITE_TAC[PAIR] THEN
  USE_THEN "prsum" (MP_TAC o SPEC `c:num->(num->num)->L`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let PATCHING_LEVEL_RANK_MOD = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X)) t J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) de (e:num->X).
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ ~(t = 0) /\
        module R M /\ ring_homomorphism(l,R) hR /\
        (!i. i < de ==> e i IN group_carrier(FST M)) /\
        module_isomorphism l
          (free_module l {i:num | i < de},(FST M,\a. SND M (hR a)))
          (\a. group_sum (FST M) {i:num | i < de}
                 (\i. SND M (hR(a i)) (e i))) /\
        patching_level l r (R,hR)
          (quotient_module M (module_ideal_pow l (FST M,\a. SND M (hR a)) m t))
          J (N,ph,ps,pr,d,b) /\
        J SUBSET ring_carrier(powser_ring l {i:num | i < r}) /\
        (!q. q IN J ==> q monomial_1 IN ideal_pow l m t)
        ==> d = de`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `module l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST] o
    check (fun th -> can
             (find_term (fun x -> try fst(dest_const x) = "module_isomorphism"
                                              with Failure _ -> false))
                                                (concl th))) THEN
  SUBGOAL_THEN
   `finitely_generated_module l
      (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) {i:num | i < de}`;
                   `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                   `\a. group_sum (FST(M:X group#(R->X->X))) {i:num | i < de}
                          (\i. SND M ((hR:L->R)(a i)) ((e:num->X) i))`]
      FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
                 FINITE_NUMSEG_LT; MODULE_EPIMORPHISM_GEN; FST];
    ALL_TAC] THEN
  ABBREV_TAC `K =
              module_ideal_pow l (FST(M:X group#(R->X->X)),
                                  \a. SND M ((hR:L->R) a)) (m:L->bool) t` THEN
  SUBGOAL_THEN `(K:X->bool) subgroup_of FST(M:X group#(R->X->X))`
    ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
      `m:L->bool`;
      `t:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
    ASM_SIMP_TAC[submodule];
    ALL_TAC] THEN
  ABBREV_TAC `prl = \x:Y. @y:X. y IN (pr:Y->X->bool) x` THEN
  SUBGOAL_THEN `!x. x IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))
                    ==> (prl:Y->X) x IN (pr:Y->X->bool) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:Y` THEN DISCH_TAC THEN EXPAND_TAC "prl" THEN
    REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [patching_level] o
                check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "patching_level"
      with Failure _ -> false)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o CONJUNCT1 o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
        with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
    MP_TAC(ISPECL
     [`FST(M:X group#(R->X->X))`;
      `K:X->bool`] (CONJUNCT1 QUOTIENT_GROUP)) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL
      [`R:R ring`;
       `FST(M:X group#(R->X->X))`;
       `SND(M:X group#(R->X->X))`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[PAIR; ABELIAN_GROUP_NORMAL_SUBGROUP];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:X` THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
                 `M:X group#(R->X->X)`; `t:num`; `J:((num->num)->L)->bool`;
                 `N:Y group#(((num->num)->L)->Y->Y)`;
                 `ph:((num->num)->L)->(num->num)->L`;
                 `ps:((num->num)->L)->R`; `pr:Y->X->bool`; `d:num`;
                 `b:num->Y`; `prl:Y->X`]
    PATCHING_LEVEL_QUOTIENT_LIFTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  ABBREV_TAC `S =
              ring_carrier(quotient_ring l (ideal_pow l (m:L->bool) t))` THEN
  SUBGOAL_THEN `FINITE(S:(L->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal l (ideal_pow l (m:L->bool) t)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {right_coset (FST(M:X group#(R->X->X))) K x |x| x IN
          group_carrier(FST M)} =
    CARD(S:(L->bool)->bool) EXP d`
  MP_TAC THENL
   [EXPAND_TAC "S" THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `ideal_pow l (m:L->bool) t`;
      `FST(M:X group#(R->X->X))`;
      `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
      `K:X->bool`;
      `d:num`;
      `\i. (prl:Y->X) ((b:num->Y) i)`] MODULE_CARD_COSETS_SPANNING) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" &&
            can (find_term ((=) `prl:Y->X`)) (concl th)
        with Failure _ -> false)) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `x:X`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->L` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `a:num->L` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[GROUP_DIV_REFL; GROUP_SUM] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:num->L` THEN DISCH_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          try let v,bod = dest_forall(concl th) in
              is_imp bod && can (find_term ((=) `prl:Y->X`)) bod &&
              is_forall(rand bod)
          with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN EXPAND_TAC "K" THEN
        MP_TAC(ISPECL
         [`l:L ring`;
          `FST(M:X group#(R->X->X))`;
          `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
          `m:L->bool`;
          `t:num`;
          `{i:num | i < d}`;
          `a:num->L`;
          `\i. (prl:Y->X) ((b:num->Y) i)`] MODULE_IDEAL_POW_GROUP_SUM) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[IN_ELIM_THM] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
        EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD {right_coset (FST(M:X group#(R->X->X))) K x |x| x IN
          group_carrier(FST M)} =
    CARD(S:(L->bool)->bool) EXP de`
  SUBST1_TAC THENL
   [EXPAND_TAC "S" THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `ideal_pow l (m:L->bool) t`;
      `FST(M:X group#(R->X->X))`;
      `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
      `K:X->bool`;
      `de:num`;
      `e:num->X`] MODULE_CARD_COSETS_SPANNING) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" &&
            can (find_term ((=) `e:num->X`)) (concl th)
        with Failure _ -> false)) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN DISCH_THEN(MP_TAC o SPEC `x:X`) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num->L` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `a:num->L` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[GROUP_DIV_REFL; GROUP_SUM] THEN
      MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `a:num->L` THEN DISCH_TAC THEN EQ_TAC THENL
       [ALL_TAC;
        DISCH_TAC THEN EXPAND_TAC "K" THEN
        MP_TAC(ISPECL [`l:L ring`; `FST(M:X group#(R->X->X))`;
                       `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
                       `m:L->bool`; `t:num`; `{i:num | i < de}`; `a:num->L`;
                       `e:num->X`] MODULE_IDEAL_POW_GROUP_SUM) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[IN_ELIM_THM]] THEN
      EXPAND_TAC "K" THEN REWRITE_TAC[module_ideal_pow; FST] THEN
      MP_TAC(ISPECL
       [`l:L ring`; `free_module (l:L ring) {i:num | i < de}`;
        `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
        `\a. group_sum (FST(M:X group#(R->X->X))) {i:num | i < de}
               (\i. SND M ((hR:L->R)(a i)) ((e:num->X) i))`;
        `ideal_pow l (m:L->bool) t`;
        `group_carrier(FST(free_module (l:L ring) {i:num | i < de}))`]
       MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[MODULE_FREE_MODULE; SUBSET_REFL; FST;
                   RING_IDEAL_IMP_SUBSET] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->L` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(a:num->L) = c` SUBST1_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          try let vs,bod = strip_forall(concl th) in
              length vs = 2 && is_imp bod && is_eq(rand bod)
          with Failure _ -> false)) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[IN_ELIM_THM]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= CARD(S:(L->bool)->bool)` ASSUME_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[EQ_EXP] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= n ==> ~(n = 0) /\ ~(n = 1)`] THEN
    MESON_TAC[]] THEN
  SUBGOAL_THEN `ideal_pow l (m:L->bool) t SUBSET m` ASSUME_TAC THENL
   [MP_TAC(ISPECL
    [`l:L ring`;
     `m:L->bool`;
     `1`;
     `t:num`] IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; IDEAL_POW_1;
                 ARITH_RULE `1 <= t <=> ~(t = 0)`];
    ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD {ring_0(quotient_ring l (ideal_pow l (m:L->bool) t)),
          ring_1(quotient_ring l (ideal_pow l (m:L->bool) t))}` THEN
  CONJ_TAC THENL
   [SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    COND_CASES_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "ring_0"
                               with Failure _ -> false)) (concl th))) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; QUOTIENT_RING_1] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_pow l (m:L->bool) t`; `ring_1(l:L ring)`]
      RING_COSET_EQ_IDEAL) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    ASM_SMT_TAC[PROPER_IDEAL; MAXIMAL_IMP_PROPER_IDEAL; SUBSET];
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
    MESON_TAC[RING_0; RING_1]]);;

let PATCHING_LEVEL_UNIFORM_BOUND = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X)) J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) mB k.
        local_ring(powser_ring l {i:num | i < r}) /\
        maximal_ideal (powser_ring l {i:num | i < r}) mB /\
        FINITE(ring_carrier(quotient_ring (powser_ring l {i:num | i < r})
                 (ideal_pow (powser_ring l {i:num | i < r}) mB k))) /\
        patching_level l r (R,hR) M J (N,ph,ps,pr,d,b)
        ==> module_ideal_pow (powser_ring l {i:num | i < r}) N mB
              (CARD(ring_carrier(quotient_ring (powser_ring l {i:num | i < r})
                 (ideal_pow (powser_ring l {i:num | i < r}) mB k))) EXP d)
            SUBSET
            module_ideal_pow (powser_ring l {i:num | i < r})
              (FST N,\a. SND N (ph a)) mB k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              MATCH_MP PATCHING_LEVEL_TWISTED_EPIMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [patching_level] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "patching_level" with Failure _ -> false)) THEN
  STRIP_TAC THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `Q = ring_carrier(quotient_ring B
          (ideal_pow B (mB:((num->num)->L)->bool) k))` THEN
  ABBREV_TAC
   `th = \c. group_sum (FST(N:Y group#(((num->num)->L)->Y->Y)))
               {i:num | i < d}
               (\i. SND N ((ph:((num->num)->L)->(num->num)->L) (c i))
                          ((b:num->Y) i))` THEN
  SUBGOAL_THEN `ring_ideal B (mB:((num->num)->L)->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_pow B (mB:((num->num)->L)->bool) k SUBSET ring_carrier
    (B:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`;
    `N:Y group#(((num->num)->L)->Y->Y)`;
    `module_ideal_pow B (FST(N:Y group#(((num->num)->L)->Y->Y)),
                         \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))
       (mB:((num->num)->L)->bool) k`;
    `IMAGE (\C. (th:(num->(num->num)->L)->Y)
                  (RESTRICTION {i:num | i < d}
                     (\i. @x:(num->num)->L. x IN C i)))
           {C | (!i. i IN {i:num | i < d}
                     ==> C i IN (Q:(((num->num)->L)->bool)->bool)) /\
                (!i. ~(i IN {i:num | i < d}) ==> C i = ARB)}`]
   MODULE_IDEAL_POW_SUBSET_FINITE_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[module_ideal_pow; FST] THEN
      MP_TAC(ISPECL
       [`B:((num->num)->L) ring`; `FST(N:Y group#(((num->num)->L)->Y->Y))`;
        `SND(N:Y group#(((num->num)->L)->Y->Y))`;
        `ph:((num->num)->L)->(num->num)->L`;
        `ideal_pow B (mB:((num->num)->L)->bool) k`]
       SUBMODULE_TWISTED_MODULE_IDEAL_PRODUCT) THEN
      ASM_REWRITE_TAC[PAIR];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      EXPAND_TAC "th" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM];
      ALL_TAC] THEN
    X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?c. c IN group_carrier(FST(free_module (B:((num->num)->L) ring)
                                 {i:num | i < d})) /\
          (th:(num->(num->num)->L)->Y) c = x`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `IMAGE (th:(num->(num->num)->L)->Y)
          (group_carrier(FST(free_module (B:((num->num)->L) ring)
                                {i:num | i < d}))) =
        group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))` THEN
      ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < d ==> (c:num->(num->num)->L) i IN ring_carrier
      (B:((num->num)->L) ring)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC
     `c' = RESTRICTION {i:num | i < d}
             (\i. @x:(num->num)->L.
                    x IN ring_coset (B:((num->num)->L) ring) (ideal_pow B mB k)
                           ((c:num->(num->num)->L) i))` THEN
    SUBGOAL_THEN
     `!i. i < d ==> (c':num->(num->num)->L) i IN ring_carrier B /\
                    ring_sub B (c' i) ((c:num->(num->num)->L) i) IN
                    ideal_pow B mB k`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "c'" THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_COSET_CHOICE THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    EXISTS_TAC `(th:(num->(num->num)->L)->Y) c'` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC
       `RESTRICTION {i:num | i < d}
          (\i. ring_coset (B:((num->num)->L) ring) (ideal_pow B mB k)
                 ((c:num->(num->num)->L) i))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN EXPAND_TAC "c'" THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:num` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "Q" THEN
          SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
          EXISTS_TAC `(c:num->(num->num)->L) i` THEN ASM_SIMP_TAC[];
          SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(c':num->(num->num)->L) IN
      group_carrier(FST(free_module (B:((num->num)->L) ring) {i:num | i < d}))`
    ASSUME_TAC THENL
     [EXPAND_TAC "c'" THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `ideal_pow B (mB:((num->num)->L)->bool) k`;
                     `(c:num->(num->num)->L) i`] RING_COSET_CHOICE) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    UNDISCH_TAC `(th:(num->(num->num)->L)->Y) c = x` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_div (FST(N:Y group#(((num->num)->L)->Y->Y)))
        ((th:(num->(num->num)->L)->Y) c) (th c') =
      th (group_div (FST(free_module (B:((num->num)->L) ring)
                         {i:num | i < d})) c c')`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `free_module (B:((num->num)->L) ring) {i:num | i < d}`;
                     `(FST(N:Y group#(((num->num)->L)->Y->Y)),
                       \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
                     `th:(num->(num->num)->L)->Y`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[module_ideal_pow; FST] THEN
    MP_TAC(ISPECL
     [`B:((num->num)->L) ring`;
      `free_module (B:((num->num)->L) ring) {i:num | i < d}`;
      `(FST(N:Y group#(((num->num)->L)->Y->Y)),
        \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
      `th:(num->(num->num)->L)->Y`;
      `ideal_pow B (mB:((num->num)->L)->bool) k`;
      `group_carrier(FST(free_module (B:((num->num)->L) ring)
                          {i:num | i < d}))`]
     MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; SUBSET_REFL; FST] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FREE_MODULE_INV_DIV] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `(c':num->(num->num)->L) i`;
                     `(c:num->(num->num)->L) i`] RING_NEG_SUB) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
               `t SUBSET u ==> u SUBSET s ==> t SUBSET (s:Y->bool)`) THEN
  MATCH_MP_TAC MODULE_IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS
   `CARD {C | (!i. i IN {i:num | i < d}
                   ==> C i IN (Q:(((num->num)->L)->bool)->bool)) /\
              (!i. ~(i IN {i:num | i < d}) ==> C i = ARB)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_LE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ASM_SIMP_TAC[CARD_FUNSPACE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]);;

let PATCHING_M_BOUND_SPANNING = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X)) ps d (e:num->X) mB k.
        local_ring(powser_ring l {i:num | i < r}) /\
        maximal_ideal (powser_ring l {i:num | i < r}) mB /\
        ring_ideal l m /\
        FINITE(ring_carrier(quotient_ring l (ideal_pow l m k))) /\
        module R M /\ ring_homomorphism(l,R) hR /\
        ring_homomorphism(powser_ring l {i:num | i < r},R) ps /\
        (!i. i < d ==> e i IN group_carrier(FST M)) /\
        IMAGE (\a. group_sum (FST M) {i:num | i < d}
                     (\i. SND M (hR(a i)) (e i)))
              (group_carrier(FST(free_module l {i:num | i < d}))) =
        group_carrier(FST M)
        ==> module_ideal_pow (powser_ring l {i:num | i < r})
              (FST M,\f. SND M (ps f)) mB
              (CARD(ring_carrier(quotient_ring l (ideal_pow l m k))) EXP d)
            SUBSET module_ideal_pow l (FST M,\a. SND M (hR a)) m k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism l
      (free_module l {i:num | i < d},
       (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a)))
      (\a. group_sum (FST M) {i:num | i < d}
             (\i. SND M (hR(a i)) ((e:num->X) i)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `{i:num | i < d}`;
                   `FST(M:X group#(R->X->X))`;
                   `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
                   `e:num->X`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC `Q = ring_carrier(quotient_ring l
                               (ideal_pow l (m:L->bool) k))` THEN
  ABBREV_TAC
   `th = \a. group_sum (FST(M:X group#(R->X->X))) {i:num | i < d}
               (\i. SND M ((hR:L->R) (a i)) ((e:num->X) i))` THEN
  SUBGOAL_THEN `ideal_pow l (m:L->bool) k SUBSET ring_carrier l` ASSUME_TAC
  THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
         ALL_TAC] THEN
  SUBGOAL_THEN
   `module (B:((num->num)->L) ring)
      (FST(M:X group#(R->X->X)),\f. SND M ((ps:((num->num)->L)->R) f))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_SIMP_TAC[PAIR; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`;
    `(FST(M:X group#(R->X->X)),\f. SND M ((ps:((num->num)->L)->R) f))`;
    `module_ideal_pow l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))
       (m:L->bool) k`;
    `IMAGE (\C. (th:(num->L)->X)
                  (RESTRICTION {i:num | i < d} (\i. @x:L. x IN C i)))
           {C | (!i. i IN {i:num | i < d} ==> C i IN (Q:(L->bool)->bool)) /\
                (!i. ~(i IN {i:num | i < d}) ==> C i = ARB)}`]
   MODULE_IDEAL_POW_SUBSET_FINITE_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FST] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(ISPEC `l:L ring` SUBMODULE_IMP_SUBGROUP) THEN
        EXISTS_TAC `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)` THEN
        MP_TAC(ISPECL [`l:L ring`;
                       `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                       `m:L->bool`; `k:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`f:(num->num)->L`; `y:X`] THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`l:L ring`;
        `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
        `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
        `m:L->bool`;
        `SND (M:X group#(R->X->X)) ((ps:((num->num)->L)->R) f)`; `k:num`]
       MODULE_HOMOMORPHISM_MODULE_IDEAL_POW_SUBSET) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [SUBGOAL_THEN `(ps:((num->num)->L)->R) f IN ring_carrier R`
        ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                        RING_EPIMORPHISM_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; FST; SND] THEN CONJ_TAC THENL
         [REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                         `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
          MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                         `SND(M:X group#(R->X->X))`] MODULE_SMUL_MUL) THEN
          MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                         `SND(M:X group#(R->X->X))`] MODULE_SMUL_INV) THEN
          MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                         `SND(M:X group#(R->X->X))`] MODULE_SMUL_ID) THEN
          ASM_REWRITE_TAC[PAIR] THEN ASM_SIMP_TAC[];
          MAP_EVERY X_GEN_TAC [`a:L`; `z:X`] THEN STRIP_TAC THEN
          SUBGOAL_THEN `(hR:L->R) a IN ring_carrier R` ASSUME_TAC THENL
           [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
          MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                         `SND(M:X group#(R->X->X))`] MODULE_MUL_SMUL) THEN
          ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
          FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
            (CONJ (ASSUME `(ps:((num->num)->L)->R) f IN ring_carrier R`)
             (CONJ (ASSUME `(hR:L->R) a IN ring_carrier R`)
                   (ASSUME `(z:X) IN
                            group_carrier(FST(M:X group#(R->X->X)))`))));
            GSYM(MATCH_MP th
            (CONJ (ASSUME `(hR:L->R) a IN ring_carrier R`)
             (CONJ (ASSUME `(ps:((num->num)->L)->R) f IN ring_carrier R`)
                   (ASSUME `(z:X) IN
                            group_carrier(FST(M:X group#(R->X->X)))`))))]) THEN
          AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
          ASM_REWRITE_TAC[]];
        DISCH_THEN(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
      EXPAND_TAC "th" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM];
      ALL_TAC] THEN
    X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier(FST(free_module (l:L ring) {i:num | i < d})) /\
          (th:(num->L)->X) a = y`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC
       `IMAGE (th:(num->L)->X)
          (group_carrier(FST(free_module (l:L ring) {i:num | i < d}))) =
        group_carrier(FST(M:X group#(R->X->X)))` THEN
      ASM_REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < d ==> (a:num->L) i IN ring_carrier l`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ABBREV_TAC
     `a' = RESTRICTION {i:num | i < d}
             (\i. @x:L. x IN ring_coset l (ideal_pow l m k)
              ((a:num->L) i))` THEN
    SUBGOAL_THEN
     `!i. i < d ==> (a':num->L) i IN ring_carrier l /\
                    ring_sub l (a' i) ((a:num->L) i) IN ideal_pow l m k`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "a'" THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC RING_COSET_CHOICE THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    EXISTS_TAC `(th:(num->L)->X) a'` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC
       `RESTRICTION {i:num | i < d}
          (\i. ring_coset l (ideal_pow l (m:L->bool) k) ((a:num->L) i))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN EXPAND_TAC "a'" THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN X_GEN_TAC `i:num` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THENL
         [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "Q" THEN
          SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
          REWRITE_TAC[IN_ELIM_THM] THEN
          EXISTS_TAC `(a:num->L) i` THEN ASM_SIMP_TAC[];
          SIMP_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(a':num->L) IN group_carrier(FST(free_module (l:L ring) {i:num | i < d}))`
    ASSUME_TAC THENL
     [EXPAND_TAC "a'" THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `ideal_pow l (m:L->bool) k`;
                     `(a:num->L) i`] RING_COSET_CHOICE) THEN
      ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW];
      ALL_TAC] THEN
    UNDISCH_TAC `(th:(num->L)->X) a = y` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `group_div (FST(M:X group#(R->X->X))) ((th:(num->L)->X) a) (th a') =
      th (group_div (FST(free_module (l:L ring) {i:num | i < d})) a a')`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) {i:num | i < d}`;
                     `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                     `th:(num->L)->X`]
        MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[module_ideal_pow; FST] THEN
    MP_TAC(ISPECL
     [`l:L ring`; `free_module (l:L ring) {i:num | i < d}`;
      `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
      `th:(num->L)->X`; `ideal_pow l (m:L->bool) k`;
      `group_carrier(FST(free_module (l:L ring) {i:num | i < d}))`]
     MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; SUBSET_REFL; FST] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FREE_MODULE_INV_DIV] THEN
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MP_TAC(ISPECL [`l:L ring`; `(a':num->L) i`; `(a:num->L) i`]
        RING_NEG_SUB) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
               `t SUBSET u ==> u SUBSET s ==> t SUBSET (s:X->bool)`) THEN
  MATCH_MP_TAC MODULE_IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD {C | (!i. i IN {i:num | i < d} ==> C i IN (Q:(L->bool)->bool)) /\
              (!i. ~(i IN {i:num | i < d}) ==> C i = ARB)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_LE THEN MATCH_MP_TAC FINITE_FUNSPACE THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT];
    ASM_SIMP_TAC[CARD_FUNSPACE; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; LE_REFL]]);;

let PATCHING_LEVEL_ACTION_CONTINUOUS = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X)) J
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y) mB k crd
    f f' c c'.
        local_ring(powser_ring l {i:num | i < r}) /\
        maximal_ideal (powser_ring l {i:num | i < r}) mB /\
        FINITE(ring_carrier(quotient_ring (powser_ring l {i:num | i < r})
                 (ideal_pow (powser_ring l {i:num | i < r}) mB k))) /\
        patching_level l r (R,hR) M J (N,ph,ps,pr,d,b) /\
        J SUBSET ideal_pow (powser_ring l {i:num | i < r}) mB k /\
        (!x. x IN group_carrier(FST N)
             ==> crd x IN group_carrier(FST(free_module
                            (powser_ring l {i:num | i < r}) {i:num | i < d})) /\
                 group_sum (FST N) {i:num | i < d}
                   (\i. SND N (ph(crd x i)) (b i)) = x) /\
        f IN ring_carrier(powser_ring l {i:num | i < r}) /\
        f' IN ring_carrier(powser_ring l {i:num | i < r}) /\
        c IN group_carrier(FST(free_module
               (powser_ring l {i:num | i < r}) {i:num | i < d})) /\
        c' IN group_carrier(FST(free_module
                (powser_ring l {i:num | i < r}) {i:num | i < d})) /\
        ring_sub (powser_ring l {i:num | i < r}) f f' IN
        ideal_pow (powser_ring l {i:num | i < r}) mB
          (CARD(ring_carrier(quotient_ring (powser_ring l {i:num | i < r})
                 (ideal_pow (powser_ring l {i:num | i < r}) mB k))) EXP d) /\
        (!i. i < d
             ==> ring_sub (powser_ring l {i:num | i < r}) (c i) (c' i) IN
                 ideal_pow (powser_ring l {i:num | i < r}) mB k)
        ==> !i. i < d
                ==> ring_sub (powser_ring l {i:num | i < r})
                      (crd (SND N f (group_sum (FST N) {i:num | i < d}
                                       (\i. SND N (ph(c i)) (b i)))) i)
                      (crd (SND N f' (group_sum (FST N) {i:num | i < d}
                                        (\i. SND N (ph(c' i)) (b i)))) i)
                    IN ideal_pow (powser_ring l {i:num | i < r}) mB k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
                 `M:X group#(R->X->X)`; `J:((num->num)->L)->bool`;
                 `N:Y group#(((num->num)->L)->Y->Y)`;
                 `ph:((num->num)->L)->(num->num)->L`;
                 `ps:((num->num)->L)->R`; `pr:Y->X`; `d:num`; `b:num->Y`;
                 `mB:((num->num)->L)->bool`; `k:num`]
    PATCHING_LEVEL_UNIFORM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
              MATCH_MP PATCHING_LEVEL_TWISTED_EPIMORPHISM) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [patching_level] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "patching_level" with Failure _ -> false)) THEN
  STRIP_TAC THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `th = \c. group_sum (FST(N:Y group#(((num->num)->L)->Y->Y)))
               {i:num | i < d}
               (\i. SND N ((ph:((num->num)->L)->(num->num)->L) (c i))
                          ((b:num->Y) i))` THEN
  ABBREV_TAC
   `s = module_ideal_pow (B:((num->num)->L) ring)
          (FST(N:Y group#(((num->num)->L)->Y->Y)),
           \a. SND N ((ph:((num->num)->L)->(num->num)->L) a)) mB k` THEN
  SUBGOAL_THEN `ring_ideal (B:((num->num)->L) ring) mB` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule (B:((num->num)->L) ring) (N:Y group#(((num->num)->L)->Y->Y)) s`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[module_ideal_pow; FST] THEN
    MP_TAC(ISPECL
     [`B:((num->num)->L) ring`; `FST(N:Y group#(((num->num)->L)->Y->Y))`;
      `SND(N:Y group#(((num->num)->L)->Y->Y))`;
      `ph:((num->num)->L)->(num->num)->L`;
      `ideal_pow B (mB:((num->num)->L)->bool) k`]
     SUBMODULE_TWISTED_MODULE_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[PAIR; RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:Y->bool) subgroup_of FST(N:Y group#(((num->num)->L)->Y->Y))`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN group_carrier(FST(free_module (B:((num->num)->L) ring)
                                 {i:num | i < d})) /\
        (!i. i < d ==> c i IN ideal_pow B mB k)
        ==> (th:(num->(num->num)->L)->Y) c IN s`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:num->(num->num)->L` THEN STRIP_TAC THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[module_ideal_pow; FST] THEN
    MP_TAC(ISPECL
     [`B:((num->num)->L) ring`;
      `free_module (B:((num->num)->L) ring) {i:num | i < d}`;
      `(FST(N:Y group#(((num->num)->L)->Y->Y)),
        \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
      `th:(num->(num->num)->L)->Y`;
      `ideal_pow B (mB:((num->num)->L)->bool) k`;
      `group_carrier(FST(free_module (B:((num->num)->L) ring)
                          {i:num | i < d}))`]
     MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; SUBSET_REFL; FST] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    SIMP_TAC[MODULE_IDEAL_PRODUCT_FREE_MODULE; RING_IDEAL_IDEAL_POW] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(th:(num->(num->num)->L)->Y) c IN
    group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y))) /\
    (th:(num->(num->num)->L)->Y) c' IN group_carrier(FST N)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND (N:Y group#(((num->num)->L)->Y->Y)) f
      ((th:(num->(num->num)->L)->Y) c) IN group_carrier(FST N) /\
    SND (N:Y group#(((num->num)->L)->Y->Y)) f'
      ((th:(num->(num->num)->L)->Y) c') IN group_carrier(FST N)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN(fun t -> ASM_SIMP_TAC[t]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (FST(N:Y group#(((num->num)->L)->Y->Y)))
      (SND N f ((th:(num->(num->num)->L)->Y) c)) (SND N f' (th c')) IN s`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub (B:((num->num)->L) ring) f f' IN ring_carrier B`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_div (FST(N:Y group#(((num->num)->L)->Y->Y)))
        (SND N f ((th:(num->(num->num)->L)->Y) c)) (SND N f' (th c')) =
      group_mul (FST N) (SND N (ring_sub (B:((num->num)->L) ring) f f') (th c))
                        (SND N f' (group_div (FST N) (th c) (th c')))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`]
        MODULE_SUB_SMUL) THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`]
        MODULE_SMUL_DIV) THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(GROUP_RULE
       `!G a b c:Y. a IN group_carrier G /\ b IN group_carrier G /\
                    c IN group_carrier G
                    ==> group_div G a c =
                        group_mul G (group_div G a b) (group_div G b c)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE `!s t x:Y. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC
       `module_ideal_pow (B:((num->num)->L) ring)
          (N:Y group#(((num->num)->L)->Y->Y)) mB
          (CARD(ring_carrier(quotient_ring B (ideal_pow B mB k))) EXP d)` THEN
      CONJ_TAC THENL [ALL_TAC; EXPAND_TAC "s" THEN ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[module_ideal_pow] THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`]
        MODULE_IDEAL_PRODUCT_INC) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
      UNDISCH_TAC
       `submodule (B:((num->num)->L) ring)
          (N:Y group#(((num->num)->L)->Y->Y)) s` THEN
      ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[submodule] THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_div (FST(N:Y group#(((num->num)->L)->Y->Y)))
          ((th:(num->(num->num)->L)->Y) c) (th c') =
        th (group_div (FST(free_module (B:((num->num)->L) ring)
                             {i:num | i < d})) c c')`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                       `free_module (B:((num->num)->L) ring) {i:num | i < d}`;
                       `(FST(N:Y group#(((num->num)->L)->Y->Y)),
                         \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
                       `th:(num->(num->num)->L)->Y`]
          MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
        REWRITE_TAC[FST] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_DIV; FREE_MODULE_INV_DIV; RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `z = SND (N:Y group#(((num->num)->L)->Y->Y)) f
          ((th:(num->(num->num)->L)->Y) c)` THEN
  ABBREV_TAC
   `z' = SND (N:Y group#(((num->num)->L)->Y->Y)) f'
           ((th:(num->(num->num)->L)->Y) c')` THEN
  SUBGOAL_THEN
   `crd (z:Y) IN group_carrier(FST(free_module (B:((num->num)->L) ring)
                                     {i:num | i < d})) /\
    (th:(num->(num->num)->L)->Y) (crd z) = z /\
    crd (z':Y) IN group_carrier(FST(free_module B {i:num | i < d})) /\
    th (crd z') = z'`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) {i:num | i < d}
      (\i. SND N ((ph:((num->num)->L)->(num->num)->L) (c i)) ((b:num->Y) i)) =
    (th:(num->(num->num)->L)->Y) c /\
    group_sum (FST N) {i:num | i < d} (\i. SND N (ph (c' i)) (b i)) = th c'`
  (fun t -> REWRITE_TAC[t]) THENL
  [EXPAND_TAC "th" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!e. e IN group_carrier(FST(free_module (B:((num->num)->L) ring)
                                 {i:num | i < d})) /\
        (th:(num->(num->num)->L)->Y) e =
        group_id(FST(N:Y group#(((num->num)->L)->Y->Y)))
        ==> !i. i IN {i:num | i < d} ==> e i IN J`
  ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`B:((num->num)->L) ring`; `{i:num | i < d}`;
    `(FST(N:Y group#(((num->num)->L)->Y->Y)),
      \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
    `th:(num->(num->num)->L)->Y`; `J:((num->num)->L)->bool`;
    `ideal_pow B (mB:((num->num)->L)->bool) k`;
    `group_div (FST(free_module (B:((num->num)->L) ring) {i:num | i < d}))
       (crd (z:Y)) (crd (z':Y))`]
   MODULE_HOMOMORPHISM_FREE_MODULE_IDEAL_PRODUCT) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; GROUP_DIV] THEN
  SUBGOAL_THEN
   `(th:(num->(num->num)->L)->Y)
      (group_div (FST(free_module (B:((num->num)->L) ring) {i:num | i < d}))
         (crd (z:Y)) (crd (z':Y))) =
    group_div (FST(N:Y group#(((num->num)->L)->Y->Y))) z z'`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `free_module (B:((num->num)->L) ring) {i:num | i < d}`;
                   `(FST(N:Y group#(((num->num)->L)->Y->Y)),
                     \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
                   `th:(num->(num->num)->L)->Y`]
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN(fun t -> ASM_SIMP_TAC[t]);
    ALL_TAC] THEN
  UNDISCH_TAC `group_div (FST(N:Y group#(((num->num)->L)->Y->Y))) z
               z' IN s` THEN
  EXPAND_TAC "s" THEN REWRITE_TAC[module_ideal_pow; FST] THEN
  DISCH_THEN(fun t -> REWRITE_TAC[t]) THEN
  REWRITE_TAC[FREE_MODULE_INV_DIV; RESTRICTION; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Patching data from level data (with B/J' in place of the group algebras   *)
(* O[Delta_n]): a level at J is the quotient M_n / J M_n, where ph lifts io  *)
(* along gam; the levels at the ideals J_n make a datum. With a relation     *)
(* ideal between J'_n and J this gives levels with finite targets and the    *)
(* levels of a datum at finite levels.                                       *)
(* ------------------------------------------------------------------------- *)

let PATCHING_LEVEL_OF_LEVEL_DATA_GEN = prove
 (`!(l:L ring) m p r (R:R ring) hR (M:X group#(R->X->X)) (k:num->num)
    (S:S ring) (hn:L->S) (gam:((num->num)->L)->S) (io:((num->num)->L)->S)
    (eps:S->R) (Mn:Y group#(S->Y->Y)) d (b:num->Y) (lam:Y->X) Ir J.
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        prime p /\ ring_of_num l p IN m /\ module R M /\
        ring_homomorphism(l,R) hR /\
        local_ring S /\ ring_homomorphism(l,S) hn /\
        ring_epimorphism(powser_ring l {i:num | i < r},S) gam /\
        (!c. c IN ring_carrier l ==> gam(poly_const l c) = hn c) /\
        ring_homomorphism(powser_ring l {i:num | i < r},S) io /\
        (!c. c IN ring_carrier l ==> io(poly_const l c) = hn c) /\
        (!i. i < r
             ==> io(ring_sub (powser_ring l {i:num | i < r})
                      (ring_pow (powser_ring l {i:num | i < r})
                         (ring_add (powser_ring l {i:num | i < r})
                            (ring_1 (powser_ring l {i:num | i < r}))
                            (poly_var l i))
                         (p EXP k i))
                      (ring_1 (powser_ring l {i:num | i < r}))) = ring_0 S) /\
        ring_epimorphism(S,R) eps /\
        (!c. c IN ring_carrier l ==> eps(hn c) = hR c) /\
        (!i. i < r ==> eps(io(poly_var l i)) = ring_0 R) /\
        module S Mn /\ (!i. i < d ==> b i IN group_carrier(FST Mn)) /\
        (!x. x IN group_carrier(FST Mn)
             ==> ?c. (!i. i < d
                          ==> c i IN ring_carrier(powser_ring l
                                                  {i:num | i < r})) /\
                     x = group_sum (FST Mn) {i:num | i < d}
                           (\i. SND Mn (io(c i)) (b i))) /\
        (!c. (!i. i < d
                  ==> c i IN ring_carrier(powser_ring l {i:num | i < r}))
             ==> (group_sum (FST Mn) {i:num | i < d}
                    (\i. SND Mn (io(c i)) (b i)) = group_id(FST Mn) <=>
                  !i. i < d
                      ==> c i IN Ir)) /\
        group_epimorphism(FST Mn,FST M) lam /\
        (!x y. x IN ring_carrier S /\ y IN group_carrier(FST Mn)
               ==> lam(SND Mn x y) = SND M (eps x) (lam y)) /\
        (!y. y IN group_carrier(FST Mn)
             ==> (lam y = group_id(FST M) <=>
                  y IN module_ideal_product S Mn
                         (ideal_generated S {io(poly_var l i) | i < r})
                         (group_carrier(FST Mn)))) /\
        ring_ideal (powser_ring l {i:num | i < r}) Ir /\
        ring_ideal (powser_ring l {i:num | i < r}) J /\
        ideal_generated (powser_ring l {i:num | i < r})
          {ring_sub (powser_ring l {i:num | i < r})
             (ring_pow (powser_ring l {i:num | i < r})
                (ring_add (powser_ring l {i:num | i < r})
                   (ring_1 (powser_ring l {i:num | i < r})) (poly_var l j))
                (p EXP k j))
             (ring_1 (powser_ring l {i:num | i < r})) | j | j < r} SUBSET Ir /\
        Ir SUBSET J /\
        (!a x. a IN J /\ x IN group_carrier(FST M)
               ==> SND M (eps(io a)) x = group_id(FST M))
        ==> ?(N:(Y->bool) group#(((num->num)->L)->(Y->bool)->(Y->bool)))
              ph ps pr (b':num->(Y->bool)).
              patching_level l r (R,hR) M J (N,ph,ps,pr,d,b')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?mS. maximal_ideal (S:S ring) mS`
    (X_CHOOSE_TAC `mS:S->bool`) THENL
   [ASM_SMT_TAC[local_ring; EXISTS_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (S:S ring) mS /\ ring_ideal l (m:L->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `{i:num | i < r}`]
    POWSER_RING_COMPLETE_LOCAL_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN ring_carrier(powser_ring l {i:num | i < r}) /\
         (gam:((num->num)->L)->S) x IN mS} =
    {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
         q monomial_1 IN (m:L->bool)}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `S:S ring`;
                   `gam:((num->num)->L)->S`; `mS:S->bool`]
      MAXIMAL_IDEAL_EPIMORPHIC_PREIMAGE) THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `{x | x IN ring_carrier(powser_ring l {i:num | i < r}) /\
                         (gam:((num->num)->L)->S) x IN mS}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `{q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                         q monomial_1 IN (m:L->bool)}`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(powser_ring l {i:num | i < r})
        ==> ((gam:((num->num)->L)->S) x IN mS <=> x monomial_1 IN (m:L->bool))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try is_eq(concl th) &&
          can (find_term ((=) `gam:((num->num)->L)->S`)) (lhs(concl th))
      with Failure _ -> false)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (S:S ring) p IN mS` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_of_num (S:S ring) p =
      (gam:((num->num)->L)->S) (poly_const l (ring_of_num (l:L ring) p))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM] THEN
      FIRST_ASSUM((fun th ->
                   REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) o
        check (fun t -> try rand(concl t) = `hn:L->S` with Failure _ -> false));
      ALL_TAC] THEN
    ASM_SIMP_TAC[POWSER_CONST; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[poly_const];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < r ==> (io:((num->num)->L)->S) (poly_var (l:L ring) i) IN mS`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC MAXIMAL_IDEAL_ADD_1_POW_PRIME_POWER THEN
    MAP_EVERY EXISTS_TAC [`S:S ring`; `p:num`; `(k:num->num) i`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `poly_var (l:L ring) i IN
                  ring_carrier(powser_ring l {i:num | i < r})`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      try is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "EXP"
                                   with Failure _ -> false)) (concl th) &&
          can (find_term ((=) `io:((num->num)->L)->S`)) (concl th)
      with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_1 th;
                   RING_POW; RING_ADD; RING_1]) o
      check (fun t -> try rand(concl t) = `io:((num->num)->L)->S` with Failure
             _ -> false)) THEN
    SUBGOAL_THEN `(io:((num->num)->L)->S) (poly_var (l:L ring) i) IN
                  ring_carrier S`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_POW; RING_ADD; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `r:num`; `S:S ring`; `mS:S->bool`;
                 `hn:L->S`; `gam:((num->num)->L)->S`; `io:((num->num)->L)->S`]
    POWSER_RING_LIFT_ALONG_EPIMORPHISM) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph:((num->num)->L)->(num->num)->L`
             STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier (B:((num->num)->L) ring) /\
              q monomial_1 IN (m:L->bool)}` THEN
  SUBGOAL_THEN
   `module (B:((num->num)->L) ring)
      (FST(Mn:Y group#(S->Y->Y)),\f. SND Mn ((gam:((num->num)->L)->S) f)) /\
    module B (FST Mn,\f. SND Mn ((io:((num->num)->L)->S) f)) /\
    module (B:((num->num)->L) ring)
      (FST(M:X group#(R->X->X)),\f. SND M ((eps:S->R) (gam f)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MODULE_RESTRICT_SCALARS THENL
     [EXISTS_TAC `S:S ring` THEN
      ASM_SIMP_TAC[PAIR; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
      EXISTS_TAC `S:S ring` THEN ASM_SIMP_TAC[PAIR];
      EXISTS_TAC `R:R ring` THEN ASM_REWRITE_TAC[PAIR] THEN
      SUBGOAL_THEN `(\f. (eps:S->R) ((gam:((num->num)->L)->S) f)) = eps o gam`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `S:S ring` THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `P = module_ideal_product (B:((num->num)->L) ring)
          (FST(Mn:Y group#(S->Y->Y)),\f. SND Mn ((io:((num->num)->L)->S) f))
          (J:((num->num)->L)->bool) (group_carrier(FST Mn))` THEN
  SUBGOAL_THEN
   `submodule (B:((num->num)->L) ring)
      (FST(Mn:Y group#(S->Y->Y)),\f. SND Mn ((gam:((num->num)->L)->S) f)) P`
        ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `(FST(Mn:Y group#(S->Y->Y)),\f. SND Mn
                     ((io:((num->num)->L)->S) f))`;
                   `J:((num->num)->L)->bool`;
                   `group_carrier(FST(Mn:Y group#(S->Y->Y)))`]
      SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`f:(num->num)->L`; `x:Y`] THEN STRIP_TAC THEN
    EXPAND_TAC "P" THEN
    MP_TAC(ISPECL [`S:S ring`; `FST(Mn:Y group#(S->Y->Y))`;
                   `SND(Mn:Y group#(S->Y->Y))`;
                   `B:((num->num)->L) ring`; `io:((num->num)->L)->S`;
                   `J:((num->num)->L)->bool`;
                   `(gam:((num->num)->L)->S) f`; `x:Y`]
      MODULE_IDEAL_PRODUCT_RESTRICT_SCALARS_SMUL) THEN
    ASM_SIMP_TAC[PAIR; RING_IDEAL_IMP_SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
  EXISTS_TAC `B:((num->num)->L) ring` THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(FST(Mn:Y group#(S->Y->Y)),FST(M:X group#(R->X->X)))
      (lam:Y->X)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier (S:S ring) ==> (eps:S->R) x IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `S:S ring` THEN ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier (B:((num->num)->L) ring)
        ==> (gam:((num->num)->L)->S) f IN ring_carrier S /\
            (io:((num->num)->L)->S) f IN ring_carrier S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `B:((num->num)->L) ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(FST(Mn:Y group#(S->Y->Y)))
        ==> (lam:Y->X) y IN group_carrier(FST(M:X group#(R->X->X)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(FST(Mn:Y group#(S->Y->Y)),FST(M:X group#(R->X->X)))
        (lam:Y->X)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`B:((num->num)->L) ring`; `FST(Mn:Y group#(S->Y->Y))`;
    `\f. SND (Mn:Y group#(S->Y->Y)) ((gam:((num->num)->L)->S) f)`;
    `P:Y->bool`; `FST(M:X group#(R->X->X))`;
    `\f. SND (M:X group#(R->X->X)) ((eps:S->R) ((gam:((num->num)->L)->S) f))`;
    `lam:Y->X`] QUOTIENT_MODULE_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[module_homomorphism] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[module_ideal_product] THEN
    MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUBGROUP_GROUP_KERNEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`S:S ring`; `FST(Mn:Y group#(S->Y->Y))`;
                       `SND(Mn:Y group#(S->Y->Y))`] MODULE_SMUL) THEN
        ASM_SIMP_TAC[PAIR];
        ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                       `SND(M:X group#(R->X->X))`] MODULE_SMUL_ID) THEN
        ASM_SIMP_TAC[PAIR]];
      REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; group_kernel] THEN
      X_GEN_TAC `z:Y` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:(num->num)->L`
        (X_CHOOSE_THEN `y:Y` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(a:(num->num)->L) IN ring_carrier B` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                     `SND(M:X group#(R->X->X))`] MODULE_0_SMUL) THEN
      ASM_SIMP_TAC[PAIR]];
    DISCH_THEN(X_CHOOSE_THEN `pr:(Y->bool)->X` STRIP_ASSUME_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`quotient_module (FST(Mn:Y group#(S->Y->Y)),
                      \f. SND Mn ((gam:((num->num)->L)->S) f)) P`;
    `ph:((num->num)->L)->(num->num)->L`;
    `\f. (eps:S->R) ((gam:((num->num)->L)->S) f)`;
    `pr:(Y->bool)->X`;
    `\i. right_coset (FST(Mn:Y group#(S->Y->Y))) P ((b:num->Y) i)`] THEN
  REWRITE_TAC[patching_level] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_EPIMORPHISM_RIGHT_COSET o
    CONJ (ASSUME `module (B:((num->num)->L) ring)
      (FST(Mn:Y group#(S->Y->Y)),\f. SND Mn ((gam:((num->num)->L)->S) f))`) o
    check (fun th -> try
           fst(dest_const(fst(strip_comb(concl th)))) = "submodule"
                     with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `!c. (!i:num. i < d ==> c i IN ring_carrier (B:((num->num)->L) ring))
        ==> group_sum (FST(quotient_module (FST(Mn:Y group#(S->Y->Y)),
                            \f. SND Mn ((gam:((num->num)->L)->S) f)) P))
              {i:num | i < d}
              (\i. SND (quotient_module (FST Mn,\f. SND Mn (gam f)) P)
                     ((ph:((num->num)->L)->(num->num)->L) (c i))
                     (right_coset (FST Mn) P ((b:num->Y) i))) =
            right_coset (FST Mn) P
              (group_sum (FST Mn) {i:num | i < d}
                 (\i. SND Mn ((io:((num->num)->L)->S) (c i)) (b i)))`
  (LABEL_TAC "sum") THENL
   [X_GEN_TAC `c:num->(num->num)->L` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [MODULE_EPIMORPHISM_GEN] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_epimorphism" with Failure _ -> false)) THEN
    FIRST_ASSUM(MP_TAC o
                MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_homomorphism" &&
                           can (find_term (fun t -> try fst(dest_const t) =
                                  "right_coset" with Failure _ -> false))
                               (concl th)
                       with Failure _ -> false)) THEN
    REWRITE_TAC[FST] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`FST(Mn:Y group#(S->Y->Y))`;
      `FST(quotient_module (FST(Mn:Y group#(S->Y->Y)),
                            \f. SND Mn ((gam:((num->num)->L)->S) f)) P)`;
      `right_coset (FST(Mn:Y group#(S->Y->Y))) P`; `{i:num | i < d}`;
      `\i. SND (Mn:Y group#(S->Y->Y))
             ((io:((num->num)->L)->S) ((c:num->(num->num)->L) i))
             ((b:num->Y) i)`]
     GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`S:S ring`; `FST(Mn:Y group#(S->Y->Y))`;
                       `SND(Mn:Y group#(S->Y->Y))`]
                         MODULE_IMP_ABELIAN_GROUP) THEN
        ASM_REWRITE_TAC[PAIR];
        MP_TAC(ISPECL
         [`B:((num->num)->L) ring`;
          `FST(quotient_module (FST(Mn:Y group#(S->Y->Y)),
                                \f. SND Mn ((gam:((num->num)->L)->S) f)) P)`;
          `SND(quotient_module (FST(Mn:Y group#(S->Y->Y)),
                                \f. SND Mn ((gam:((num->num)->L)->S) f)) P)`]
          MODULE_IMP_ABELIAN_GROUP) THEN
        REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i:num | i < d}` THEN
        REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`S:S ring`; `FST(Mn:Y group#(S->Y->Y))`;
                       `SND(Mn:Y group#(S->Y->Y))`] MODULE_SMUL) THEN
        ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ph:((num->num)->L)->(num->num)->L) ((c:num->(num->num)->L) i) IN
      ring_carrier (B:((num->num)->L) ring) /\
      (gam:((num->num)->L)->S) (ph (c i)) = (io:((num->num)->L)->S) (c i)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `B:((num->num)->L) ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`(ph:((num->num)->L)->(num->num)->L)
                                   ((c:num->(num->num)->L) i)`;
                                `(b:num->Y) i`] o
      CONJUNCT2 o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_homomorphism" &&
                           can (find_term (fun t -> try fst(dest_const t) =
                                  "right_coset" with Failure _ -> false))
                               (concl th)
                       with Failure _ -> false)) THEN
    REWRITE_TAC[FST; SND] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_QUOTIENT_MODULE THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\f. (eps:S->R) ((gam:((num->num)->L)->S) f)) = eps o gam`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_EPIMORPHISM_COMPOSE THEN EXISTS_TAC `S:S ring` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_var (l:L ring) (i:num) IN ring_carrier
                  (B:((num->num)->L) ring)`
    ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `!x. x IN group_carrier(FST(Mn:Y group#(S->Y->Y)))
          ==> right_coset (FST Mn) P x IN
              group_carrier(FST(quotient_module (FST Mn,
                 \f. SND Mn ((gam:((num->num)->L)->S) f)) P))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "module_epimorphism"
        with Failure _ -> false)) THEN
      REWRITE_TAC[MODULE_EPIMORPHISM_GEN; FST] THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[group_epimorphism] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module_homomorphism" &&
                             can (find_term ((=) `pr:(Y->bool)->X`)) (concl th)
                         with Failure _ -> false)) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
                  MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module_homomorphism" &&
                             can (find_term ((=) `pr:(Y->bool)->X`)) (concl th)
                         with Failure _ -> false)) THEN
      SIMP_TAC[group_homomorphism; FST];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism" &&
            can (find_term ((=) `lam:Y->X`)) (concl th)
        with Failure _ -> false)) THEN
    REWRITE_TAC[group_epimorphism; EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:X` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:Y` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `right_coset (FST(Mn:Y group#(S->Y->Y))) P z` THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [MODULE_HOMOMORPHISM_GEN] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_homomorphism" &&
                           can (find_term ((=) `pr:(Y->bool)->X`)) (concl th)
                       with Failure _ -> false)) THEN
    REWRITE_TAC[FST; SND] THEN MESON_TAC[];
    SUBGOAL_THEN
     `!i:num. i < r
              ==> (ph:((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) IN
                  ring_carrier (B:((num->num)->L) ring) /\
                  (gam:((num->num)->L)->S) (ph (poly_var l i)) =
                  (io:((num->num)->L)->S) (poly_var l i)`
    (LABEL_TAC "gen") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `poly_var (l:L ring) (i:num) IN ring_carrier (B:((num->num)->L) ring)`
      ASSUME_TAC THENL
       [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `B:((num->num)->L) ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (B:((num->num)->L) ring)
        (FST(Mn:Y group#(S->Y->Y)),\f. SND Mn ((gam:((num->num)->L)->S) f))
        (ideal_generated B
           {(ph:((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) |
            (i:num) < r})
        (group_carrier(FST Mn)) =
      module_ideal_product (S:S ring) Mn
        (ideal_generated S
           {(io:((num->num)->L)->S) (poly_var l i) | (i:num) < r})
        (group_carrier(FST Mn))`
    (LABEL_TAC "qeq") THENL
     [SUBGOAL_THEN
       `ideal_generated (S:S ring)
          {(io:((num->num)->L)->S) (poly_var (l:L ring) i) | (i:num) < r} =
        IMAGE (gam:((num->num)->L)->S)
          (ideal_generated (B:((num->num)->L) ring)
             {(ph:((num->num)->L)->(num->num)->L) (poly_var l i) |
              (i:num) < r})`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL
         [`B:((num->num)->L) ring`; `S:S ring`; `gam:((num->num)->L)->S`;
          `{(ph:((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) |
            (i:num) < r}`]
          IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
          USE_THEN "gen" MP_TAC THEN MESON_TAC[];
          DISCH_THEN(SUBST1_TAC o SYM)] THEN
        AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
        USE_THEN "gen" MP_TAC THEN MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[MODULE_IDEAL_PRODUCT_GEN; FST; SND] THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`; `S:S ring`;
                     `gam:((num->num)->L)->S`; `Mn:Y group#(S->Y->Y)`]
        MODULE_SPAN_RING_EPIMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `module_ideal_product (B:((num->num)->L) ring)
        (quotient_module (FST(Mn:Y group#(S->Y->Y)),
                          \f. SND Mn ((gam:((num->num)->L)->S) f)) P)
        (ideal_generated B
           {(ph:((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) |
            (i:num) < r})
        (group_carrier(FST(quotient_module (FST Mn,\f. SND Mn (gam f)) P))) =
      IMAGE (right_coset (FST Mn) P)
        (module_ideal_product (S:S ring) Mn
           (ideal_generated S
              {(io:((num->num)->L)->S) (poly_var l i) | (i:num) < r})
           (group_carrier(FST Mn)))`
    (LABEL_TAC "imgeq") THENL
     [USE_THEN "qeq" (SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`B:((num->num)->L) ring`;
        `(FST(Mn:Y group#(S->Y->Y)),\f. SND Mn ((gam:((num->num)->L)->S) f))`;
        `quotient_module (FST(Mn:Y group#(S->Y->Y)),
                          \f. SND Mn ((gam:((num->num)->L)->S) f)) P`;
        `right_coset (FST(Mn:Y group#(S->Y->Y))) P`;
        `ideal_generated (B:((num->num)->L) ring)
           {(ph:((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) |
            (i:num) < r}`;
        `group_carrier(FST(Mn:Y group#(S->Y->Y)))`]
       MODULE_IDEAL_PRODUCT_HOMOMORPHIC_IMAGE) THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
                  [MODULE_EPIMORPHISM_GEN] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module_epimorphism" with Failure _ -> false)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
      ASM_REWRITE_TAC[FST; SUBSET_REFL] THEN
      ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; RING_IDEAL_IMP_SUBSET;
                   RING_IDEAL_IDEAL_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `x:Y->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?y. y IN group_carrier(FST(Mn:Y group#(S->Y->Y))) /\
          x = right_coset (FST Mn) P y`
    (X_CHOOSE_THEN `y:Y` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
                  [MODULE_EPIMORPHISM_GEN] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module_epimorphism" with Failure _ -> false)) THEN
      REWRITE_TAC[FST; EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:Y->bool`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "imgeq" SUBST1_TAC THEN
    SUBGOAL_THEN
     `module_ideal_product (S:S ring) Mn
        (ideal_generated S
           {(io:((num->num)->L)->S) (poly_var (l:L ring) i) | (i:num) < r})
        (group_carrier(FST Mn)) SUBSET group_carrier(FST(Mn:Y group#(S->Y->Y)))`
    MP_TAC THENL
     [MP_TAC(ISPECL [`S:S ring`; `FST(Mn:Y group#(S->Y->Y))`;
                     `SND(Mn:Y group#(S->Y->Y))`;
                     `module_ideal_product (S:S ring) (Mn:Y group#(S->Y->Y))
                        (ideal_generated S
                           {(io:((num->num)->L)->S) (poly_var (l:L ring) i) |
                            (i:num) < r})
                        (group_carrier(FST Mn))`] SUBMODULE_IMP_SUBSET) THEN
      REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_PRODUCT];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `pr:(Y->bool)->X`)) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `lam:Y->X`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "module_ideal_product"
                               with Failure _ -> false)) (concl th))) THEN
    UNDISCH_TAC `(y:Y) IN group_carrier(FST(Mn:Y group#(S->Y->Y)))` THEN
    REWRITE_TAC[IN_IMAGE; SUBSET] THEN SMT_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
                [MODULE_EPIMORPHISM_GEN] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "module_epimorphism" with Failure _ -> false)) THEN
    REWRITE_TAC[FST] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_SIMP_TAC[];
    X_GEN_TAC `x:Y->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?y. y IN group_carrier(FST(Mn:Y group#(S->Y->Y))) /\
          x = right_coset (FST Mn) P y`
    (X_CHOOSE_THEN `y:Y` (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
                  [MODULE_EPIMORPHISM_GEN] o
        check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                             "module_epimorphism" with Failure _ -> false)) THEN
      REWRITE_TAC[FST; EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:Y->bool`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:Y` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(snd(dest_imp(snd(dest_forall(concl th))))) &&
      can (find_term ((=) `b:num->Y`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(num->num)->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:num->(num->num)->L` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sum" (fun th -> ASM_SIMP_TAC[th]);
    X_GEN_TAC `c:num->(num->num)->L` THEN DISCH_TAC THEN
    USE_THEN "sum" (fun th -> ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN `(P:Y->bool) subgroup_of FST(Mn:Y group#(S->Y->Y))`
    ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP); ALL_TAC] THEN
    SUBGOAL_THEN
     `group_id(FST(quotient_module (FST(Mn:Y group#(S->Y->Y)),
                                    \f. SND Mn ((gam:((num->num)->L)->S)
                                                f)) P)) = P`
    SUBST1_TAC THENL
     [REWRITE_TAC[quotient_module; FST] THEN MATCH_MP_TAC QUOTIENT_GROUP_ID THEN
      MP_TAC(ISPECL [`S:S ring`; `FST(Mn:Y group#(S->Y->Y))`;
                     `SND(Mn:Y group#(S->Y->Y))`] MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[PAIR; ABELIAN_GROUP_NORMAL_SUBGROUP];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RIGHT_COSET_EQ_SUBGROUP o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[GROUP_SUM]; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "P" THEN
    MP_TAC(ISPECL
     [`B:((num->num)->L) ring`; `{i:num | i < d}`;
      `(FST(Mn:Y group#(S->Y->Y)),\f. SND Mn ((io:((num->num)->L)->S) f))`;
      `\c. group_sum (FST(Mn:Y group#(S->Y->Y))) {i:num | i < d}
             (\i. SND Mn ((io:((num->num)->L)->S) (c i)) ((b:num->Y) i))`;
      `Ir:((num->num)->L)->bool`;
      `J:((num->num)->L)->bool`;
      `RESTRICTION {i:num | i < d} (c:num->(num->num)->L)`]
     MODULE_HOMOMORPHISM_FREE_MODULE_IDEAL_PRODUCT) THEN
    REWRITE_TAC[FST] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`B:((num->num)->L) ring`; `{i:num | i < d}`;
                       `FST(Mn:Y group#(S->Y->Y))`;
                       `\f. SND (Mn:Y group#(S->Y->Y))
                        ((io:((num->num)->L)->S) f)`;
                       `b:num->Y`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM]; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `z:Y` THEN DISCH_TAC THEN
        FIRST_ASSUM(MP_TAC o SPEC `z:Y` o check (fun th ->
          is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
          is_exists(snd(dest_imp(snd(dest_forall(concl th))))) &&
          can (find_term ((=) `b:num->Y`)) (concl th))) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `e:num->(num->num)->L` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `RESTRICTION {i:num | i < d} (e:num->(num->num)->L)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
          SIMP_TAC[RESTRICTION; IN_ELIM_THM];
          MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
          ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        X_GEN_TAC `e:num->(num->num)->L` THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `!i:num. i < d
                  ==> (e:num->(num->num)->L) i IN ring_carrier
                    (B:((num->num)->L) ring)`
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
          EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `e:num->(num->num)->L` o check (fun th ->
          is_forall(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "group_id"
                                   with Failure _ -> false)) (concl th) &&
          can (find_term ((=) `io:((num->num)->L)->S`)) (concl th) &&
          can (find_term ((=) `Ir:((num->num)->L)->bool`)) (concl th))) THEN
        ASM_SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_sum (FST(Mn:Y group#(S->Y->Y))) {i:num | i < d}
        (\i. SND Mn ((io:((num->num)->L)->S)
                       (RESTRICTION {i:num | i < d} (c:num->(num->num)->L) i))
                    ((b:num->Y) i)) =
      group_sum (FST Mn) {i:num | i < d} (\i. SND Mn (io (c i)) (b i))`
    (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      ALL_TAC] THEN
    SIMP_TAC[RESTRICTION; IN_ELIM_THM]]);;

let PATCHING_DATUM_OF_LEVEL_DATA_FIN = prove
 (`!(l:L ring) m p r (R:R ring) hR (M:X group#(R->X->X)) (k:num->num->num)
    (Rn:num->S ring) (hn:num->L->S) (gam:num->((num->num)->L)->S)
    (io:num->((num->num)->L)->S) (eps:num->S->R) (Mn:num->Y group#(S->Y->Y))
    (d:num->num) (b:num->num->Y) (lam:num->Y->X->bool).
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        prime p /\ ring_of_num l p IN m /\
        module R M /\ ring_homomorphism(l,R) hR /\
        (!n i. i < r ==> n <= k n i) /\
        (!n. local_ring (Rn n) /\ ring_homomorphism(l,Rn n) (hn n)) /\
        (!n. ring_epimorphism(powser_ring l {i:num | i < r},Rn n) (gam n) /\
             !c. c IN ring_carrier l ==> gam n (poly_const l c) = hn n c) /\
        (!n. ring_homomorphism(powser_ring l {i:num | i < r},Rn n) (io n) /\
             (!c. c IN ring_carrier l ==> io n (poly_const l c) = hn n c) /\
             (!i. i < r
                  ==> io n (ring_sub (powser_ring l {i:num | i < r})
                             (ring_pow (powser_ring l {i:num | i < r})
                                (ring_add (powser_ring l {i:num | i < r})
                                   (ring_1 (powser_ring l {i:num | i < r}))
                                   (poly_var l i))
                                (p EXP k n i))
                             (ring_1 (powser_ring l {i:num | i < r}))) =
                      ring_0 (Rn n))) /\
        (!n. ring_epimorphism(Rn n,R) (eps n) /\
             (!c. c IN ring_carrier l ==> eps n (hn n c) = hR c) /\
             (!i. i < r ==> eps n (io n (poly_var l i)) = ring_0 R)) /\
        (!n. module (Rn n) (Mn n) /\
             (!i. i < d n ==> b n i IN group_carrier(FST(Mn n))) /\
             (!x. x IN group_carrier(FST(Mn n))
                  ==> ?c. (!i. i < d n
                               ==> c i IN ring_carrier
                                            (powser_ring l {i:num | i < r})) /\
                          x = group_sum (FST(Mn n)) {i:num | i < d n}
                                (\i. SND (Mn n) (io n (c i)) (b n i))) /\
             (!c. (!i. i < d n
                       ==> c i IN ring_carrier(powser_ring l {i:num | i < r}))
                  ==> (group_sum (FST(Mn n)) {i:num | i < d n}
                         (\i. SND (Mn n) (io n (c i)) (b n i)) =
                       group_id(FST(Mn n)) <=>
                       !i. i < d n
                           ==> c i IN
                               ideal_generated (powser_ring l {i:num | i < r})
                                ({ring_sub (powser_ring l {i:num | i < r})
                                   (ring_pow (powser_ring l {i:num | i < r})
                                      (ring_add (powser_ring l {i:num | i < r})
                                         (ring_1 (powser_ring l
                                                  {i:num | i < r}))
                                         (poly_var l j))
                                      (p EXP k n j))
                                   (ring_1 (powser_ring l {i:num | i < r})) |
                                  j | j < r} UNION
                                 {poly_const l c | c |
                                  c IN ideal_pow l m (SUC n)})))) /\
        (!n. group_epimorphism
               (FST(Mn n),
                FST(quotient_module M
                      (module_ideal_pow l (FST M,\a. SND M (hR a)) m (SUC n))))
               (lam n) /\
             (!x y. x IN ring_carrier(Rn n) /\ y IN group_carrier(FST(Mn n))
                    ==> lam n (SND (Mn n) x y) =
                        SND (quotient_module M
                               (module_ideal_pow l (FST M,\a. SND M (hR a)) m
                                  (SUC n)))
                            (eps n x) (lam n y)) /\
             (!y. y IN group_carrier(FST(Mn n))
                  ==> (lam n y =
                       group_id(FST(quotient_module M
                         (module_ideal_pow l (FST M,\a. SND M (hR a)) m
                            (SUC n)))) <=>
                       y IN module_ideal_product (Rn n) (Mn n)
                              (ideal_generated (Rn n)
                                 {io n (poly_var l i) | i < r})
                              (group_carrier(FST(Mn n))))))
        ==> ?(N:num->(Y->bool) group#(((num->num)->L)->(Y->bool)->(Y->bool)))
              ph ps pr (b':num->num->(Y->bool)).
              !n. patching_level l r (R,hR)
                    (quotient_module M
                       (module_ideal_pow l (FST M,\a. SND M (hR a)) m (SUC n)))
                    (ideal_generated (powser_ring l {i:num | i < r})
                       (patching_ideal l r p n UNION
                        {poly_const l c | c | c IN ideal_pow l m (SUC n)}))
                    (N n,ph n,ps n,pr n,d n,b' n)`,
  let POWSUB = prove
   (`!(r:A ring) a e.
        a IN ring_carrier r /\ ~(e = 0)
        ==> ring_sub r (ring_pow r a e) (ring_1 r) IN
            ideal_generated r {ring_sub r a (ring_1 r)}`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_IDEAL_GENERATED_SING THEN
    MP_TAC(ISPECL [`r:A ring`; `a:A`; `ring_1(r:A ring)`; `e:num`]
      RING_DIVIDES_SUB_POW) THEN
    ASM_REWRITE_TAC[RING_1; RING_POW_ONE]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num` o check (fun th ->
    can (find_term ((=) `lam:num->Y->X->bool`)) (concl th))) THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `K = module_ideal_pow l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))
          (m:L->bool) (SUC n)` THEN
  SUBGOAL_THEN
   `module l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a)) /\
    submodule (R:R ring) (M:X group#(R->X->X)) K /\
    (K:X->bool) normal_subgroup_of FST M /\ K subgroup_of FST M`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `module l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    SUBGOAL_THEN `(K:X->bool) subgroup_of FST(M:X group#(R->X->X))`
    ASSUME_TAC THENL
     [EXPAND_TAC "K" THEN
      MP_TAC(ISPECL [`l:L ring`;
                     `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                     `m:L->bool`; `SUC n`] SUBMODULE_MODULE_IDEAL_POW) THEN
      ASM_SIMP_TAC[submodule];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `M:X group#(R->X->X)` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `G:X group`
        (X_CHOOSE_THEN `e:R->X->X` SUBST_ALL_TAC)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN REWRITE_TAC[submodule] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "K" THEN
      MATCH_MP_TAC MODULE_IDEAL_POW_RESTRICT_SCALARS_SMUL THEN
      EXISTS_TAC `R:R ring` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                     `SND(M:X group#(R->X->X))`] MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[PAIR; ABELIAN_GROUP_NORMAL_SUBGROUP]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(B,R)
      ((eps:num->S->R) n o (io:num->((num->num)->L)->S) n)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(Rn:num->S ring) n` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < r
        ==> ring_add B (ring_1 B) (poly_var (l:L ring) j) IN
            ring_carrier (B:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN
    ASM_SIMP_TAC[RING_ADD; RING_1; POWSER_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < r ==> poly_var (l:L ring) j IN
    ring_carrier (B:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN
    ASM_SIMP_TAC[POWSER_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ideal_pow l (m:L->bool) (SUC n)
        ==> c IN ring_carrier l /\
            poly_const l c IN ring_carrier (B:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:L) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_CONST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `m:L->bool`; `p:num`; `r:num`; `R:R ring`; `hR:L->R`;
    `quotient_module (M:X group#(R->X->X)) K`; `(k:num->num->num) n`;
    `(Rn:num->S ring) n`; `(hn:num->L->S) n`;
    `(gam:num->((num->num)->L)->S) n`; `(io:num->((num->num)->L)->S) n`;
    `(eps:num->S->R) n`; `(Mn:num->Y group#(S->Y->Y)) n`; `(d:num->num) n`;
    `(b:num->num->Y) n`; `(lam:num->Y->X->bool) n`;
    `ideal_generated B
      ({ring_sub B (ring_pow B (ring_add B (ring_1 B) (poly_var (l:L ring) j))
                     (p EXP (k:num->num->num) n j)) (ring_1 B) | j | j < r}
       UNION {poly_const l c | c | c IN ideal_pow l (m:L->bool) (SUC n)})`;
    `ideal_generated (B:((num->num)->L) ring)
      (patching_ideal (l:L ring) r p n UNION
       {poly_const l c | c | c IN ideal_pow l (m:L->bool) (SUC n)})`]
   PATCHING_LEVEL_OF_LEVEL_DATA_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE; RING_IDEAL_IDEAL_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC[];
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; UNION_SUBSET] THEN CONJ_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNION] THEN DISJ1_TAC THEN
      REWRITE_TAC[patching_ideal] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `p EXP (k:num->num->num) n j = p EXP n * p EXP (k n j - n)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
        MATCH_MP_TAC(ARITH_RULE `(n:num) <= k ==> k = n + (k - n)`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_MUL] THEN
      MATCH_MP_TAC(SET_RULE
       `!(x:(num->num)->L) s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC
       `ideal_generated (B:((num->num)->L) ring)
          {ring_sub B (ring_pow B (ring_add B (ring_1 B)
                                     (poly_var (l:L ring) j))
                         (p EXP n)) (ring_1 B)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC POWSUB THEN
        ASM_SIMP_TAC[RING_POW; EXP_EQ_0; PRIME_IMP_NZ];
        MATCH_MP_TAC IDEAL_GENERATED_MONO THEN
        REWRITE_TAC[SING_SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[]];
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN
      MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[IN_UNION] THEN DISJ2_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `c:L` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal (B:((num->num)->L) ring)
      {a | a IN ring_carrier B /\
           ((eps:num->S->R) n o (io:num->((num->num)->L)->S) n) a IN
           module_annihilator (R:R ring)
             (quotient_module (M:X group#(R->X->X)) K)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `R:R ring` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC RING_IDEAL_MODULE_ANNIHILATOR THEN
    ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (B:((num->num)->L) ring)
      (patching_ideal (l:L ring) r p n UNION
       {poly_const l c | c | c IN ideal_pow l (m:L->bool) (SUC n)}) SUBSET
    {a | a IN ring_carrier B /\
         ((eps:num->S->R) n o (io:num->((num->num)->L)->S) n) a IN
         module_annihilator (R:R ring)
           (quotient_module (M:X group#(R->X->X)) K)}`
  MP_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[patching_ideal] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1]; ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_POW th;
                     MATCH_MP RING_HOMOMORPHISM_ADD th;
                     MATCH_MP RING_HOMOMORPHISM_1 th;
                     RING_POW; RING_ADD; RING_1]) o
        check (fun th -> try rand(concl th) =
                         `(eps:num->S->R) n o (io:num->((num->num)->L)->S) n`
                         with Failure _ -> false)) THEN
      ASM_SIMP_TAC[o_THM; RING_ADD_RZERO; RING_POW_ONE; RING_SUB_REFL;
                   RING_1] THEN
      MATCH_MP_TAC IN_RING_IDEAL_0 THEN
      MATCH_MP_TAC RING_IDEAL_MODULE_ANNIHILATOR THEN
      ASM_SIMP_TAC[MODULE_QUOTIENT_MODULE];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM] THEN
      SUBGOAL_THEN `(hR:L->R) c IN ring_carrier R` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      REWRITE_TAC[QUOTIENT_MODULE_ALT; module_annihilator; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `y:X` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                     `SND(M:X group#(R->X->X))`; `K:X->bool`]
        QUOTIENT_MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      MP_TAC(ISPECL [`FST(M:X group#(R->X->X))`; `K:X->bool`;
                     `SND (M:X group#(R->X->X)) ((hR:L->R) c) y`]
        RIGHT_COSET_EQ_SUBGROUP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                       `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
        ASM_SIMP_TAC[PAIR];
        DISCH_THEN SUBST1_TAC] THEN
      EXPAND_TAC "K" THEN
      MP_TAC(ISPECL [`l:L ring`;
                     `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                     `m:L->bool`; `SUC n`; `c:L`; `y:X`]
        MODULE_IDEAL_POW_INC) THEN
      ASM_REWRITE_TAC[FST; SND]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:(num->num)->L`; `x:X->bool`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:(num->num)->L`) THEN
    ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; module_annihilator;
                    IN_ELIM_THM; o_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(x:X->bool) IN
                 group_carrier(FST(quotient_module
                                     (M:X group#(R->X->X)) K))` THEN
    REWRITE_TAC[QUOTIENT_MODULE_ALT; FST]]);;

(* ------------------------------------------------------------------------- *)
(* The selection step of the limit: a subsequence of the levels of a datum   *)
(* that is compatible modulo the powers of the maximal ideals (also with a   *)
(* target M_n for each level).                                               *)
(* ------------------------------------------------------------------------- *)

let PATCHING_LEVELS_COMPATIBLE_SUBSEQUENCE_GEN = prove
 (`!(l:L ring) m r (R:R ring) hR (M:num->X group#(R->X->X))
    (J:num->((num->num)->L)->bool) (N:num->Y group#(((num->num)->L)->Y->Y))
    ph ps pr dk (b:num->num->Y) crd wc.
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        (!n. patching_level l r (R,hR) (M n) (J n)
               (N n,ph n,ps n,pr n,dk,b n)) /\
        (!n. J n SUBSET
             ideal_pow (powser_ring l {i:num | i < r})
               {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                    q monomial_1 IN m} n) /\
        (!n x. x IN group_carrier(FST(N n))
               ==> crd n x IN group_carrier(FST(free_module
                     (powser_ring l {i:num | i < r}) {i:num | i < dk})) /\
                   group_sum (FST(N n)) {i:num | i < dk}
                     (\i. SND (N n) (ph n (crd n x i)) (b n i)) = x) /\
        (!n i. i < dk
               ==> wc n i IN group_carrier(FST(free_module l {j:num | j < dk})))
        ==> ?u. (!k. k <= u k) /\
                !k k'.
                  k <= k'
                  ==> (!f. f IN ring_carrier(powser_ring l {i:num | i < r})
                           ==> ring_sub (powser_ring l {i:num | i < r})
                                 (ph (u k) f) (ph (u k') f) IN
                               ideal_pow (powser_ring l {i:num | i < r})
                                 {q | q IN ring_carrier
                                            (powser_ring l {i:num | i < r}) /\
                                      q monomial_1 IN m} k) /\
                      (!f. f IN ring_carrier(powser_ring l {i:num | i < r})
                           ==> ring_sub R (ps (u k) f) (ps (u k') f) IN
                               ideal_pow R
                                 (IMAGE (ps 0)
                                   {q | q IN ring_carrier
                                              (powser_ring l {i:num | i < r}) /\
                                        q monomial_1 IN m}) k) /\
                      (!f c. f IN ring_carrier(powser_ring l {i:num | i < r}) /\
                             c IN group_carrier(FST(free_module
                                    (powser_ring l {i:num | i < r})
                                    {i:num | i < dk}))
                             ==> !i. i < dk
                                     ==> ring_sub (powser_ring l
                                                   {i:num | i < r})
                                           (crd (u k) (SND (N(u k)) f
                                              (group_sum (FST(N(u k)))
                                                 {i:num | i < dk}
                                                 (\i. SND (N(u k))
                                                        (ph (u k) (c i))
                                                        (b (u k) i)))) i)
                                           (crd (u k') (SND (N(u k')) f
                                              (group_sum (FST(N(u k')))
                                                 {i:num | i < dk}
                                                 (\i. SND (N(u k'))
                                                        (ph (u k') (c i))
                                                        (b (u k') i)))) i)
                                         IN ideal_pow
                                              (powser_ring l {i:num | i < r})
                                              {q | q IN ring_carrier
                                                     (powser_ring l
                                                        {i:num | i < r}) /\
                                                   q monomial_1 IN m} k) /\
                      (!i j. i < dk /\ j < dk
                             ==> ring_sub l (wc (u k) i j) (wc (u k') i j) IN
                                 ideal_pow l m k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `{i:num | i < r}`]
    POWSER_RING_COMPLETE_LOCAL_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier (B:((num->num)->L) ring) /\
              q monomial_1 IN (m:L->bool)}` THEN
  SUBGOAL_THEN `ring_ideal (B:((num->num)->L) ring) mB /\ ring_ideal l
                (m:L->bool)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_homomorphism(B,B) ((ph:num->((num->num)->L)->(num->num)->L) n) /\
        ring_epimorphism(B,R:R ring) ((ps:num->((num->num)->L)->R) n) /\
        (!c. c IN ring_carrier l ==> ph n (poly_const l c) = poly_const l c)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "patching_level"
                               with Failure _ -> false)) (concl th))) THEN
    EXPAND_TAC "B" THEN SIMP_TAC[patching_level];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k. IMAGE ((ph:num->((num->num)->L)->(num->num)->L) n)
                (ideal_pow (B:((num->num)->L) ring) mB k) SUBSET
                  ideal_pow B mB k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "mB" THEN EXPAND_TAC "B" THEN
    MATCH_MP_TAC POWSER_RING_ALGEBRA_ENDOMORPHISM_LOCAL THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      can (find_term (fun t -> try fst(dest_var t) = "ph" with Failure _ ->
                      false)) (concl th) &&
      is_forall(concl th))) THEN
    EXPAND_TAC "B" THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                 `(ps:num->((num->num)->L)->R) 0`; `mB:((num->num)->L)->bool`]
    RING_EPIMORPHISM_ADIC_IMAGE) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n k. IMAGE ((ps:num->((num->num)->L)->R) n) (ideal_pow B mB k) SUBSET
          ideal_pow R (IMAGE (ps 0) (mB:((num->num)->L)->bool)) k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC(SET_RULE `s = t ==> s SUBSET (t:R->bool)`) THEN
    MATCH_MP_TAC RING_EPIMORPHISM_LOCAL_IMAGE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`B:((num->num)->L) ring`; `R:R ring`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. FINITE(ring_carrier(quotient_ring l
                                        (ideal_pow l (m:L->bool) k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n k. k <= n ==> (J:num->((num->num)->L)->bool) n SUBSET ideal_pow B mB k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC SUBSET_TRANS `ideal_pow (B:((num->num)->L) ring) mB n` THEN
    ASM_SIMP_TAC[IDEAL_POW_ANTIMONO; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. module (B:((num->num)->L) ring)
                      ((N:num->Y group#(((num->num)->L)->Y->Y)) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "patching_level"
                               with Failure _ -> false)) (concl th))) THEN
    EXPAND_TAC "B" THEN SIMP_TAC[patching_level];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!n f. f IN ring_carrier B
           ==> (ph:num->((num->num)->L)->(num->num)->L) n f IN
             ring_carrier B) /\
    (!n f. f IN ring_carrier (B:((num->num)->L) ring)
           ==> (ps:num->((num->num)->L)->R) n f IN ring_carrier R) /\
    (!n f c i. f IN ring_carrier B /\
               c IN group_carrier(FST(free_module B {i:num | i < dk})) /\ i < dk
               ==> (crd:num->Y->num->(num->num)->L) n
                     (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
                        (group_sum (FST(N n)) {i:num | i < dk}
                           (\i. SND (N n) (ph n (c i))
                            ((b:num->num->Y) n i)))) i
                   IN ring_carrier B) /\
    (!n i j. i < dk /\ j < dk
             ==> (wc:num->num->num->L) n i j IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_EPIMORPHISM_IMP_HOMOMORPHISM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
          (group_sum (FST(N n)) {i:num | i < dk}
             (\i. SND (N n) ((ph:num->((num->num)->L)->(num->num)->L) n (c i))
                        ((b:num->num->Y) n i))) IN group_carrier(FST(N n))`
      (fun th -> ASM_SIMP_TAC[th]) THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `FST((N:num->Y group#(((num->num)->L)->Y->Y)) n)`;
                     `SND((N:num->Y group#(((num->num)->L)->Y->Y)) n)`]
        MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_SUM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{j:num | j < dk}` THEN ASM_SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k. (!x. x IN ring_carrier B ==> ring_sub B x x IN ideal_pow B mB k) /\
         (!x y. x IN ring_carrier B /\ y IN ring_carrier B /\
                ring_sub B x y IN ideal_pow B mB k
                ==> ring_sub B y x IN ideal_pow B mB k) /\
         (!x y z. x IN ring_carrier B /\ y IN ring_carrier B /\
                  z IN ring_carrier B /\
                  ring_sub B x y IN ideal_pow B mB k /\
                  ring_sub B y z IN ideal_pow B mB k
                  ==> ring_sub B x z IN
                      ideal_pow (B:((num->num)->L) ring) mB k)) /\
    (!k. (!x. x IN ring_carrier R
              ==> ring_sub R x x IN ideal_pow R (IMAGE (ps 0) mB) k) /\
         (!x y. x IN ring_carrier R /\ y IN ring_carrier R /\
                ring_sub R x y IN ideal_pow R (IMAGE (ps 0) mB) k
                ==> ring_sub R y x IN ideal_pow R (IMAGE (ps 0) mB) k) /\
         (!x y z. x IN ring_carrier R /\ y IN ring_carrier R /\
                  z IN ring_carrier R /\
                  ring_sub R x y IN ideal_pow R (IMAGE (ps 0) mB) k /\
                  ring_sub R y z IN ideal_pow R (IMAGE (ps 0) mB) k
                  ==> ring_sub R x z IN
                      ideal_pow (R:R ring)
                        (IMAGE ((ps:num->((num->num)->L)->R) 0)
                               (mB:((num->num)->L)->bool)) k)) /\
    (!k. (!x. x IN ring_carrier l ==> ring_sub l x x IN ideal_pow l m k) /\
         (!x y. x IN ring_carrier l /\ y IN ring_carrier l /\
                ring_sub l x y IN ideal_pow l m k
                ==> ring_sub l y x IN ideal_pow l m k) /\
         (!x y z. x IN ring_carrier l /\ y IN ring_carrier l /\
                  z IN ring_carrier l /\
                  ring_sub l x y IN ideal_pow l m k /\
                  ring_sub l y z IN ideal_pow l m k
                  ==> ring_sub l x z IN ideal_pow (l:L ring) m k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC RING_SUB_IDEAL_EQUIV THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE
               [`:((((num->num)->L)->bool)->((num->num)->L)->bool)#
                  ((((num->num)->L)->bool)->R->bool)#
                  (((((num->num)->L)->bool)#(num->((num->num)->L)->bool))->
                   num->((num->num)->L)->bool)#
                  (num->num->L->bool)`,`:A`]
   (BETA_RULE(ISPEC
  `\k n n'.
  (!f. f IN ring_carrier (B:((num->num)->L) ring)
       ==> ring_sub B ((ph:num->((num->num)->L)->(num->num)->L) n f)
         (ph n' f) IN
           ideal_pow B (mB:((num->num)->L)->bool) k) /\
  (!f. f IN ring_carrier B
       ==> ring_sub (R:R ring) ((ps:num->((num->num)->L)->R) n f) (ps n' f) IN
           ideal_pow R (IMAGE (ps 0) mB) k) /\
  (!f c. f IN ring_carrier B /\
         c IN group_carrier(FST(free_module B {i:num | i < dk}))
         ==> !i. i < dk
                 ==> ring_sub B
                       ((crd:num->Y->num->(num->num)->L) n
                          (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
                             (group_sum (FST(N n)) {i:num | i < dk}
                                (\i. SND (N n) (ph n (c i))
                                 ((b:num->num->Y) n i)))) i)
                       (crd n' (SND (N n') f
                             (group_sum (FST(N n')) {i:num | i < dk}
                                (\i. SND (N n') (ph n' (c i)) (b n' i)))) i)
                     IN ideal_pow B mB k) /\
  (!i j. i < dk /\ j < dk
         ==> ring_sub (l:L ring) ((wc:num->num->num->L) n i j) (wc n' i j) IN
             ideal_pow l m k)`
   FINITE_INVARIANTS_COMPATIBLE_SEQUENCE))) THEN
  REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT
    STRIP_TAC THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT
      STRIP_TAC THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(MATCH_MP RING_SUB_IDEAL_EQUIV
       (ISPECL [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`;
                `k:num`] RING_IDEAL_IDEAL_POW)))) THEN
      EXISTS_TAC
       `(crd:num->Y->num->(num->num)->L) n'
          (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n') f
             (group_sum (FST(N n')) {i:num | i < dk}
                (\i. SND (N n') ((ph:num->((num->num)->L)->(num->num)->L) n'
                                   (c i)) ((b:num->num->Y) n' i)))) i` THEN
      ASM_SIMP_TAC[];
      ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN REPEAT
      STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT
      STRIP_TAC THEN
    MATCH_MP_TAC(MESON[IDEAL_POW_SUC_SUBSET; SUBSET]
     `!r j n (x:A). ring_ideal r j /\ x IN ideal_pow r j (SUC n)
                    ==> x IN ideal_pow r j n`) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `k:num` THEN
  MP_TAC(ISPECL [`B:((num->num)->L) ring`; `B:((num->num)->L) ring`;
                 `ideal_pow (B:((num->num)->L) ring) mB k`;
                 `ideal_pow (B:((num->num)->L) ring) mB k`;
                 `{n:num | k <= n}`;
                 `ph:num->((num->num)->L)->(num->num)->L`]
    FINITE_INVARIANT_RING_FAMILY) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `x:(num->num)->L`; `x':(num->num)->L`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `B:((num->num)->L) ring`;
                   `(ph:num->((num->num)->L)->(num->num)->L) n`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:(num->num)->L`; `x':(num->num)->L`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      SPECL [`n:num`; `k:num`] o check (fun th ->
        can (find_term (fun t -> try fst(dest_var t) = "ph" with Failure
                        _ -> false))
          (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "IMAGE" with Failure
                        _ -> false))
          (concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN
               `G1:num->(((num->num)->L)->bool)->(((num->num)->L)->bool)`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                 `ideal_pow (B:((num->num)->L) ring) mB k`;
                 `ideal_pow (R:R ring)
                  (IMAGE ((ps:num->((num->num)->L)->R) 0) mB) k`;
                 `{n:num | k <= n}`;
                 `ps:num->((num->num)->L)->R`]
    FINITE_INVARIANT_RING_FAMILY) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `x:(num->num)->L`; `x':(num->num)->L`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                   `(ps:num->((num->num)->L)->R) n`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:(num->num)->L`; `x':(num->num)->L`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      SPECL [`n:num`; `k:num`] o check (fun th ->
        can (find_term (fun t -> try fst(dest_var t) = "ps" with Failure
                        _ -> false))
          (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "IMAGE" with Failure
                        _ -> false))
          (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "SUBSET" with Failure
                        _ -> false))
          (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `G2:num->(((num->num)->L)->bool)->(R->bool)`
      STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                 `ideal_pow (B:((num->num)->L) ring) mB k`;
                 `ideal_pow (B:((num->num)->L) ring) mB
                    (CARD(ring_carrier(quotient_ring B
                                       (ideal_pow B mB k))) EXP dk)`;
                 `dk:num`; `{n:num | k <= n}`;
                 `\n f c. (crd:num->Y->num->(num->num)->L) n
                            (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
                               (group_sum (FST(N n)) {i:num | i < dk}
                                  (\i. SND (N n)
                                         ((ph:num->((num->num)->L)->
                                              (num->num)->L) n (c i))
                                         ((b:num->num->Y) n i))))`]
    FINITE_INVARIANT_ACTION_FAMILY) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
        (group_sum (FST(N n)) {i:num | i < dk}
           (\i. SND (N n) ((ph:num->((num->num)->L)->(num->num)->L) n (c i))
                      ((b:num->num->Y) n i))) IN group_carrier(FST(N n))`
    (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `FST((N:num->Y group#(((num->num)->L)->Y->Y)) n)`;
                   `SND((N:num->Y group#(((num->num)->L)->Y->Y)) n)`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_SUM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
      `(M:num->X group#(R->X->X)) n`;
      `(J:num->((num->num)->L)->bool) n`;
      `(N:num->Y group#(((num->num)->L)->Y->Y)) n`;
      `(ph:num->((num->num)->L)->(num->num)->L) n`;
      `(ps:num->((num->num)->L)->R) n`; `(pr:num->Y->X) n`; `dk:num`;
      `(b:num->num->Y) n`; `mB:((num->num)->L)->bool`; `k:num`;
      `(crd:num->Y->num->(num->num)->L) n`;
      `f:(num->num)->L`; `f':(num->num)->L`;
      `c:num->(num->num)->L`; `c':num->(num->num)->L`]
     PATCHING_LEVEL_ACTION_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN
   `G3:num->((((num->num)->L)->bool)#(num->((num->num)->L)->bool))->
           (num->((num->num)->L)->bool)` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`l:L ring`; `ideal_pow (l:L ring) m k`; `dk:num`;
                 `{n:num | k <= n}`; `wc:num->num->num->L`]
    FINITE_INVARIANT_VECTOR_FAMILY) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `G4:num->num->num->(L->bool)` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\n. (G1:num->(((num->num)->L)->bool)->(((num->num)->L)->bool)) n,
        (G2:num->(((num->num)->L)->bool)->(R->bool)) n,
        (G3:num->((((num->num)->L)->bool)#(num->((num->num)->L)->bool))->
               (num->((num->num)->L)->bool)) n,
        (G4:num->num->num->(L->bool)) n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (G1:num->(((num->num)->L)->bool)->(((num->num)->L)->bool))
            {n:num | k <= n} CROSS
      (IMAGE (G2:num->(((num->num)->L)->bool)->(R->bool)) {n:num | k <= n} CROSS
       (IMAGE (G3:num->((((num->num)->L)->bool)#(num->((num->num)->L)->bool))->
                     (num->((num->num)->L)->bool)) {n:num | k <= n} CROSS
        IMAGE (G4:num->num->num->(L->bool)) {n:num | k <= n}))` THEN
    ASM_SIMP_TAC[FINITE_CROSS] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
    SIMP_TAC[FUN_IN_IMAGE];
    REWRITE_TAC[PAIR_EQ] THEN MAP_EVERY X_GEN_TAC [`n:num`; `n':num`] THEN
    STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The limit of the selected levels: on the subsequence, ph converges to an  *)
(* O-algebra endomorphism ph' of B and the action in coordinates to a        *)
(* B-module structure on B^d in which ph'(a) acts as a; ps converges to an   *)
(* epimorphism ps' from B onto R with ps'(c) = hR c and ps'(ph' X_i) = 0;    *)
(* the pr(b_i) converge in M to an O-basis, which gives the map from B^d     *)
(* onto M with kernel (X_i) B^d. Together they make a level at bot.          *)
(* The same works with a target M_n for each level and at finite levels,     *)
(* with targets M/m^(n+1) M.                                                 *)
(* ------------------------------------------------------------------------- *)

let PATCHING_LEVELS_LIMIT_ACTION_GEN = prove
 (`!(l:L ring) m r (R:R ring) hR (M:num->X group#(R->X->X))
    (J:num->((num->num)->L)->bool) (N:num->Y group#(((num->num)->L)->Y->Y))
    ph ps pr dk (b:num->num->Y) crd (u:num->num).
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        (!n. patching_level l r (R,hR) (M n) (J n)
               (N n,ph n,ps n,pr n,dk,b n)) /\
        (!n. ring_ideal (powser_ring l {i:num | i < r}) (J n)) /\
        (!n. J n SUBSET
             ideal_pow (powser_ring l {i:num | i < r})
               {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                    q monomial_1 IN m} n) /\
        (!n x. x IN group_carrier(FST(N n))
               ==> crd n x IN group_carrier(FST(free_module
                     (powser_ring l {i:num | i < r}) {i:num | i < dk})) /\
                   group_sum (FST(N n)) {i:num | i < dk}
                     (\i. SND (N n) (ph n (crd n x i)) (b n i)) = x) /\
        (!k. k <= u k) /\
        (!k k'.
           k <= k'
           ==> (!f. f IN ring_carrier(powser_ring l {i:num | i < r})
                    ==> ring_sub (powser_ring l {i:num | i < r})
                          (ph (u k) f) (ph (u k') f) IN
                        ideal_pow (powser_ring l {i:num | i < r})
                          {q | q IN ring_carrier(powser_ring l
                                                 {i:num | i < r}) /\
                               q monomial_1 IN m} k) /\
               (!f c. f IN ring_carrier(powser_ring l {i:num | i < r}) /\
                      c IN group_carrier(FST(free_module
                             (powser_ring l {i:num | i < r}) {i:num | i < dk}))
                      ==> !i. i < dk
                              ==> ring_sub (powser_ring l {i:num | i < r})
                                    (crd (u k) (SND (N(u k)) f
                                       (group_sum (FST(N(u k))) {i:num | i < dk}
                                          (\i. SND (N(u k)) (ph (u k) (c i))
                                                 (b (u k) i)))) i)
                                    (crd (u k') (SND (N(u k')) f
                                       (group_sum (FST(N(u k')))
                                        {i:num | i < dk}
                                          (\i. SND (N(u k')) (ph (u k') (c i))
                                                 (b (u k') i)))) i)
                                  IN ideal_pow (powser_ring l {i:num | i < r})
                                       {q | q IN ring_carrier
                                              (powser_ring l {i:num | i < r}) /\
                                            q monomial_1 IN m} k))
        ==> ?ph' A.
              ring_homomorphism(powser_ring l {i:num | i < r},
                                powser_ring l {i:num | i < r}) ph' /\
              (!c. c IN ring_carrier l ==> ph'(poly_const l c) =
               poly_const l c) /\
              (!f k. f IN ring_carrier(powser_ring l {i:num | i < r})
                     ==> ring_sub (powser_ring l {i:num | i < r})
                           (ph' f) (ph (u k) f) IN
                         ideal_pow (powser_ring l {i:num | i < r})
                           {q | q IN ring_carrier(powser_ring l
                                                  {i:num | i < r}) /\
                                q monomial_1 IN m} k) /\
              (!f c i. f IN ring_carrier(powser_ring l {i:num | i < r}) /\
                       c IN group_carrier(FST(free_module
                              (powser_ring l {i:num | i < r})
                                {i:num | i < dk})) /\
                       i < dk
                       ==> A f c i IN ring_carrier(powser_ring l
                                                   {i:num | i < r}) /\
                           !k. ring_sub (powser_ring l
                                         {i:num | i < r}) (A f c i)
                                 (crd (u k) (SND (N(u k)) f
                                    (group_sum (FST(N(u k))) {i:num | i < dk}
                                       (\i. SND (N(u k)) (ph (u k) (c i))
                                              (b (u k) i)))) i) IN
                               ideal_pow (powser_ring l {i:num | i < r})
                                 {q | q IN ring_carrier
                                        (powser_ring l {i:num | i < r}) /\
                                      q monomial_1 IN m} k) /\
              module (powser_ring l {i:num | i < r})
                (FST(free_module (powser_ring l {i:num | i < r})
                     {i:num | i < dk}),
                 \f c. RESTRICTION {i:num | i < dk} (A f c)) /\
              (!a c. a IN ring_carrier(powser_ring l {i:num | i < r}) /\
                     c IN group_carrier(FST(free_module
                            (powser_ring l {i:num | i < r}) {i:num | i < dk}))
                     ==> RESTRICTION {i:num | i < dk} (A (ph' a) c) =
                         SND(free_module (powser_ring l {i:num | i < r})
                                         {i:num | i < dk}) a c)`,
  let CRDVEC n f c =
    vsubst [n,`n:num`; f,`f:(num->num)->L`; c,`c:num->(num->num)->L`]
     `(crd:num->Y->num->(num->num)->L) n
        (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
           (group_sum (FST(N n)) {i:num | i < dk}
              (\i. SND (N n) ((ph:num->((num->num)->L)->(num->num)->L) n (c i))
                     ((b:num->num->Y) n i))))` in
  let CRDACT n f c = mk_comb(CRDVEC n f c,`i:num`) in
  let RADD x y =
    mk_icomb(mk_icomb(mk_icomb(`ring_add:((num->num)->L)ring->((num->num)->L)->
                                         ((num->num)->L)->((num->num)->L)`,
                               `B:((num->num)->L) ring`), x), y) in
  let TR_TH = prove
   (`!r (j:A->bool) K x y z.
        x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r /\
        ring_sub r x y IN ideal_pow r j K /\ ring_sub r y z IN ideal_pow r j K
        ==> ring_sub r x z IN ideal_pow r j K`,
    MESON_TAC[RING_SUB_IDEAL_EQUIV; RING_IDEAL_IDEAL_POW])
  and SY_TH = prove
   (`!r (j:A->bool) K x y.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_sub r x y IN ideal_pow r j K
        ==> ring_sub r y x IN ideal_pow r j K`,
    MESON_TAC[RING_SUB_IDEAL_EQUIV; RING_IDEAL_IDEAL_POW]) in
  let TR_TAC y = MATCH_MP_TAC TR_TH THEN EXISTS_TAC y
  and SY_TAC = MATCH_MP_TAC SY_TH in
  let CALC_TAC j n =
    REMOVE_THEN "CALC" (fun th -> LABEL_TAC "CALC" th THEN
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
                     (el j (CONJUNCTS(SPEC n th))))) in
  let SUBSET_TAC tm = MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME tm)) in
  let LIFTJ_TAC k =
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] (SPEC k (ASSUME
     `!K. (J:num->((num->num)->L)->bool) ((u:num->num) K) SUBSET
          ideal_pow (B:((num->num)->L) ring) mB K`))) in
  let PTW_TAC =
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`]
      ADICALLY_COMPLETE_SEPARATED_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC in
  let ACTCONT_TAC n f f' c c' =
    MP_TAC(ISPECL
     [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
      mk_comb(`M:num->X group#(R->X->X)`,n);
      mk_comb(`J:num->((num->num)->L)->bool`,n);
      mk_comb(`N:num->Y group#(((num->num)->L)->Y->Y)`,n);
      mk_comb(`ph:num->((num->num)->L)->(num->num)->L`,n);
      mk_comb(`ps:num->((num->num)->L)->R`,n); mk_comb(`pr:num->Y->X`,n);
      `dk:num`; mk_comb(`b:num->num->Y`,n); `mB:((num->num)->L)->bool`;
      `K:num`; mk_comb(`crd:num->Y->num->(num->num)->L`,n); f; f'; c; c']
     PATCHING_LEVEL_ACTION_CONTINUOUS) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; IN_RING_IDEAL_0;
                 RING_IDEAL_IDEAL_POW; ETA_AX] in
  let UK = `(u:num->num) K` and UK' = `(u:num->num) K'` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `{i:num | i < r}`]
    POWSER_RING_COMPLETE_LOCAL_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier (B:((num->num)->L) ring) /\
              q monomial_1 IN (m:L->bool)}` THEN
  SUBGOAL_THEN `ring_ideal (B:((num->num)->L) ring) mB`
  ASSUME_TAC THENL [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_homomorphism(B,B) ((ph:num->((num->num)->L)->(num->num)->L) n) /\
        module (B:((num->num)->L) ring)
          ((N:num->Y group#(((num->num)->L)->Y->Y)) n) /\
        (!c. c IN ring_carrier l ==> ph n (poly_const l c) = poly_const l c)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "patching_level"
                               with Failure _ -> false)) (concl th))) THEN
    EXPAND_TAC "B" THEN SIMP_TAC[patching_level];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "C" o check (fun th ->
    try let vs,bod = strip_forall(concl th) in
        length vs = 2 && is_imp bod &&
        (let a = lhand bod in is_comb a &&
           fst(dest_const(fst(strip_comb a))) = "<=")
    with Failure _ -> false)) THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier B
        ==> ?z. z IN ring_carrier B /\
                !k. ring_sub B z ((ph:num->((num->num)->L)->(num->num)->L)
                                    ((u:num->num) k) f)
                    IN ideal_pow (B:((num->num)->L) ring) mB k`
  MP_TAC THENL
   [X_GEN_TAC `f:(num->num)->L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`]
      ADICALLY_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    CONJ_TAC THENL
     [GEN_TAC THEN ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    REMOVE_THEN "C" (fun th -> LABEL_TAC "C" th THEN
      MP_TAC(CONJUNCT1(MP (SPECL [`n:num`; `SUC n`] th)
                          (ARITH_RULE `n <= SUC n`)))) THEN
    DISCH_THEN(MP_TAC o SPEC `f:(num->num)->L`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `ideal_pow (B:((num->num)->L) ring) mB n`]
      RING_SUB_IDEAL_EQUIV) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN(X_CHOOSE_TAC `ph':((num->num)->L)->(num->num)->L` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  SUBGOAL_THEN
   `!f c i.
      f IN ring_carrier B /\
      c IN group_carrier(FST(free_module B {i:num | i < dk})) /\ i < dk
      ==> ?z. z IN ring_carrier B /\
              !k. ring_sub B z
                   ((crd:num->Y->num->(num->num)->L) ((u:num->num) k)
                     (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) (u k)) f
                       (group_sum (FST(N(u k))) {i:num | i < dk}
                         (\i. SND (N(u k))
                               ((ph:num->((num->num)->L)->(num->num)->L)
                                  (u k) (c i))
                               ((b:num->num->Y) (u k) i)))) i)
                  IN ideal_pow (B:((num->num)->L) ring) mB k`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`]
      ADICALLY_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!n. (crd:num->Y->num->(num->num)->L) n
            (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
               (group_sum (FST(N n)) {i:num | i < dk}
                  (\i. SND (N n) ((ph:num->((num->num)->L)->(num->num)->L) n
                                  (c i))
                         ((b:num->num->Y) n i)))) i IN ring_carrier B`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
          (group_sum (FST(N n)) {i:num | i < dk}
             (\i. SND (N n) ((ph:num->((num->num)->L)->(num->num)->L) n (c i))
                        ((b:num->num->Y) n i))) IN group_carrier(FST(N n))`
      (fun th -> ASM_SIMP_TAC[th]) THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `FST((N:num->Y group#(((num->num)->L)->Y->Y)) n)`;
                     `SND((N:num->Y group#(((num->num)->L)->Y->Y)) n)`]
        MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[GROUP_SUM];
      ASM_REWRITE_TAC[]] THEN
    X_GEN_TAC `n:num` THEN
    REMOVE_THEN "C" (fun th -> LABEL_TAC "C" th THEN
      MP_TAC(CONJUNCT2(MP (SPECL [`n:num`; `SUC n`] th)
                          (ARITH_RULE `n <= SUC n`)))) THEN
    DISCH_THEN(MP_TAC o SPECL [`f:(num->num)->L`; `c:num->(num->num)->L`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `ideal_pow (B:((num->num)->L) ring) mB n`]
      RING_SUB_IDEAL_EQUIV) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_TAC
     `A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  (let CALC_TH = BETA_RULE(ISPECL
    [`B:((num->num)->L) ring`; `(N:num->Y group#(((num->num)->L)->Y->Y)) n`;
     `(ph:num->((num->num)->L)->(num->num)->L) n`; `{i:num | i < dk}`;
     `(J:num->((num->num)->L)->bool) n`;
     `\c. group_sum (FST((N:num->Y group#(((num->num)->L)->Y->Y)) n))
            {i:num | i < dk}
            (\i. SND (N n) ((ph:num->((num->num)->L)->(num->num)->L) n (c i))
                   ((b:num->num->Y) n i))`;
     `(crd:num->Y->num->(num->num)->L) n`] TWISTED_COORDINATE_CALCULUS) in
   SUBGOAL_THEN (mk_forall(`n:num`, rand(concl CALC_TH))) (LABEL_TAC "CALC")
   THENL
    [X_GEN_TAC `n:num` THEN MATCH_MP_TAC CALC_TH THEN
     FIRST_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
       can (find_term (fun t -> try fst(dest_const t) = "patching_level"
                                with Failure _ -> false)) (concl th))) THEN
     DISCH_THEN(MP_TAC o MATCH_MP PATCHING_LEVEL_TWISTED_EPIMORPHISM) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
     ALL_TAC]) THEN
  SUBGOAL_THEN `!c. c IN ring_carrier l
                    ==> poly_const l c IN ring_carrier (B:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(K:num) (n:num).
        K <= n
        ==> ideal_pow (B:((num->num)->L) ring) mB n SUBSET ideal_pow B mB K`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!K. (J:num->((num->num)->L)->bool) ((u:num->num) K) SUBSET
        ideal_pow (B:((num->num)->L) ring) mB K`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n f c i. f IN ring_carrier B /\
              c IN group_carrier(FST(free_module B {i:num | i < dk})) /\ i < dk
              ==> (crd:num->Y->num->(num->num)->L) n
                    (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) n) f
                       (group_sum (FST(N n)) {i:num | i < dk}
                          (\i. SND (N n)
                                 ((ph:num->((num->num)->L)->(num->num)->L) n
                                  (c i))
                                 ((b:num->num->Y) n i)))) i IN
                  ring_carrier (B:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < dk}` THEN
    REMOVE_THEN "CALC" (fun th -> LABEL_TAC "CALC" th THEN
      ASM_SIMP_TAC[IN_ELIM_THM; CONJUNCT1(SPEC `n:num` th)]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ph':((num->num)->L)->(num->num)->L`;
    `A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`; `B:((num->num)->L) ring`;
                   `mB:((num->num)->L)->bool`;
                   `\k. (ph:num->((num->num)->L)->(num->num)->L)
                          ((u:num->num) k)`;
                   `ph':((num->num)->L)->(num->num)->L`]
      RING_HOMOMORPHISM_ADIC_LIMIT) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `a:L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`]
      ADICALLY_COMPLETE_SEPARATED_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `poly_const l (a:L) =
      (ph:num->((num->num)->L)->(num->num)->L) ((u:num->num) k)
        (poly_const l a)`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    SUBGOAL_THEN
     `!f c. f IN ring_carrier B /\
            c IN group_carrier(FST(free_module B {i:num | i < dk}))
            ==> RESTRICTION {i:num | i < dk}
                  ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
                     f c) IN
                group_carrier(FST(free_module (B:((num->num)->L) ring)
                                   {i:num | i < dk}))`
    (LABEL_TAC "CLOS") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
      ALL_TAC] THEN
    REWRITE_TAC[module_def] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `B:((num->num)->L) ring` MODULE_IMP_ABELIAN_GROUP) THEN
      EXISTS_TAC `SND(free_module (B:((num->num)->L) ring)
                      {i:num | i < dk})` THEN
      REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
      REMOVE_THEN "CLOS" (fun th -> REWRITE_TAC[th]);
      MAP_EVERY X_GEN_TAC [`a:(num->num)->L`; `x:num->(num->num)->L`;
                           `y:num->(num->num)->L`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul (FST(free_module B {i:num | i < dk})) x y IN
        group_carrier(FST(free_module (B:((num->num)->L) ring)
                           {i:num | i < dk}))`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 FREE_MODULE_OPERATIONS] THEN
      PTW_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `K:num` THEN
      TR_TAC (CRDACT UK `a:(num->num)->L`
        `group_mul (FST(free_module (B:((num->num)->L) ring)
                         {i:num | i < dk})) x y`) THEN
      ASM_SIMP_TAC[RING_ADD; ETA_AX] THEN
      TR_TAC (RADD (CRDACT UK `a:(num->num)->L` `x:num->(num->num)->L`)
                   (CRDACT UK `a:(num->num)->L` `y:num->(num->num)->L`)) THEN
      ASM_SIMP_TAC[RING_ADD; ETA_AX] THEN CONJ_TAC THENL
       [LIFTJ_TAC `K:num` THEN CALC_TAC 1 UK THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        MATCH_MP_TAC IN_RING_IDEAL_SUB_ADD THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THEN SY_TAC THEN
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`a:(num->num)->L`; `a':(num->num)->L`;
                           `c:num->(num->num)->L`] THEN STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 FREE_MODULE_OPERATIONS] THEN
      PTW_TAC THEN ASM_SIMP_TAC[RING_ADD] THEN X_GEN_TAC `K:num` THEN
      TR_TAC (CRDACT UK `ring_add (B:((num->num)->L) ring) a a'`
                        `c:num->(num->num)->L`) THEN
      ASM_SIMP_TAC[RING_ADD; ETA_AX] THEN
      TR_TAC (RADD (CRDACT UK `a:(num->num)->L` `c:num->(num->num)->L`)
                   (CRDACT UK `a':(num->num)->L` `c:num->(num->num)->L`)) THEN
      ASM_SIMP_TAC[RING_ADD; ETA_AX] THEN CONJ_TAC THENL
       [LIFTJ_TAC `K:num` THEN CALC_TAC 2 UK THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        MATCH_MP_TAC IN_RING_IDEAL_SUB_ADD THEN
        ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN CONJ_TAC THEN SY_TAC THEN
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`a:(num->num)->L`; `a':(num->num)->L`;
                           `c:num->(num->num)->L`] THEN STRIP_TAC THEN
      PTW_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `K:num` THEN
      TR_TAC (CRDACT UK `ring_mul (B:((num->num)->L) ring) a a'`
                        `c:num->(num->num)->L`) THEN
      ASM_SIMP_TAC[RING_MUL; ETA_AX] THEN
      TR_TAC (CRDACT UK `a:(num->num)->L`
                (CRDVEC UK `a':(num->num)->L` `c:num->(num->num)->L`)) THEN
      ASM_SIMP_TAC[RING_MUL; ETA_AX] THEN CONJ_TAC THENL
       [LIFTJ_TAC `K:num` THEN CALC_TAC 3 UK THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      TR_TAC (CRDACT UK `a:(num->num)->L`
        `RESTRICTION {i:num | i < dk}
          ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
             a' c)`) THEN
      ASM_SIMP_TAC[RING_MUL; ETA_AX] THEN
      CONJ_TAC THENL [ALL_TAC; SY_TAC THEN ASM_SIMP_TAC[ETA_AX]] THEN
      ACTCONT_TAC UK `a:(num->num)->L` `a:(num->num)->L`
        (CRDVEC UK `a':(num->num)->L` `c:num->(num->num)->L`)
        `RESTRICTION {i:num | i < dk}
           ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
              a' c)` THEN
      ANTS_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
        SY_TAC THEN ASM_SIMP_TAC[ETA_AX];
        DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]];
      X_GEN_TAC `c:num->(num->num)->L` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THENL
       [POP_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM]) THEN
        SUBGOAL_THEN `(c:num->(num->num)->L) i IN ring_carrier B`
        ASSUME_TAC THENL
         [MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
          EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`B:((num->num)->L) ring`; `mB:((num->num)->L)->bool`]
          ADICALLY_COMPLETE_SEPARATED_EQ) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_1] THEN X_GEN_TAC `K:num` THEN
        TR_TAC (CRDACT UK `ring_1 (B:((num->num)->L) ring)`
                          `c:num->(num->num)->L`) THEN
        ASM_SIMP_TAC[RING_1; ETA_AX] THEN
        LIFTJ_TAC `K:num` THEN CALC_TAC 4 UK THEN
        ASM_REWRITE_TAC[IN_ELIM_THM];
        UNDISCH_TAC `~((i:num) IN {i:num | i < dk})` THEN
        UNDISCH_TAC
         `(c:num->(num->num)->L) IN
          group_carrier(FST(free_module B {i:num | i < dk}))` THEN
        REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM;
          MESON[IN] `!s (f:num->(num->num)->L).
                       EXTENSIONAL s f <=> f IN EXTENSIONAL s`;
          IN_EXTENSIONAL] THEN
        MESON_TAC[]]];
    SUBGOAL_THEN
     `!n x. x IN ring_carrier B
            ==> (ph:num->((num->num)->L)->(num->num)->L) n x IN
                ring_carrier (B:((num->num)->L) ring)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `B:((num->num)->L) ring` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:(num->num)->L`; `c:num->(num->num)->L`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < dk ==> (c:num->(num->num)->L) j IN ring_carrier B`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [el 2 (CONJUNCTS FREE_MODULE_OPERATIONS)] THEN
    PTW_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `K:num` THEN
    ABBREV_TAC
     `K' = K + CARD(ring_carrier(quotient_ring (B:((num->num)->L) ring)
                                  (ideal_pow B mB K))) EXP dk` THEN
    SUBGOAL_THEN
     `ideal_pow (B:((num->num)->L) ring) mB K' SUBSET ideal_pow B mB K /\
      ideal_pow B mB K' SUBSET
      ideal_pow B mB (CARD(ring_carrier(quotient_ring B (ideal_pow B mB K)))
                      EXP dk)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC(ASSUME `!(K:num) (n:num).
                             K <= n
                             ==> ideal_pow (B:((num->num)->L) ring) mB n SUBSET
                                 ideal_pow B mB K`) THEN
      EXPAND_TAC "K'" THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(J:num->((num->num)->L)->bool) ((u:num->num) K') SUBSET
      ideal_pow (B:((num->num)->L) ring) mB K`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    TR_TAC (CRDACT UK' `(ph':((num->num)->L)->(num->num)->L) a`
                       `c:num->(num->num)->L`) THEN
    ASM_SIMP_TAC[RING_MUL; ETA_AX] THEN CONJ_TAC THENL
     [SUBSET_TAC
       `ideal_pow (B:((num->num)->L) ring) mB K' SUBSET ideal_pow B mB K` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TR_TAC (CRDACT UK'
      `(ph:num->((num->num)->L)->(num->num)->L) ((u:num->num) K') a`
      `c:num->(num->num)->L`) THEN
    ASM_SIMP_TAC[RING_MUL; ETA_AX] THEN CONJ_TAC THENL
     [ALL_TAC;
      SUBSET_TAC
       `(J:num->((num->num)->L)->bool) ((u:num->num) K') SUBSET
        ideal_pow (B:((num->num)->L) ring) mB K` THEN
      CALC_TAC 5 UK' THEN ASM_REWRITE_TAC[IN_ELIM_THM]] THEN
    ACTCONT_TAC UK' `(ph':((num->num)->L)->(num->num)->L) a`
      `(ph:num->((num->num)->L)->(num->num)->L) ((u:num->num) K') a`
      `c:num->(num->num)->L` `c:num->(num->num)->L` THEN
    ANTS_TAC THENL
     [SUBSET_TAC
       `ideal_pow (B:((num->num)->L) ring) mB K' SUBSET
        ideal_pow B mB (CARD(ring_carrier(quotient_ring B (ideal_pow B mB K)))
                        EXP dk)` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]]);;

let PATCHING_LEVELS_LIMIT_RING_GEN = prove
 (`!(l:L ring) m r (R:R ring) hR (M:num->X group#(R->X->X))
    (J:num->((num->num)->L)->bool) (N:num->Y group#(((num->num)->L)->Y->Y))
    ph ps pr dk (b:num->num->Y) (u:num->num) ph'.
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        (!n. patching_level l r (R,hR) (M n) (J n)
               (N n,ph n,ps n,pr n,dk,b n)) /\
        (!k k'.
           k <= k'
           ==> !f. f IN ring_carrier(powser_ring l {i:num | i < r})
                   ==> ring_sub R (ps (u k) f) (ps (u k') f) IN
                       ideal_pow R
                         (IMAGE (ps 0)
                            {q | q IN ring_carrier(powser_ring l
                                                   {i:num | i < r}) /\
                                 q monomial_1 IN m}) k) /\
        ring_homomorphism(powser_ring l {i:num | i < r},
                          powser_ring l {i:num | i < r}) ph' /\
        (!f k. f IN ring_carrier(powser_ring l {i:num | i < r})
               ==> ring_sub (powser_ring l {i:num | i < r})
                     (ph' f) (ph (u k) f) IN
                   ideal_pow (powser_ring l {i:num | i < r})
                     {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                          q monomial_1 IN m} k)
        ==> ?ps'. ring_epimorphism(powser_ring l {i:num | i < r},R) ps' /\
                  (!c. c IN ring_carrier l ==> ps'(poly_const l c) = hR c) /\
                  (!i. i < r ==> ps'(ph'(poly_var l i)) = ring_0 R) /\
                  (!f k. f IN ring_carrier(powser_ring l {i:num | i < r})
                         ==> ring_sub R (ps' f) (ps (u k) f) IN
                             ideal_pow R
                               (IMAGE (ps 0)
                                  {q | q IN ring_carrier
                                         (powser_ring l {i:num | i < r}) /\
                                       q monomial_1 IN m}) k)`,
  let psc_tm = `!n f. f IN ring_carrier B
                      ==> (ps:num->((num->num)->L)->R) n f IN ring_carrier R` in
  let hlp_tm = `!k x1 x2. x1 IN ring_carrier R /\ x2 IN ring_carrier R /\
                          ring_sub R x1 x2 IN ideal_pow R mR k /\
                          x2 IN ideal_pow R mR k
                          ==> x1 IN ideal_pow (R:R ring) mR k` in
  let img_tm = `!n k. IMAGE ((ps:num->((num->num)->L)->R) n) (ideal_pow B mB k)
                      SUBSET ideal_pow R mR k` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `{i:num | i < r}`]
    POWSER_RING_COMPLETE_LOCAL_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier (B:((num->num)->L) ring) /\
              q monomial_1 IN (m:L->bool)}` THEN
  SUBGOAL_THEN `ring_ideal (B:((num->num)->L) ring) mB`
  ASSUME_TAC THENL [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_epimorphism(B,R) ((ps:num->((num->num)->L)->R) n) /\
        (!c. c IN ring_carrier l ==> ps n (poly_const l c) = hR c) /\
        (!i. i < r
             ==> ps n ((ph:num->((num->num)->L)->(num->num)->L) n
                         (poly_var l i)) = ring_0 R) /\
        ring_homomorphism(B,B) (ph n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "patching_level"
                               with Failure _ -> false)) (concl th))) THEN
    EXPAND_TAC "B" THEN SIMP_TAC[patching_level];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                 `(ps:num->((num->num)->L)->R) 0`; `mB:((num->num)->L)->bool`]
    RING_EPIMORPHISM_ADIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `mR = IMAGE ((ps:num->((num->num)->L)->R) 0) mB` THEN
  SUBGOAL_THEN
   `!n k. IMAGE ((ps:num->((num->num)->L)->R) n) (ideal_pow B mB k) SUBSET
          ideal_pow R mR k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    EXPAND_TAC "mR" THEN
    MATCH_MP_TAC(SET_RULE `!s t:R->bool. s = t ==> s SUBSET t`) THEN
    MATCH_MP_TAC RING_EPIMORPHISM_LOCAL_IMAGE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`B:((num->num)->L) ring`; `R:R ring`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!n f. f IN ring_carrier B
          ==> (ps:num->((num->num)->L)->R) n f IN ring_carrier R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `B:((num->num)->L) ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x1 x2. x1 IN ring_carrier R /\ x2 IN ring_carrier R /\
              ring_sub R x1 x2 IN ideal_pow R mR k /\ x2 IN ideal_pow R mR k
              ==> x1 IN ideal_pow (R:R ring) mR k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:R ring`; `ideal_pow (R:R ring) mR k`;
                   `ring_sub (R:R ring) x1 x2`; `x2:R`] IN_RING_IDEAL_ADD) THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW;
                 RING_RULE `ring_add r (ring_sub r a b) b = a:R`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN ring_carrier B
        ==> ?z. z IN ring_carrier R /\
                !k. ring_sub R z
                  ((ps:num->((num->num)->L)->R) ((u:num->num) k) f)
                    IN ideal_pow (R:R ring) mR k`
  MP_TAC THENL
   [X_GEN_TAC `f:(num->num)->L` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:R ring`; `mR:R->bool`] ADICALLY_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `SUC n`] o check (fun th ->
      try let vs,bod = strip_forall(concl th) in
          length vs = 2 && is_imp bod &&
          (let a = lhand bod in is_comb a &&
             fst(dest_const(fst(strip_comb a))) = "<=")
      with Failure _ -> false)) THEN
    REWRITE_TAC[ARITH_RULE `n <= SUC n`] THEN
    DISCH_THEN(MP_TAC o SPEC `f:(num->num)->L`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`R:R ring`; `ideal_pow (R:R ring) mR n`]
      RING_SUB_IDEAL_EQUIV) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `ps':((num->num)->L)->R` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  SUBGOAL_THEN `ring_homomorphism(B,R) (ps':((num->num)->L)->R)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`; `mR:R->bool`;
                   `\k. (ps:num->((num->num)->L)->R) ((u:num->num) k)`;
                   `ps':((num->num)->L)->R`]
      RING_HOMOMORPHISM_ADIC_LIMIT) THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  EXISTS_TAC `ps':((num->num)->L)->R` THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                   `mB:((num->num)->L)->bool`; `mR:R->bool`;
                   `ps':((num->num)->L)->R`]
      RING_HOMOMORPHISM_ADIC_SURJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `f:(num->num)->L`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:(num->num)->L) IN ring_carrier B` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
        ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME hlp_tm) THEN
      EXISTS_TAC `(ps:num->((num->num)->L)->R) ((u:num->num) n) f` THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`(u:num->num) n`; `n:num`] (ASSUME img_tm)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`y:R`; `n:num`] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_epimorphism(B,R)
          ((ps:num->((num->num)->L)->R) ((u:num->num) n))`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ring_epimorphism; EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `y:R` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `f:(num->num)->L`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      EXISTS_TAC `f:(num->num)->L` THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `c:L` THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_const l (c:L) IN ring_carrier (B:((num->num)->L) ring)`
      ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_CONST]; ALL_TAC] THEN
    SUBGOAL_THEN `(hR:L->R) c IN ring_carrier R` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(hR:L->R) c = (ps:num->((num->num)->L)->R) 0 (poly_const l c)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(ASSUME psc_tm) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R:R ring`; `mR:R->bool`]
           ADICALLY_COMPLETE_SEPARATED_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `poly_const l (c:L):(num->num)->L` o
                  check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ps':((num->num)->L)->R`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `poly_var (l:L ring) (i:num) IN ring_carrier
                  (B:((num->num)->L) ring)` ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(ph':((num->num)->L)->(num->num)->L) (poly_var l i) IN ring_carrier B`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:R ring`; `mR:R->bool`]
           ADICALLY_COMPLETE_SEPARATED_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_SUB_RZERO] THEN X_GEN_TAC `k:num` THEN
    MATCH_MP_TAC(ASSUME hlp_tm) THEN
    EXISTS_TAC `(ps:num->((num->num)->L)->R) ((u:num->num) k)
                  ((ph':((num->num)->L)->(num->num)->L) (poly_var l i))` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_homomorphism(B,R) ((ps:num->((num->num)->L)->R) ((u:num->num) k)) /\
      ring_homomorphism(B,B)
        ((ph:num->((num->num)->L)->(num->num)->L) ((u:num->num) k))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ph:num->((num->num)->L)->(num->num)->L) ((u:num->num) k) (poly_var l i)
      IN ring_carrier B`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(ps:num->((num->num)->L)->R) ((u:num->num) k)
        ((ph':((num->num)->L)->(num->num)->L) (poly_var l i)) =
      ps (u k) (ring_sub B (ph' (poly_var l i))
                           ((ph:num->((num->num)->L)->(num->num)->L) (u k)
                              (poly_var l i)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
        check (fun th -> rand(concl th) = `(ps:num->((num->num)->L)->R)
                                             ((u:num->num) k)`)) THEN
      ASM_SIMP_TAC[RING_SUB_RZERO];
      MP_TAC(SPECL [`(u:num->num) k`; `k:num`] (ASSUME img_tm)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]]]);;

let PATCHING_LEVELS_LIMIT_MODULE_FIN = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X))
    (J:num->((num->num)->L)->bool) (N:num->Y group#(((num->num)->L)->Y->Y))
    ph ps (pr:num->Y->X->bool) dk (b:num->num->Y) prl crd (e:num->X) oc
    (u:num->num) A ps'.
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        module R M /\ ring_homomorphism(l,R) hR /\
        (!n. patching_level l r (R,hR)
               (quotient_module M
                  (module_ideal_pow l (FST M,\a. SND M (hR a)) m (SUC n)))
               (J n) (N n,ph n,ps n,pr n,dk,b n)) /\
        (!n x. x IN group_carrier(FST(N n)) ==> prl n x IN pr n x) /\
        (!n. J n SUBSET ring_carrier(powser_ring l {i:num | i < r})) /\
        (!n q. q IN J n ==> q monomial_1 IN ideal_pow l m (SUC n)) /\
        (!n x. x IN group_carrier(FST(N n))
               ==> crd n x IN group_carrier(FST(free_module
                     (powser_ring l {i:num | i < r}) {i:num | i < dk})) /\
                   group_sum (FST(N n)) {i:num | i < dk}
                     (\i. SND (N n) (ph n (crd n x i)) (b n i)) = x) /\
        (!i. i < dk ==> e i IN group_carrier(FST M)) /\
        module_isomorphism l
          (free_module l {i:num | i < dk},(FST M,\a. SND M (hR a)))
          (\a. group_sum (FST M) {i:num | i < dk}
                 (\i. SND M (hR(a i)) (e i))) /\
        (!x. x IN group_carrier(FST M)
             ==> oc x IN group_carrier(FST(free_module l {i:num | i < dk})) /\
                 group_sum (FST M) {i:num | i < dk}
                   (\i. SND M (hR(oc x i)) (e i)) = x) /\
        (!k. k <= u k) /\
        (!k k'. k <= k'
                ==> !i j. i < dk /\ j < dk
                          ==> ring_sub l (oc (prl (u k) (b (u k) i)) j)
                                         (oc (prl (u k') (b (u k') i)) j) IN
                              ideal_pow l m k) /\
        (!f c i. f IN ring_carrier(powser_ring l {i:num | i < r}) /\
                 c IN group_carrier(FST(free_module
                        (powser_ring l {i:num | i < r}) {i:num | i < dk})) /\
                 i < dk
                 ==> A f c i IN ring_carrier(powser_ring l {i:num | i < r}) /\
                     !k. ring_sub (powser_ring l {i:num | i < r}) (A f c i)
                           (crd (u k) (SND (N(u k)) f
                              (group_sum (FST(N(u k))) {i:num | i < dk}
                                 (\i. SND (N(u k)) (ph (u k) (c i))
                                        (b (u k) i)))) i) IN
                         ideal_pow (powser_ring l {i:num | i < r})
                           {q | q IN ring_carrier
                                  (powser_ring l {i:num | i < r}) /\
                                q monomial_1 IN m} k) /\
        ring_epimorphism(powser_ring l {i:num | i < r},R) ps' /\
        (!f k. f IN ring_carrier(powser_ring l {i:num | i < r})
               ==> ring_sub R (ps' f) (ps (u k) f) IN
                   ideal_pow R
                     (IMAGE (ps 0)
                        {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                             q monomial_1 IN m}) k)
        ==> ?pr'. group_epimorphism
                   (FST(free_module (powser_ring l {i:num | i < r})
                                    {i:num | i < dk}),FST M) pr' /\
                  (!f c. f IN ring_carrier(powser_ring l {i:num | i < r}) /\
                         c IN group_carrier(FST(free_module
                                (powser_ring l {i:num | i < r})
                                {i:num | i < dk}))
                         ==> pr'(RESTRICTION {i:num | i < dk} (A f c)) =
                             SND M (ps' f) (pr' c)) /\
                  (!c. c IN group_carrier(FST(free_module
                              (powser_ring l {i:num | i < r}) {i:num | i < dk}))
                       ==> (pr' c = group_id(FST M) <=>
                            !i. i < dk ==> c i monomial_1 = ring_0 l))`,
  let LEV_CHK = check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "patching_level"
                             with Failure _ -> false)) (concl th) &&
    is_forall(concl th)) in
  let TH0 = `\a. group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
                   (\i. SND M ((hR:L->R)(a i)) ((e:num->X) i))` in
  let THW2 = `\a. group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
                    (\i. SND M ((hR:L->R)(a i)) ((w:num->X) i))` in
  let CTIN = REWRITE_RULE[] (ISPECL
    [`B:((num->num)->L) ring`; `l:L ring`; `\p:(num->num)->L. p monomial_1`]
    RING_HOMOMORPHISM_IN_CARRIER) in
  let SG_TRANS = prove
   (`!G s x y z:A.
        s subgroup_of G /\ x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\ group_div G x y IN s /\ group_div G y z IN s
        ==> group_div G x z IN s`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `group_div G x z = group_mul G (group_div G x y) (group_div G y (z:A))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(GROUP_RULE
       `!G x y z:A. x IN group_carrier G /\ y IN group_carrier G /\
                    z IN group_carrier G
                    ==> group_div G x z =
                        group_mul G (group_div G x y) (group_div G y z)`) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[IN_SUBGROUP_MUL]]) in
  let SGT_TAC y = MATCH_MP_TAC SG_TRANS THEN EXISTS_TAC y in
  let CRDV = `(crd:num->Y->num->(num->num)->L) ((u:num->num) K')
                (SND ((N:num->Y group#(((num->num)->L)->Y->Y)) (u K')) f
                   (group_sum (FST(N (u K'))) {i:num | i < dk}
                      (\i. SND (N (u K'))
                             ((ph:num->((num->num)->L)->(num->num)->L) (u K')
                                ((c:num->(num->num)->L) i))
                             ((b:num->num->Y) (u K') i))))` in
  let CRDI = mk_comb(CRDV,`i:num`) in
  let X1T = subst [CRDV,`cv:num->(num->num)->L`]
   `group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
      (\i. SND M ((hR:L->R) ((cv:num->(num->num)->L) i monomial_1))
             ((w:num->X) i))`
  and X2T = subst [CRDV,`cv:num->(num->num)->L`]
   `group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
      (\i. SND M ((hR:L->R) ((cv:num->(num->num)->L) i monomial_1))
             ((prl:num->Y->X) ((u:num->num) K') ((b:num->num->Y) (u K') i)))`
  and YT =
   `group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
      (\i. SND M ((hR:L->R) ((c:num->(num->num)->L) i monomial_1))
             ((prl:num->Y->X) ((u:num->num) K') ((b:num->num->Y) (u K') i)))` in
  let X3T = mk_comb(mk_comb(`SND(M:X group#(R->X->X))`,
                            `(ps':((num->num)->L)->R) f`), YT) in
  let H1 = `!q. q IN ring_carrier B
                ==> (q:(num->num)->L) monomial_1 IN ring_carrier l`
  and H2 = `!q q' K. q IN ring_carrier B /\ q' IN ring_carrier B /\
                     ring_sub B q q' IN ideal_pow (B:((num->num)->L) ring) mB K
                     ==> ring_sub l ((q:(num->num)->L) monomial_1)
                                    (q' monomial_1) IN
                         ideal_pow l (m:L->bool) K`
  and SMT = `module_ideal_pow l (FST(M:X group#(R->X->X)),
                                 \a. SND M ((hR:L->R) a)) m t` in
  let THETAC =
   `group_sum (FST((N:num->Y group#(((num->num)->L)->Y->Y)) ((u:num->num) K')))
      {i:num | i < dk}
      (\i. SND (N (u K'))
             ((ph:num->((num->num)->L)->(num->num)->L) (u K')
                ((c:num->(num->num)->L) i))
             ((b:num->num->Y) (u K') i))` in
  let FX = mk_comb(mk_comb(`SND((N:num->Y group#(((num->num)->L)->Y->Y))
                                 ((u:num->num) K'))`,
                           `f:(num->num)->L`), THETAC) in
  let THIN = mk_comb(mk_comb(`(IN):Y->(Y->bool)->bool`, THETAC),
    `group_carrier(FST((N:num->Y group#(((num->num)->L)->Y->Y))
                       ((u:num->num) K')))`) in
  let EQ2 = mk_eq(X2T, mk_comb(mk_comb(`SND(M:X group#(R->X->X))`,
                  `(ps:num->((num->num)->L)->R) ((u:num->num) K') f`), YT)) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `{i:num | i < r}`]
    POWSER_RING_COMPLETE_LOCAL_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `module l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module l
      (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a)) /\
    IMAGE (\a. group_sum (FST M) {i:num | i < dk}
                 (\i. SND M (hR(a i)) ((e:num->X) i)))
          (group_carrier(FST(free_module l {i:num | i < dk}))) =
    group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST] o
      check (fun th -> not(is_forall(concl th)) &&
        can (find_term (fun x -> try fst(dest_const x) = "module_isomorphism"
                                 with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) {i:num | i < dk}`;
                   `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`; TH0]
      FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
                 FINITE_NUMSEG_LT; MODULE_EPIMORPHISM_GEN; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (!i. i < dk
             ==> (prl:num->Y->X) n ((b:num->num->Y) n i) IN
                 group_carrier(FST(M:X group#(R->X->X)))) /\
        ring_epimorphism(powser_ring l {i:num | i < r},R)
          ((ps:num->((num->num)->L)->R) n) /\
        (!x. x IN group_carrier(FST((N:num->Y group#(((num->num)->L)->Y->Y))
                                    n))
             ==> prl n x IN group_carrier(FST M)) /\
        IMAGE (\a. group_sum (FST M) {i:num | i < dk}
                     (\i. SND M ((hR:L->R)(a i)) (prl n (b n i))))
              (group_carrier(FST(free_module l {i:num | i < dk}))) =
        group_carrier(FST M) /\
        (!a. a IN group_carrier(FST(free_module l {i:num | i < dk})) /\
             group_sum (FST M) {i:num | i < dk}
               (\i. SND M (hR(a i)) (prl n (b n i))) IN
             module_ideal_pow l (FST M,\a. SND M (hR a)) m (SUC n)
             ==> !i. i < dk ==> a i IN ideal_pow l m (SUC n)) /\
        (!f c. f IN ring_carrier(powser_ring l {i:num | i < r}) /\
               c IN group_carrier(FST(free_module
                      (powser_ring l {i:num | i < r}) {i:num | i < dk}))
               ==> group_div (FST M)
                     (group_sum (FST M) {i:num | i < dk}
                        (\i. SND M (hR((crd:num->Y->num->(num->num)->L) n
                                 (SND (N n) f
                                   (group_sum (FST(N n)) {i:num | i < dk}
                                      (\i. SND (N n)
                                             ((ph:num->((num->num)->L)->
                                                  (num->num)->L) n (c i))
                                             (b n i)))) i monomial_1))
                               (prl n (b n i))))
                     (SND M (ps n f)
                        (group_sum (FST M) {i:num | i < dk}
                           (\i. SND M (hR((c i) monomial_1))
                                  (prl n (b n i))))) IN
                   module_ideal_pow l (FST M,\a. SND M (hR a)) m (SUC n))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o LEV_CHK) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
      `M:X group#(R->X->X)`; `SUC n`; `(J:num->((num->num)->L)->bool) n`;
      `(N:num->Y group#(((num->num)->L)->Y->Y)) n`;
      `(ph:num->((num->num)->L)->(num->num)->L) n`;
      `(ps:num->((num->num)->L)->R) n`; `(pr:num->Y->X->bool) n`; `dk:num`;
      `(b:num->num->Y) n`; `(prl:num->Y->X) n`]
     PATCHING_LEVEL_QUOTIENT_LIFTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NOT_SUC]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
      `M:X group#(R->X->X)`; `SUC n`; `(J:num->((num->num)->L)->bool) n`;
      `(N:num->Y group#(((num->num)->L)->Y->Y)) n`;
      `(ph:num->((num->num)->L)->(num->num)->L) n`;
      `(ps:num->((num->num)->L)->R) n`; `(pr:num->Y->X->bool) n`; `dk:num`;
      `(b:num->num->Y) n`; `(prl:num->Y->X) n`]
     PATCHING_LEVEL_QUOTIENT_REPRESENTATIVES) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [patching_level] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "patching_level" with Failure _ -> false)) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[]; FIRST_ASSUM ACCEPT_TAC; ASM_SIMP_TAC[];
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`f:(num->num)->L`; `c:num->(num->num)->L`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
      `M:X group#(R->X->X)`; `SUC n`; `(J:num->((num->num)->L)->bool) n`;
      `(N:num->Y group#(((num->num)->L)->Y->Y)) n`;
      `(ph:num->((num->num)->L)->(num->num)->L) n`;
      `(ps:num->((num->num)->L)->R) n`; `(pr:num->Y->X->bool) n`; `dk:num`;
      `(b:num->num->Y) n`; `(prl:num->Y->X) n`;
      `(crd:num->Y->num->(num->num)->L) n`; `f:(num->num)->L`;
      `c:num->(num->num)->L`]
     PATCHING_LEVEL_QUOTIENT_LIFTS_SMUL) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NOT_SUC];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!t. FINITE(ring_carrier(quotient_ring l (ideal_pow l (m:L->bool) t)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FINITE_QUOTIENT_RING_IDEAL_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. module_ideal_pow (powser_ring l {i:num | i < r})
          (FST(M:X group#(R->X->X)),
           \f. SND M ((ps:num->((num->num)->L)->R) 0 f))
          {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
               q monomial_1 IN m}
          (CARD(ring_carrier(quotient_ring l (ideal_pow l m t))) EXP dk)
        SUBSET module_ideal_pow l (FST M,\a. SND M ((hR:L->R) a)) m t`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
      `M:X group#(R->X->X)`; `(ps:num->((num->num)->L)->R) 0`; `dk:num`;
      `e:num->X`;
      `{q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
            q monomial_1 IN (m:L->bool)}`; `t:num`]
     PATCHING_M_BOUND_SPANNING) THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  ABBREV_TAC
   `mB = {q | q IN ring_carrier (B:((num->num)->L) ring) /\
              q monomial_1 IN (m:L->bool)}` THEN
  SUBGOAL_THEN `ring_ideal (B:((num->num)->L) ring) mB` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:X group#(R->X->X)))
        ==> !j. j < dk ==> (oc:X->num->L) x j IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < dk}` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < dk /\ j < dk
          ==> ?z. z IN ring_carrier l /\
                  !k. ring_sub l z
                        ((oc:X->num->L) ((prl:num->Y->X) ((u:num->num) k)
                                         ((b:num->num->Y) (u k) i)) j)
                      IN ideal_pow l m k`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `m:L->bool`] ADICALLY_COMPLETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `SUC n`] o check (fun th ->
      try let vs,bod = strip_forall(concl th) in
          length vs = 2 && is_imp bod &&
          (let a = lhand bod in is_comb a &&
             fst(dest_const(fst(strip_comb a))) = "<=") &&
          can (find_term (fun t -> try fst(dest_var t) = "oc"
                                   with Failure _ -> false)) bod
      with Failure _ -> false)) THEN
    REWRITE_TAC[ARITH_RULE `n <= SUC n`] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_pow l (m:L->bool) n`]
      RING_SUB_IDEAL_EQUIV) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `W:num->num->L` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
SUBGOAL_THEN
   `!t a a'. a IN group_carrier(FST(free_module l {i:num | i < dk})) /\
             a' IN group_carrier(FST(free_module l {i:num | i < dk})) /\
             (!j. j < dk ==> ring_sub l (a j) (a' j) IN ideal_pow l m t)
             ==> group_div (FST(M:X group#(R->X->X)))
                   (group_sum (FST M) {i:num | i < dk}
                     (\i. SND M ((hR:L->R)(a i)) ((e:num->X) i)))
                   (group_sum (FST M) {i:num | i < dk}
                     (\i. SND M (hR(a' i)) (e i))) IN
                 module_ideal_pow l (FST M,\a. SND M (hR a)) m t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `free_module (l:L ring) {i:num | i < dk}`;
      `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`; TH0]
     MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun x -> try fst(dest_const x) = "module_isomorphism"
                                 with Failure _ -> false)) (concl th) &&
        can (find_term ((=) `e:num->X`)) (concl th))) THEN
      SIMP_TAC[module_isomorphism; MODULE_ISOMORPHISM_GEN];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[FST] THEN
    DISCH_THEN(MP_TAC o SPECL [`a:num->L`; `a':num->L`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[FREE_MODULE_INV_DIV] THEN
    MP_TAC(ISPECL
     [`l:L ring`; `FST(M:X group#(R->X->X))`;
      `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
      `m:L->bool`; `t:num`; `{i:num | i < dk}`;
      `RESTRICTION {i:num | i < dk} (\i. ring_sub l ((a:num->L) i) (a' i))`;
      `e:num->X`]
     MODULE_IDEAL_POW_GROUP_SUM) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN
    MATCH_MP_TAC(MESON[] `(x:X) = y ==> x IN s ==> y IN s`) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
SUBGOAL_THEN
   `?w. (!i. i < dk ==> w i IN group_carrier(FST(M:X group#(R->X->X)))) /\
        (!t i. i < dk
               ==> group_div (FST M) (w i)
                     ((prl:num->Y->X) ((u:num->num) t)
                        ((b:num->num->Y) (u t) i))
                   IN module_ideal_pow l (FST M,\a. SND M ((hR:L->R) a)) m t)`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `\i. group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
            (\j. SND M ((hR:L->R)
                        (RESTRICTION {i:num | i < dk} ((W:num->num->L) i) j))
                   ((e:num->X) j))` THEN
    REWRITE_TAC[GROUP_SUM] THEN MAP_EVERY X_GEN_TAC [`t:num`; `p:num`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `(prl:num->Y->X) ((u:num->num) t) ((b:num->num->Y) (u t) p) IN
      group_carrier(FST(M:X group#(R->X->X)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(prl:num->Y->X) ((u:num->num) t) ((b:num->num->Y) (u t) p) =
      group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
        (\j. SND M ((hR:L->R) ((oc:X->num->L) (prl (u t) (b (u t) p)) j))
               (e j))`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
     [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      try let vs,bod = strip_forall(concl th) in
          length vs = 3 && is_imp bod with Failure _ -> false)) THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM];
    ALL_TAC] THEN
SUBGOAL_THEN
   `module_isomorphism l
      (free_module l {i:num | i < dk},
       (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a)))
      (\a. group_sum (FST M) {i:num | i < dk}
             (\i. SND M (hR(a i)) ((w:num->X) i)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!n. n <= SUC((u:num->num) n)` ASSUME_TAC THENL
     [ASM_SMT_TAC[ARITH_RULE `n <= m ==> n <= SUC m`]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`; `FST(M:X group#(R->X->X))`;
      `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`; `dk:num`;
      `\n i. (prl:num->Y->X) ((u:num->num) n) ((b:num->num->Y) (u n) i)`;
      `w:num->X`; `\n. SUC((u:num->num) n)`]
     MODULE_ISOMORPHISM_FREE_MODULE_LIMIT_MOD) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
SUBGOAL_THEN
   `ring_homomorphism(B,R) (\f. (hR:L->R) ((f:(num->num)->L) monomial_1))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\f. (hR:L->R) ((f:(num->num)->L) monomial_1)) =
                  hR o (\p. p monomial_1)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_homomorphism (B:((num->num)->L) ring)
      (free_module B {i:num | i < dk},
       (FST(M:X group#(R->X->X)),\f. SND M ((hR:L->R) (f monomial_1))))
      (\c. group_sum (FST M) {i:num | i < dk}
             (\i. SND M (hR((c i) monomial_1)) ((w:num->X) i)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:((num->num)->L) ring`; `{i:num | i < dk}`;
                   `FST(M:X group#(R->X->X))`;
                   `\f:(num->num)->L. SND (M:X group#(R->X->X))
                    ((hR:L->R) (f monomial_1))`;
                   `w:num->X`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                   `\f. (hR:L->R) ((f:(num->num)->L) monomial_1)`;
                   `FST(M:X group#(R->X->X))`; `SND(M:X group#(R->X->X))`]
      MODULE_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  EXISTS_TAC
   `\c:num->(num->num)->L.
      group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
        (\i. SND M ((hR:L->R)((c i) monomial_1)) ((w:num->X) i))` THEN
  REWRITE_TAC[] THEN
SUBGOAL_THEN
   `!c. c IN group_carrier(FST(free_module B {i:num | i < dk}))
        ==> RESTRICTION {i:num | i < dk}
              (\i. ((c:num->(num->num)->L) i) monomial_1) IN
            group_carrier(FST(free_module l {i:num | i < dk})) /\
            group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
              (\i. SND M ((hR:L->R)((c i) monomial_1)) ((w:num->X) i)) =
            group_sum (FST M) {i:num | i < dk}
              (\i. SND M (hR(RESTRICTION {i:num | i < dk}
                               (\i. (c i) monomial_1) i)) (w i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:num->(num->num)->L` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC CTIN THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [EXPAND_TAC "B" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
        MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
        EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
      MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST] o
    check (fun th -> not(is_forall(concl th)) &&
      can (find_term (fun x -> try fst(dest_const x) = "module_isomorphism"
                               with Failure _ -> false)) (concl th) &&
      can (find_term ((=) `w:num->X`)) (concl th))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[group_epimorphism] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o
        MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
        check (fun th ->
          try fst(dest_const(fst(strip_comb(concl th)))) =
            "module_homomorphism" &&
              can (find_term ((=) `B:((num->num)->L) ring`)) (concl th)
          with Failure _ -> false)) THEN
      REWRITE_TAC[FST];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GROUP_SUM]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `?a. a IN group_carrier(FST(free_module l {i:num | i < dk})) /\
          x = group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
                (\i. SND M ((hR:L->R)(a i)) ((w:num->X) i))`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try let l,r = dest_eq(concl th) in
            fst(dest_const(fst(strip_comb l))) = "IMAGE" &&
            can (find_term ((=) `w:num->X`)) l
        with Failure _ -> false)) THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION {i:num | i < dk}
                  (\i. poly_const l ((a:num->L) i):(num->num)->L)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      SIMP_TAC[RESTRICTION; poly_const];
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "B" THEN
      REWRITE_TAC[POWSER_CONST] THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]];
MAP_EVERY X_GEN_TAC [`f:(num->num)->L`; `c:num->(num->num)->L`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN group_carrier(FST(M:X group#(R->X->X))) /\
          y IN group_carrier(FST M) /\
          (!t. group_div (FST M) x y IN
               module_ideal_pow l (FST M,\a. SND M ((hR:L->R) a)) m t)
          ==> x = y`
  MATCH_MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`FST(M:X group#(R->X->X))`; `x:X`; `y:X`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                   `m:L->bool`; `group_div (FST(M:X group#(R->X->X))) x y`]
      KRULL_INTERSECTION_LOCAL) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; FST] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) {i:num | i < dk}`;
                   `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`; THW2]
      FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
                 FINITE_NUMSEG_LT; MODULE_EPIMORPHISM_GEN; FST];
    ALL_TAC] THEN
CONJ_TAC THENL [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN `(ps':((num->num)->L)->R) f IN ring_carrier R` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `B:((num->num)->L) ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
      (\i. SND M ((hR:L->R)
             (RESTRICTION {i:num | i < dk}
               ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
                  f c) i monomial_1)) ((w:num->X) i)) =
    group_sum (FST M) {i:num | i < dk}
      (\i. SND M (hR (A f c i monomial_1)) (w i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  X_GEN_TAC `t:num` THEN
  ABBREV_TAC
   `K' = t + CARD(ring_carrier(quotient_ring l (ideal_pow l (m:L->bool) t)))
             EXP dk` THEN
SUBGOAL_THEN
   `module_ideal_pow l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a)) m t
    subgroup_of FST M`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`;
                   `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                   `m:L->bool`; `t:num`] SUBMODULE_MODULE_IDEAL_POW) THEN
    ASM_REWRITE_TAC[submodule] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `t <= K' /\
    CARD(ring_carrier(quotient_ring l (ideal_pow l (m:L->bool) t)))
      EXP dk <= K'`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "K'" THEN ARITH_TAC; ALL_TAC] THEN
SGT_TAC X1T THEN REWRITE_TAC[GROUP_SUM] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
SUBGOAL_THEN
   `(!q. q IN ring_carrier B ==> (q:(num->num)->L) monomial_1 IN
     ring_carrier l) /\
    (!q q' K. q IN ring_carrier B /\ q' IN ring_carrier B /\
              ring_sub B q q' IN ideal_pow (B:((num->num)->L) ring) mB K
              ==> ring_sub l (q monomial_1) (q' monomial_1) IN ideal_pow l m K)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_homomorphism(B,l) (\p:(num->num)->L. p monomial_1)`
    ASSUME_TAC THENL
     [EXPAND_TAC "B" THEN REWRITE_TAC[RING_HOMOMORPHISM_POWSER_CONSTANT_TERM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`; `l:L ring`;
                     `\p:(num->num)->L. p monomial_1`; `q:(num->num)->L`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM((fun th ->
      MP_TAC(BETA_RULE(SPECL [`q:(num->num)->L`; `q':(num->num)->L`]
        (MATCH_MP RING_HOMOMORPHISM_SUB th)))) o
        check (fun th -> can (find_term ((=) `monomial_1:num->num`))
               (concl th) &&
                         fst(dest_const(fst(strip_comb(concl th)))) =
                         "ring_homomorphism")) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `l:L ring`;
                   `\p:(num->num)->L. p monomial_1`; `mB:((num->num)->L)->bool`;
                   `m:L->bool`; `K:num`]
                     IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [EXPAND_TAC "mB" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!n. module (B:((num->num)->L) ring)
          ((N:num->Y group#(((num->num)->L)->Y->Y)) n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `n:num` o LEV_CHK) THEN
    EXPAND_TAC "B" THEN SIMP_TAC[patching_level];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n f x. f IN ring_carrier B /\
            x IN group_carrier(FST((N:num->Y group#(((num->num)->L)->Y->Y)) n))
            ==> SND (N n) f x IN group_carrier(FST(N n))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `FST((N:num->Y group#(((num->num)->L)->Y->Y)) n)`;
                   `SND((N:num->Y group#(((num->num)->L)->Y->Y)) n)`]
      MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x i. x IN group_carrier(FST((N:num->Y group#(((num->num)->L)->Y->Y))
                                   n)) /\
            i < dk
            ==> (crd:num->Y->num->(num->num)->L) n x i IN ring_carrier B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < dk}` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `FST(M:X group#(R->X->X))`;
                   `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
                   `m:L->bool`; `t:num`; `{i:num | i < dk}`;
                   `\i. ((A:((num->num)->L)->(num->(num->num)->L)->
                            num->(num->num)->L)
                           f c i) monomial_1`;
                   mk_abs(`i:num`, mk_comb(CRDI, `monomial_1:num->num`));
                   `w:num->X`] MODULE_IDEAL_POW_GROUP_SUM_DIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
      (mk_comb(mk_comb(`(IN):((num->num)->L)->(((num->num)->L)->bool)->bool`,
                   CRDI), `ring_carrier(B:((num->num)->L) ring)`))
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        try let vs,bod = strip_forall(concl th) in
            length vs = 3 && is_imp bod &&
            can (find_term (fun t -> try fst(dest_var t) = "crd"
                                     with Failure _ -> false)) (rand bod)
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[GROUP_SUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC(SET_RULE `!s t x:L. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_pow l (m:L->bool) K'` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ASSUME H2) THEN ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]];
    ALL_TAC] THEN
SGT_TAC X2T THEN REWRITE_TAC[GROUP_SUM] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:L ring`; `FST(M:X group#(R->X->X))`;
                   `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
                   `{i:num | i < dk}`; SMT;
                   `\i. (prl:num->Y->X) ((u:num->num) K')
                    ((b:num->num->Y) (u K') i)`;
                   `w:num->X`;
                   mk_abs(`i:num`, mk_comb(CRDI, `monomial_1:num->num`))]
      SUBMODULE_GROUP_SUM_SMUL_DIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC(SET_RULE `!s t x:X. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `module_ideal_pow l (FST(M:X group#(R->X->X)),
                                      \a. SND M ((hR:L->R) a)) m K'` THEN
      ASM_SIMP_TAC[MODULE_IDEAL_POW_ANTIMONO];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        try let vs,bod = strip_forall(concl th) in
            length vs = 1 && is_imp bod &&
            can (find_term ((=) `monomial_1:num->num`)) (rand bod) &&
            not(can (find_term ((=) `w:num->X`)) bod)
        with Failure _ -> false)) THEN
      REWRITE_TAC[ETA_AX] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        try let vs,bod = strip_forall(concl th) in
            length vs = 3 && is_imp bod &&
            can (find_term (fun t -> try fst(dest_var t) = "crd"
                                     with Failure _ -> false)) (rand bod)
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[GROUP_SUM]];
    ALL_TAC] THEN
SGT_TAC (rand EQ2) THEN REWRITE_TAC[GROUP_SUM] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(ps:num->((num->num)->L)->R) ((u:num->num) K') f IN ring_carrier R`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `B:((num->num)->L) ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[GROUP_SUM];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t x:X. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `module_ideal_pow l (FST(M:X group#(R->X->X)),
                                    \a. SND M ((hR:L->R) a)) m
                  (SUC((u:num->num) K'))` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(u:num->num) K'` o check (fun th ->
        try let v,bod = dest_forall(concl th) in
            is_conj bod &&
            can (find_term (fun t -> try fst(dest_const t) = "ring_epimorphism"
                                     with Failure _ -> false)) bod
        with Failure _ -> false)) THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MODULE_IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[LE_TRANS; ARITH_RULE `n <= m ==> n <= SUC m`]];
    ALL_TAC] THEN
SGT_TAC X3T THEN
  SUBGOAL_THEN
   `(ps:num->((num->num)->L)->R) ((u:num->num) K') f IN ring_carrier R`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `B:((num->num)->L) ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                 `SND(M:X group#(R->X->X))`] MODULE_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_SUM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SUB_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_SUM]) THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                   `(ps:num->((num->num)->L)->R) 0`; `mB:((num->num)->L)->bool`]
      RING_EPIMORPHISM_ADIC_IMAGE) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_sub R ((ps:num->((num->num)->L)->R) ((u:num->num) K') f)
        ((ps':((num->num)->L)->R) f) IN
      IMAGE ((ps:num->((num->num)->L)->R) 0)
            (ideal_pow (B:((num->num)->L) ring) mB K')`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:R ring`;
                     `ideal_pow R (IMAGE
                                   ((ps:num->((num->num)->L)->R) 0) mB) K'`]
        RING_SUB_IDEAL_EQUIV) THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:(num->num)->L`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))] THEN
    SUBGOAL_THEN
     `module (B:((num->num)->L) ring)
        (FST(M:X group#(R->X->X)),
         \f. SND M ((ps:num->((num->num)->L)->R) 0 f))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
      REWRITE_TAC[ETA_AX; PAIR] THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o SPEC `t:num` o
      check (fun th -> try let v,bod = dest_forall(concl th) in
                           fst(dest_const(fst(strip_comb bod))) = "SUBSET" &&
                           can (find_term (fun x -> try
                                           fst(dest_const x) = "CARD"
                                                    with Failure _ -> false))
                                                      bod
                       with Failure _ -> false)) THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `(FST(M:X group#(R->X->X)),
                     \f. SND M ((ps:num->((num->num)->L)->R) 0 f))`;
                   `mB:((num->num)->L)->bool`;
                   `CARD(ring_carrier(quotient_ring l
                                      (ideal_pow l (m:L->bool) t)))
                    EXP dk`; `K':num`] MODULE_IDEAL_POW_ANTIMONO) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `(FST(M:X group#(R->X->X)),
                     \f. SND M ((ps:num->((num->num)->L)->R) 0 f))`;
                   `mB:((num->num)->L)->bool`; `K':num`; `g:(num->num)->L`;
                   YT] MODULE_IDEAL_POW_INC) THEN
    ASM_REWRITE_TAC[FST; GROUP_SUM];
    MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SMUL_DIV) THEN
    ASM_REWRITE_TAC[PAIR] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_SUM]) THEN
    SUBGOAL_THEN
     `group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
        (\i. SND M ((hR:L->R)
               (RESTRICTION {i:num | i < dk}
                  (\i. (c:num->(num->num)->L) i monomial_1) i))
                    ((w:num->X) i)) =
      group_sum (FST M) {i:num | i < dk}
        (\i. SND M (hR (c i monomial_1)) (w i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
    MATCH_MP_TAC MODULE_IDEAL_POW_RESTRICT_SCALARS_SMUL THEN
    EXISTS_TAC `R:R ring` THEN ASM_REWRITE_TAC[PAIR] THEN
    MP_TAC(ISPECL [`l:L ring`; `FST(M:X group#(R->X->X))`;
                   `\a. SND (M:X group#(R->X->X)) ((hR:L->R) a)`;
                   `{i:num | i < dk}`; SMT; `w:num->X`;
                   `\i. (prl:num->Y->X) ((u:num->num) K')
                    ((b:num->num->Y) (u K') i)`;
                   `\i. (c:num->(num->num)->L) i monomial_1`]
      SUBMODULE_GROUP_SUM_SMUL_DIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[SUBMODULE_MODULE_IDEAL_POW; ETA_AX] THEN
    CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `group_div (FST(M:X group#(R->X->X)))
          ((prl:num->Y->X) ((u:num->num) K') ((b:num->num->Y) (u K') i))
          ((w:num->X) i) =
        group_inv (FST M) (group_div (FST M) (w i) (prl (u K') (b (u K') i)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(GROUP_RULE
         `!G x y:X. x IN group_carrier G /\ y IN group_carrier G
                    ==> group_div G y x = group_inv G (group_div G x y)`) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC IN_SUBGROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE `!s t x:X. x IN s /\ s SUBSET t ==> x IN t`) THEN
      EXISTS_TAC `module_ideal_pow l (FST(M:X group#(R->X->X)),
                                      \a. SND M ((hR:L->R) a)) m K'` THEN
      ASM_SIMP_TAC[MODULE_IDEAL_POW_ANTIMONO];
      MATCH_MP_TAC(ASSUME H1) THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM]]];
X_GEN_TAC `c:num->(num->num)->L` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME
    `(c:num->(num->num)->L) IN
     group_carrier(FST(free_module (B:((num->num)->L) ring)
                       {i:num | i < dk}))`) o
    check (fun th ->
    try let vs,bod = strip_forall(concl th) in
        length vs = 1 && is_imp bod &&
        can (find_term (fun t -> try fst(dest_const t) = "RESTRICTION"
                                 with Failure _ -> false)) (rand bod) &&
        can (find_term ((=) `w:num->X`)) bod
    with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_OF_ID o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "group_homomorphism" &&
        can (find_term ((=) `w:num->X`)) (concl th)
    with Failure _ -> false)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION {i:num | i < dk} (\i. (c:num->(num->num)->L) i monomial_1) =
      group_id(FST(free_module (l:L ring) {i:num | i < dk}))`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(AP_THM th `i:num`)) THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
    DISCH_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FREE_MODULE_OPERATIONS] THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SMT_TAC[]]]);;

let PATCHING_DATUM_LEVEL_BOT_FIN = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X)) dk (e:num->X)
    (J:num->((num->num)->L)->bool)
    (N:num->Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->num->Y).
        local_ring l /\ noetherian_ring l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        module R M /\ ring_homomorphism(l,R) hR /\
        (!i. i < dk ==> e i IN group_carrier(FST M)) /\
        module_isomorphism l
          (free_module l {i:num | i < dk},(FST M,\a. SND M (hR a)))
          (\a. group_sum (FST M) {i:num | i < dk}
                 (\i. SND M (hR(a i)) (e i))) /\
        (!n. ring_ideal (powser_ring l {i:num | i < r}) (J n)) /\
        (!n. J n SUBSET
             ideal_pow (powser_ring l {i:num | i < r})
               {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                    q monomial_1 IN m} n) /\
        (!n q. q IN J n ==> q monomial_1 IN ideal_pow l m (SUC n)) /\
        (!n. patching_level l r (R,hR)
               (quotient_module M
                  (module_ideal_pow l (FST M,\a. SND M (hR a)) m (SUC n)))
               (J n) (N n,ph n,ps n,pr n,d n,b n))
        ==> ?(N':(num->(num->num)->L) group#
                 (((num->num)->L)->(num->(num->num)->L)->(num->(num->num)->L)))
              ph' ps' pr' d' (b':num->num->(num->num)->L).
              patching_level l r (R,hR) M
                {ring_0(powser_ring l {i:num | i < r})}
                (N',ph',ps',pr',d',b')`,
  let LEVF = check (fun th ->
    can (find_term (fun t -> try fst(dest_const t) = "patching_level"
                             with Failure _ -> false)) (concl th) &&
    is_forall(concl th)) in
  let NP = `(FST(free_module (B:((num->num)->L) ring) {i:num | i < dk}),
             \f c. RESTRICTION {i:num | i < dk}
                     ((A:((num->num)->L)->(num->(num->num)->L)->
                         num->(num->num)->L)
                        f c))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal l (m:L->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 l = ring_0 (l:L ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_IMP_NONTRIVIAL_RING; TRIVIAL_RING_10]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (J:num->((num->num)->L)->bool) n SUBSET
        ring_carrier(powser_ring l {i:num | i < r})`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `module l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN EXISTS_TAC `R:R ring` THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module l
      (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a)) /\
    IMAGE (\a. group_sum (FST M) {i:num | i < dk}
                 (\i. SND M (hR(a i)) ((e:num->X) i)))
          (group_carrier(FST(free_module l {i:num | i < dk}))) =
    group_carrier(FST M)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM; FST] o
      check (fun th -> not(is_forall(concl th)) &&
        can (find_term (fun x -> try fst(dest_const x) = "module_isomorphism"
                                 with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `free_module (l:L ring) {i:num | i < dk}`;
                   `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                   `\a. group_sum (FST(M:X group#(R->X->X))) {i:num | i < dk}
                          (\i. SND M ((hR:L->R)(a i)) ((e:num->X) i))`]
      FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MODULE_FREE_MODULE; FINITELY_GENERATED_FREE_MODULE;
                 FINITE_NUMSEG_LT; MODULE_EPIMORPHISM_GEN; FST];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (d:num->num) n = dk` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
      `M:X group#(R->X->X)`; `SUC n`; `(J:num->((num->num)->L)->bool) n`;
      `(N:num->Y group#(((num->num)->L)->Y->Y)) n`;
      `(ph:num->((num->num)->L)->(num->num)->L) n`;
      `(ps:num->((num->num)->L)->R) n`; `(pr:num->Y->X->bool) n`;
      `(d:num->num) n`; `(b:num->num->Y) n`; `dk:num`; `e:num->X`]
     PATCHING_LEVEL_RANK_MOD) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NOT_SUC]; SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o LEVF) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
SUBGOAL_THEN
   `!n x. x IN group_carrier(FST((N:num->Y group#(((num->num)->L)->Y->Y)) n))
          ==> ?c. c IN group_carrier(FST(free_module
                     (powser_ring (l:L ring) {i:num | i < r})
                       {i:num | i < dk})) /\
                  group_sum (FST(N n)) {i:num | i < dk}
                    (\i. SND (N n) ((ph:num->((num->num)->L)->(num->num)->L) n
                                      (c i)) ((b:num->num->Y) n i)) = x`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `n:num` o LEVF) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
               MATCH_MP PATCHING_LEVEL_TWISTED_EPIMORPHISM) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:Y`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `crd:num->Y->num->(num->num)->L` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:X group#(R->X->X)))
        ==> ?a. a IN group_carrier(FST(free_module (l:L ring)
                                       {i:num | i < dk})) /\
                group_sum (FST M) {i:num | i < dk}
                  (\i. SND M ((hR:L->R)(a i)) ((e:num->X) i)) = x`
  MP_TAC THENL
   [X_GEN_TAC `x:X` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" &&
          can (find_term ((=) `e:num->X`)) (concl th)
      with Failure _ -> false)) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:X`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `oc:X->num->L` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  ABBREV_TAC `prl = \n x:Y. @y:X. y IN (pr:num->Y->X->bool) n x` THEN
  SUBGOAL_THEN
   `!n x. x IN group_carrier(FST((N:num->Y group#(((num->num)->L)->Y->Y)) n))
          ==> (prl:num->Y->X) n x IN (pr:num->Y->X->bool) n x`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `x:Y`] THEN DISCH_TAC THEN
    EXPAND_TAC "prl" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [patching_level] o
      SPEC `n:num` o LEVF) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o CONJUNCT1 o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] o
      MATCH_MP GROUP_EPIMORPHISM_IMP_HOMOMORPHISM o check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) = "group_epimorphism"
        with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[QUOTIENT_MODULE_ALT; FST] THEN
    SUBGOAL_THEN
     `module_ideal_pow l (FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))
        (m:L->bool) (SUC n) subgroup_of FST M`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`;
                     `(FST(M:X group#(R->X->X)),\a. SND M ((hR:L->R) a))`;
                     `m:L->bool`; `SUC n`] SUBMODULE_MODULE_IDEAL_POW) THEN
      ASM_SIMP_TAC[submodule];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`FST(M:X group#(R->X->X))`;
      `module_ideal_pow l (FST(M:X group#(R->X->X)),
                           \a. SND M ((hR:L->R) a)) (m:L->bool) (SUC n)`]
      (CONJUNCT1 QUOTIENT_GROUP)) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                     `SND(M:X group#(R->X->X))`] MODULE_IMP_ABELIAN_GROUP) THEN
      ASM_SIMP_TAC[PAIR; ABELIAN_GROUP_NORMAL_SUBGROUP];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:X` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:X` THEN ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n i. i < dk
          ==> (prl:num->Y->X) n ((b:num->num->Y) n i) IN
              group_carrier(FST(M:X group#(R->X->X)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
      `M:X group#(R->X->X)`; `SUC n`; `(J:num->((num->num)->L)->bool) n`;
      `(N:num->Y group#(((num->num)->L)->Y->Y)) n`;
      `(ph:num->((num->num)->L)->(num->num)->L) n`;
      `(ps:num->((num->num)->L)->R) n`; `(pr:num->Y->X->bool) n`; `dk:num`;
      `(b:num->num->Y) n`; `(prl:num->Y->X) n`]
     PATCHING_LEVEL_QUOTIENT_LIFTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NOT_SUC]; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
    `\n. quotient_module (M:X group#(R->X->X))
           (module_ideal_pow l (FST M,\a. SND M ((hR:L->R) a))
              (m:L->bool) (SUC n))`;
    `J:num->((num->num)->L)->bool`;
    `N:num->Y group#(((num->num)->L)->Y->Y)`;
    `ph:num->((num->num)->L)->(num->num)->L`; `ps:num->((num->num)->L)->R`;
    `pr:num->Y->X->bool`; `dk:num`; `b:num->num->Y`;
    `crd:num->Y->num->(num->num)->L`;
    `\n i. (oc:X->num->L) ((prl:num->Y->X) n ((b:num->num->Y) n i))`]
   PATCHING_LEVELS_COMPATIBLE_SUBSEQUENCE_GEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
    `\n. quotient_module (M:X group#(R->X->X))
           (module_ideal_pow l (FST M,\a. SND M ((hR:L->R) a))
              (m:L->bool) (SUC n))`;
    `J:num->((num->num)->L)->bool`;
    `N:num->Y group#(((num->num)->L)->Y->Y)`;
    `ph:num->((num->num)->L)->(num->num)->L`; `ps:num->((num->num)->L)->R`;
    `pr:num->Y->X->bool`; `dk:num`; `b:num->num->Y`;
    `crd:num->Y->num->(num->num)->L`; `u:num->num`]
   PATCHING_LEVELS_LIMIT_ACTION_GEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph':((num->num)->L)->(num->num)->L`
    (X_CHOOSE_THEN `A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L`
      STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
    `\n. quotient_module (M:X group#(R->X->X))
           (module_ideal_pow l (FST M,\a. SND M ((hR:L->R) a))
              (m:L->bool) (SUC n))`;
    `J:num->((num->num)->L)->bool`;
    `N:num->Y group#(((num->num)->L)->Y->Y)`;
    `ph:num->((num->num)->L)->(num->num)->L`; `ps:num->((num->num)->L)->R`;
    `pr:num->Y->X->bool`; `dk:num`; `b:num->num->Y`; `u:num->num`;
    `ph':((num->num)->L)->(num->num)->L`]
   PATCHING_LEVELS_LIMIT_RING_GEN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ps':((num->num)->L)->R` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`l:L ring`; `m:L->bool`; `r:num`; `R:R ring`; `hR:L->R`;
    `M:X group#(R->X->X)`; `J:num->((num->num)->L)->bool`;
    `N:num->Y group#(((num->num)->L)->Y->Y)`;
    `ph:num->((num->num)->L)->(num->num)->L`; `ps:num->((num->num)->L)->R`;
    `pr:num->Y->X->bool`; `dk:num`; `b:num->num->Y`; `prl:num->Y->X`;
    `crd:num->Y->num->(num->num)->L`; `e:num->X`; `oc:X->num->L`;
    `u:num->num`;
    `A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L`;
    `ps':((num->num)->L)->R`]
   PATCHING_LEVELS_LIMIT_MODULE_FIN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pr':(num->(num->num)->L)->X` STRIP_ASSUME_TAC) THEN
MAP_EVERY EXISTS_TAC
   [`(FST(free_module (powser_ring (l:L ring) {i:num | i < r})
          {i:num | i < dk}),
      \f c. RESTRICTION {i:num | i < dk}
              ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
                 f c))`;
    `ph':((num->num)->L)->(num->num)->L`; `ps':((num->num)->L)->R`;
    `pr':(num->(num->num)->L)->X`; `dk:num`;
    `free_module_basis (powser_ring (l:L ring) {i:num | i < r})
     {i:num | i < dk}`] THEN
  REWRITE_TAC[patching_level] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
SUBGOAL_THEN
   `!c. (!i. i < dk ==> (c:num->(num->num)->L) i IN ring_carrier B)
        ==> group_sum (FST(free_module B {i:num | i < dk})) {i:num | i < dk}
              (\i. RESTRICTION {i:num | i < dk}
                     ((A:((num->num)->L)->(num->(num->num)->L)->
                         num->(num->num)->L)
                        ((ph':((num->num)->L)->(num->num)->L) (c i))
                        (free_module_basis B {i:num | i < dk} i))) =
            RESTRICTION {i:num | i < dk} c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `group_sum (FST(free_module (B:((num->num)->L) ring) {i:num | i < dk}))
        {i:num | i < dk}
        (\i. SND(free_module B {i:num | i < dk})
               ((c:num->(num->num)->L) i)
               (free_module_basis B {i:num | i < dk} i))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        try let vs,bod = strip_forall(concl th) in
            length vs = 2 && is_imp bod && is_eq(rand bod) &&
            can (find_term ((=)
                            `ph':((num->num)->L)->(num->num)->L`)) (rand bod)
        with Failure _ -> false)) THEN
      ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
      MATCH_MP_TAC FREE_MODULE_GROUP_SUM_BASIS THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->(num->num)->L` THEN DISCH_TAC THEN
  ABBREV_TAC
   `I0 = ideal_generated (B:((num->num)->L) ring)
          {(ph':((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) |
           i < r}` THEN
  SUBGOAL_THEN `ring_ideal (B:((num->num)->L) ring) I0` ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < r ==> poly_var (l:L ring) i IN ring_carrier B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN
    ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN I0 ==> (ps':((num->num)->L)->R) a = ring_0 R`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `!s t (f:((num->num)->L)->R) z.
         s SUBSET {a | a IN t /\ f a = z} ==> !a. a IN s ==> f a = z`) THEN
    EXISTS_TAC `ring_carrier(B:((num->num)->L) ring)` THEN
    EXPAND_TAC "I0" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `B:((num->num)->L) ring` THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`B:((num->num)->L) ring`; `R:R ring`;
                     `ps':((num->num)->L)->R`; `{ring_0(R:R ring)}`]
        RING_IDEAL_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM; RING_IDEAL_0; IN_SING]];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!a. a IN ring_carrier B /\ a monomial_1 = ring_0 (l:L ring)
        ==> (ph':((num->num)->L)->(num->num)->L) a IN I0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{a | a IN ring_carrier B /\ a monomial_1 = ring_0 (l:L ring)} =
      ideal_generated (B:((num->num)->L) ring)
        (IMAGE (poly_var l) {i:num | i < r})`
    (fun th -> REWRITE_TAC[REWRITE_RULE[EXTENSION; IN_ELIM_THM] th]) THENL
     [EXPAND_TAC "B" THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC POWSER_RING_IDEAL_GENERATED_VARS THEN
      REWRITE_TAC[FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `!s (P:((num->num)->L)->bool). s SUBSET {a | P a} ==> !a. a IN
      s ==> P a`) THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC
     `{a | a IN ring_carrier B /\
           (ph':((num->num)->L)->(num->num)->L) a IN I0}` THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                     `{(ph':((num->num)->L)->(num->num)->L)
                       (poly_var (l:L ring) j) |
                       j < r}`] IDEAL_GENERATED_SUBSET_CARRIER_SUBSET) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `B:((num->num)->L) ring` THEN ASM_SIMP_TAC[];
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC RING_IDEAL_HOMOMORPHIC_PREIMAGE THEN
      EXISTS_TAC `B:((num->num)->L) ring` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
SUBGOAL_THEN `!i. i < dk ==> (x:num->(num->num)->L) i IN ring_carrier B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `module (B:((num->num)->L) ring)
                (FST(free_module (B:((num->num)->L) ring) {i:num | i < dk}),
           \f c. RESTRICTION {i:num | i < dk}
                   ((A:((num->num)->L)->(num->(num->num)->L)->
                       num->(num->num)->L)
                      f c))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `!i. i < dk ==> (x:num->(num->num)->L) i monomial_1 = ring_0 (l:L ring)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:num->(num->num)->L` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `pr':(num->(num->num)->L)->X`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "group_id"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(x:num->(num->num)->L) =
      group_sum (FST(free_module B {i:num | i < dk})) {i:num | i < dk}
        (\i. RESTRICTION {i:num | i < dk}
               ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
                  ((ph':((num->num)->L)->(num->num)->L) (x i))
                  (free_module_basis B {i:num | i < dk} i)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[RESTRICTION_FIXPOINT] THEN
      UNDISCH_TAC
       `(x:num->(num->num)->L) IN
        group_carrier(FST(free_module B {i:num | i < dk}))` THEN
      REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
      MESON_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\y. y IN module_ideal_product (B:((num->num)->L) ring)
       (FST(free_module (B:((num->num)->L) ring) {i:num | i < dk}),
           \f c. RESTRICTION {i:num | i < dk}
                   ((A:((num->num)->L)->(num->(num->num)->L)->
                       num->(num->num)->L)
                      f c)) I0
                  (group_carrier(FST(free_module B {i:num | i < dk})))`;
      `FST(free_module (B:((num->num)->L) ring) {i:num | i < dk})`;
      `{i:num | i < dk}`;
      `\i. RESTRICTION {i:num | i < dk}
             ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
                ((ph':((num->num)->L)->(num->num)->L)
                 ((x:num->(num->num)->L) i))
                (free_module_basis B {i:num | i < dk} i))`]
     GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`; NP; `I0:((num->num)->L)->bool`;
                   `group_carrier(FST(free_module (B:((num->num)->L) ring)
                                       {i:num | i < dk}))`]
      SUBMODULE_MODULE_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[submodule] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ID; IN_SUBGROUP_MUL] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`B:((num->num)->L) ring`;
                   `FST(free_module (B:((num->num)->L) ring) {i:num | i < dk})`;
                   `\f c. RESTRICTION {i:num | i < dk}
                     ((A:((num->num)->L)->(num->(num->num)->L)->
                         num->(num->num)->L)
                        f c)`; `I0:((num->num)->L)->bool`;
                   `group_carrier(FST(free_module (B:((num->num)->L) ring)
                                       {i:num | i < dk}))`;
                   `(ph':((num->num)->L)->(num->num)->L)
                    ((x:num->(num->num)->L) i)`;
                   `free_module_basis (B:((num->num)->L) ring)
                    {i:num | i < dk} i`]
      MODULE_IDEAL_PRODUCT_INC) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
    ALL_TAC] THEN
SUBGOAL_THEN
   `module_ideal_product (B:((num->num)->L) ring)
      (FST(free_module (B:((num->num)->L) ring) {i:num | i < dk}),
       \f c. RESTRICTION {i:num | i < dk}
               ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
                  f c)) I0
      (group_carrier(FST(free_module B {i:num | i < dk}))) SUBSET
    {y | y IN group_carrier(FST(free_module B {i:num | i < dk})) /\
         (pr':(num->(num->num)->L)->X) y = group_id(FST(M:X group#(R->X->X)))}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:num->(num->num)->L`) THEN ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN
   `group_homomorphism(FST(free_module (B:((num->num)->L) ring)
                           {i:num | i < dk}),
                       FST(M:X group#(R->X->X))) (pr':(num->(num->num)->L)->X)`
  ASSUME_TAC THENL [ASM_SMT_TAC[group_epimorphism]; ALL_TAC] THEN
  REWRITE_TAC[module_ideal_product] THEN MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN
  CONJ_TAC THENL
   [REWRITE_TAC[submodule] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`FST(free_module (B:((num->num)->L) ring) {i:num | i < dk})`;
        `FST(M:X group#(R->X->X))`; `pr':(num->(num->num)->L)->X`]
        SUBGROUP_GROUP_KERNEL) THEN
      ASM_REWRITE_TAC[group_kernel];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:(num->num)->L`; `y:num->(num->num)->L`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`B:((num->num)->L) ring`;
        `FST(free_module (B:((num->num)->L) ring) {i:num | i < dk})`;
        `\f c. RESTRICTION {i:num | i < dk}
                 ((A:((num->num)->L)->(num->(num->num)->L)->num->(num->num)->L)
                    f c)`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
        [`a:(num->num)->L`; `y:num->(num->num)->L`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_SMUL_ID) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `B:((num->num)->L) ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC
    `z:num->(num->num)->L` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:(num->num)->L` (X_CHOOSE_THEN `y:num->(num->num)->L`
     STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:(num->num)->L) IN ring_carrier B` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                 `SND(M:X group#(R->X->X))`] MODULE_0_SMUL) THEN
  ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC
   `group_homomorphism(FST(free_module (B:((num->num)->L) ring)
                           {i:num | i < dk}),
                       FST(M:X group#(R->X->X)))
                         (pr':(num->(num->num)->L)->X)` THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[];
    SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE; IN_ELIM_THM];
    X_GEN_TAC `x:num->(num->num)->L` THEN DISCH_TAC THEN
    EXISTS_TAC `x:num->(num->num)->L` THEN
    SUBGOAL_THEN `!i. i < dk ==> (x:num->(num->num)->L) i IN ring_carrier B`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
      EXISTS_TAC `{i:num | i < dk}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[]] THEN
    UNDISCH_TAC
     `(x:num->(num->num)->L) IN
      group_carrier(FST(free_module B {i:num | i < dk}))` THEN
    REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM] THEN
    REWRITE_TAC[MESON[IN] `!s (f:num->(num->num)->L).
                             EXTENSIONAL s f <=> f IN EXTENSIONAL s`] THEN
    MESON_TAC[RESTRICTION_FIXPOINT];
    X_GEN_TAC `c:num->(num->num)->L` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[FREE_MODULE_OPERATIONS; IN_SING] THEN
    EQ_TAC THENL
     [DISCH_THEN(fun th -> X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MP_TAC(AP_THM th `i:num`)) THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM];
      DISCH_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SMT_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Levels at bot: N is free over B, M is free over R with ker ps = (ph X_i), *)
(* and a compatible surjection onto T is an isomorphism; the same for a      *)
(* datum and for a datum at finite levels, through its level at bot.         *)
(* ------------------------------------------------------------------------- *)

let PATCHING_LEVEL_BOT_TWISTED_ISOMORPHISM = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X))
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y).
        patching_level l r (R,hR) M {ring_0(powser_ring l {i:num | i < r})}
          (N,ph,ps,pr,d,b)
        ==> module (powser_ring l {i:num | i < r}) (FST N,\a. SND N (ph a)) /\
            module_isomorphism (powser_ring l {i:num | i < r})
              (free_module (powser_ring l {i:num | i < r}) {i:num | i < d},
               (FST N,\a. SND N (ph a)))
              (\c. group_sum (FST N) {i:num | i < d}
                     (\i. SND N (ph(c i)) (b i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[patching_level] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module (powser_ring l {i:num | i < r})
      (FST(N:Y group#(((num->num)->L)->Y->Y)),
       \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULE_RESTRICT_SCALARS THEN
    EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
    ASM_REWRITE_TAC[PAIR];
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `{i:num | i < d}`;
                   `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `\a. SND(N:Y group#(((num->num)->L)->Y->Y))
                          ((ph:((num->num)->L)->(num->num)->L) a)`;
                   `b:num->Y`] MODULE_HOMOMORPHISM_FREE_MODULE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o
             MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
  ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(num->num)->L` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION {i:num | i < d} (c:num->(num->num)->L)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      SIMP_TAC[RESTRICTION; IN_ELIM_THM];
      MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num->(num->num)->L`; `y:num->(num->num)->L`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_sum (FST N) {i:num | i < d}
      (\i. SND N ((ph:((num->num)->L)->(num->num)->L) (y i)) ((b:num->Y) i))
    IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] o
      check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                       "group_homomorphism")) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:num->(num->num)->L`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:num->(num->num)->L`; `y:num->(num->num)->L`] o
    MATCH_MP GROUP_HOMOMORPHISM_DIV o
    check (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                     "group_homomorphism")) THEN
  ASM_SIMP_TAC[GROUP_DIV_REFL] THEN
  REWRITE_TAC[FREE_MODULE_INV_DIV] THEN
  SUBGOAL_THEN
   `!i. i < d ==> (x:num->(num->num)->L) i IN
    ring_carrier(powser_ring l {i:num | i < r}) /\
                  (y:num->(num->num)->L) i IN
                    ring_carrier(powser_ring l {i:num | i < r})`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FREE_MODULE_COORDINATE THEN
    EXISTS_TAC `{i:num | i < d}` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION {i:num | i < d}
      (\i. ring_sub (powser_ring (l:L ring) {i:num | i < r})
             ((x:num->(num->num)->L) i) (y i))` o
   check (fun th -> is_forall(concl th) &&
     can (find_term (aconv `{ring_0 (powser_ring (l:L ring) {i:num | i < r})}`))
         (concl th))) THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_SUB; IN_SING] THEN
  DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o REWRITE_RULE[th])) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `(i:num) < d` THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `(x:num->(num->num)->L) IN
     group_carrier(FST(free_module (powser_ring l {i:num | i < r})
                       {i:num | i < d}))` THEN
  UNDISCH_TAC `(y:num->(num->num)->L) IN
     group_carrier(FST(free_module (powser_ring l {i:num | i < r})
                       {i:num | i < d}))` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let PATCHING_LEVEL_BOT_FREE = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X))
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y).
        PID l /\ local_ring l /\ ~field l /\
        module R M /\ ~(group_carrier(FST M) = {group_id(FST M)}) /\
        patching_level l r (R,hR) M {ring_0(powser_ring l {i:num | i < r})}
          (N,ph,ps,pr,d,b)
        ==> ~trivial_ring R /\
            ~(group_carrier(FST N) = {group_id(FST N)}) /\
            ?E. FINITE E /\ ~(E = {}) /\
                module_basis (powser_ring l {i:num | i < r}) N E`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    PATCHING_LEVEL_BOT_TWISTED_ISOMORPHISM) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[patching_level] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "patching_level" with Failure _ -> false)) THEN
  SUBGOAL_THEN `~trivial_ring (R:R ring)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC
     `~(group_carrier(FST(M:X group#(R->X->X))) = {group_id(FST M)})` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_SING] THEN X_GEN_TAC `x:X` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                     `SND(M:X group#(R->X->X))`] MODULE_1_SMUL) THEN
      MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                     `SND(M:X group#(R->X->X))`] MODULE_0_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[TRIVIAL_RING_10]) THEN
      ASM_SMT_TAC[];
      REWRITE_TAC[SING_SUBSET; GROUP_ID]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `~(group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y))) =
      {group_id(FST N)})`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `~(group_carrier(FST(M:X group#(R->X->X))) = {group_id(FST M)})` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) =
              "group_epimorphism" with Failure _ -> false)
      then GEN_REWRITE_TAC LAND_CONV [GSYM(CONJUNCT2(
             GEN_REWRITE_RULE I [group_epimorphism] th))]
      else NO_TAC) THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[group_epimorphism; group_homomorphism];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `?w:L. w IN ring_carrier l /\ maximal_ideal l (ideal_generated l {w})`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [local_ring]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `m:L->bool`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `m:L->bool` o CONJUNCT2 o
      GEN_REWRITE_RULE I [PID]) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL; principal_ideal] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:L ring`; `r:num`; `w:L`]
    POWSER_RING_DVR_REGULAR_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_weakly_regular (powser_ring l {i:num | i < r})
      (N:Y group#(((num->num)->L)->Y->Y))
      (MAP (ph:((num->num)->L)->(num->num)->L)
         (CONS (poly_const l w) (list_of_seq (poly_var (l:L ring)) r)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ALL (\a. a IN ring_carrier(powser_ring l {i:num | i < r}))
          (CONS (poly_const l w) (list_of_seq (poly_var (l:L ring)) r))`
    ASSUME_TAC THENL
     [REWRITE_TAC[ALL; ALL_LIST_OF_SEQ; POWSER_CONST; POWSER_VAR;
                  IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `{i:num | i < d}`;
                   `{ring_0(powser_ring (l:L ring) {i:num | i < r})}`;
                   `CONS (poly_const l w)
                    (list_of_seq (poly_var (l:L ring)) r)`]
      MODULE_WEAKLY_REGULAR_FROM_FREE_MODULE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_IDEAL_0] THEN
      UNDISCH_TAC `module_regular_sequence (powser_ring l {i:num | i < r})
        (ring_module (powser_ring l {i:num | i < r}))
        (CONS (poly_const l w) (list_of_seq (poly_var (l:L ring)) r))` THEN
      SIMP_TAC[module_regular_sequence; module_weakly_regular] THEN
      REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `FST(free_module (powser_ring (l:L ring) {i:num | i < r})
                          {i:num | i < d})`;
                   `SND(free_module (powser_ring (l:L ring) {i:num | i < r})
                          {i:num | i < d})`;
                   `group_carrier(FST(free_module
                      (powser_ring (l:L ring) {i:num | i < r})
                      {i:num | i < d}))`]
      MODULE_IDEAL_PRODUCT_ZERO) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE; SUBSET_REFL] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`powser_ring (l:L ring) {i:num | i < r}`;
      `free_module (powser_ring (l:L ring) {i:num | i < r}) {i:num | i < d}`;
      `(FST(N:Y group#(((num->num)->L)->Y->Y)),
        \a. SND N ((ph:((num->num)->L)->(num->num)->L) a))`;
      `\c. group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) {i:num | i < d}
             (\i. SND N ((ph:((num->num)->L)->(num->num)->L) (c i))
                        ((b:num->Y) i))`;
      `{group_id(FST(free_module (powser_ring (l:L ring) {i:num | i < r})
                       {i:num | i < d}))}`;
      `CONS (poly_const l w) (list_of_seq (poly_var (l:L ring)) r)`]
     MODULE_WEAKLY_REGULAR_FROM_ISOMORPHISM) THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; SING_SUBSET; GROUP_ID] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IMAGE_CLAUSES] THEN
    SUBGOAL_THEN
     `group_sum (FST N) {i:num | i < d}
        (\i. SND N ((ph:((num->num)->L)->(num->num)->L)
               (group_id(FST(free_module
                  (powser_ring (l:L ring) {i:num | i < r})
                  {i:num | i < d})) i))
             ((b:num->Y) i)) =
      group_id(FST(N:Y group#(((num->num)->L)->Y->Y)))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) =
                "module_isomorphism" with Failure _ -> false)
        then MP_TAC th else NO_TAC) THEN
      REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM;
                  group_homomorphism; FST] THEN
      SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`powser_ring (l:L ring) {i:num | i < r}`;
      `powser_ring (l:L ring) {i:num | i < r}`;
      `ph:((num->num)->L)->(num->num)->L`;
      `FST(N:Y group#(((num->num)->L)->Y->Y))`;
      `SND(N:Y group#(((num->num)->L)->Y->Y))`;
      `{group_id(FST(N:Y group#(((num->num)->L)->Y->Y)))}`;
      `CONS (poly_const l w) (list_of_seq (poly_var (l:L ring)) r)`]
     MODULE_WEAKLY_REGULAR_FROM_RESTRICT_SCALARS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[module_weakly_regular; PAIR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finitely_generated_module (powser_ring l {i:num | i < r})
      (N:Y group#(((num->num)->L)->Y->Y))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[finitely_generated_module] THEN
    EXISTS_TAC `IMAGE (b:num->Y) {i:num | i < d}` THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`;
                     `IMAGE (b:num->Y) {i:num | i < d}`]
                       MODULE_SPAN_SUBSET) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:Y` o check (fun th ->
      is_forall(concl th) && type_of(fst(dest_forall(concl th))) = `:Y` &&
      is_imp(snd(dest_forall(concl th))) &&
      is_exists(snd(dest_imp(snd(dest_forall(concl th))))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->(num->num)->L`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `N:Y group#(((num->num)->L)->Y->Y)`;
                   `IMAGE (b:num->Y) {i:num | i < d}`]
                     SUBMODULE_MODULE_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[submodule; PAIR] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`\y:Y. y IN module_span (powser_ring (l:L ring) {i:num | i < r})
                   (N:Y group#(((num->num)->L)->Y->Y))
                   (IMAGE (b:num->Y) {i:num | i < d})`;
      `FST(N:Y group#(((num->num)->L)->Y->Y))`; `{i:num | i < d}`;
      `\i. SND (N:Y group#(((num->num)->L)->Y->Y))
             ((ph:((num->num)->L)->(num->num)->L) (c i)) ((b:num->Y) i)`]
     GROUP_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_ID];
      ASM_SMT_TAC[IN_SUBGROUP_MUL];
      X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`;
                     `IMAGE (b:num->Y) {i:num | i < d}`]
                       MODULE_SPAN_SUPERSET) THEN
      ASM_SIMP_TAC[PAIR; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      ASM_MESON_TAC[FUN_IN_IMAGE; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`powser_ring (l:L ring) {i:num | i < r}`;
    `ideal_generated (powser_ring (l:L ring) {i:num | i < r})
       (set_of_list (CONS (poly_const l w)
                          (list_of_seq (poly_var (l:L ring)) r)))`;
    `N:Y group#(((num->num)->L)->Y->Y)`;
    `MAP (ph:((num->num)->L)->(num->num)->L)
       (CONS (poly_const l w) (list_of_seq (poly_var (l:L ring)) r))`]
   REGULAR_LOCAL_WEAKLY_REGULAR_FREE) THEN
  ASM_REWRITE_TAC[LENGTH_MAP; LENGTH; LENGTH_LIST_OF_SEQ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    REWRITE_TAC[ALL_MAP; ALL; ALL_LIST_OF_SEQ; o_THM] THEN
    SUBGOAL_THEN
     `set_of_list (CONS (poly_const l w) (list_of_seq (poly_var (l:L ring)) r))
      SUBSET ring_carrier(powser_ring l {i:num | i < r})`
    ASSUME_TAC THENL
     [REWRITE_TAC[set_of_list; SET_OF_LIST_OF_SEQ; INSERT_SUBSET; SUBSET;
                  FORALL_IN_IMAGE; IN_ELIM_THM; POWSER_CONST; POWSER_VAR] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[POWSER_CONST; POWSER_VAR; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      ASM_REWRITE_TAC[set_of_list; IN_INSERT];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
       `ideal_generated (powser_ring (l:L ring) {i:num | i < r})
         (set_of_list (CONS (poly_const l w)
                            (list_of_seq (poly_var (l:L ring)) r)))`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[regular_local_ring]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
      DISCH_TAC THEN
      UNDISCH_TAC `~trivial_ring(R:R ring)` THEN
      REWRITE_TAC[GSYM RING_UNIT_0] THEN
      FIRST_X_ASSUM(fun th ->
        if (try is_eq(snd(dest_imp(snd(dest_forall(concl th))))) &&
                rand(snd(dest_imp(snd(dest_forall(concl th))))) =
                `ring_0(R:R ring)`
            with Failure _ -> false)
        then GEN_REWRITE_TAC (RAND_CONV) [GSYM(MP (SPEC `i:num` th)
               (ASSUME `(i:num) < r`))]
        else NO_TAC) THEN
      MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_SMT_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `E:Y->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~(group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y))) =
                 {group_id(FST N)})` THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `module_basis (powser_ring (l:L ring) {i:num | i < r})
                 (N:Y group#(((num->num)->L)->Y->Y)) {}` THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[module_basis; PAIR] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM PAIR] THEN REWRITE_TAC[module_span; FST; SND] THEN
    MATCH_MP_TAC INTERS_SUBSET_STRONG THEN
    EXISTS_TAC `{group_id(FST(N:Y group#(((num->num)->L)->Y->Y)))}` THEN
    REWRITE_TAC[IN_ELIM_THM; SUBSET_REFL; INTER_EMPTY; EMPTY_SUBSET] THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `SND(N:Y group#(((num->num)->L)->Y->Y))`]
      SUBMODULE_TRIVIAL) THEN
    ASM_REWRITE_TAC[PAIR];
    REWRITE_TAC[SING_SUBSET] THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `SND(N:Y group#(((num->num)->L)->Y->Y))`; `{}:Y->bool`]
      MODULE_SPAN_0) THEN
    ASM_REWRITE_TAC[PAIR]]);;

let PATCHING_LEVEL_FREE_AND_KER_EQ_SPAN = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X))
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y).
        PID l /\ local_ring l /\ ~field l /\
        module R M /\ ~(group_carrier(FST M) = {group_id(FST M)}) /\
        patching_level l r (R,hR) M {ring_0(powser_ring l {i:num | i < r})}
          (N,ph,ps,pr,d,b)
        ==> (?s. FINITE s /\ module_basis R M s) /\
            module_annihilator R M = {ring_0 R} /\
            ring_kernel(powser_ring l {i:num | i < r},R) ps =
            ideal_generated (powser_ring l {i:num | i < r})
              {ph(poly_var l i) | i < r}`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
                `M:X group#(R->X->X)`; `N:Y group#(((num->num)->L)->Y->Y)`;
                `ph:((num->num)->L)->(num->num)->L`;
                `ps:((num->num)->L)->R`; `pr:Y->X`; `d:num`; `b:num->Y`]
    PATCHING_LEVEL_BOT_FREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `E:Y->bool` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[patching_level] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "patching_level" with Failure _ -> false)) THEN
  ABBREV_TAC `I0 = ideal_generated (powser_ring (l:L ring) {i:num | i < r})
                     {(ph:((num->num)->L)->(num->num)->L)(poly_var l i) |
                      i < r}` THEN
  SUBGOAL_THEN `ring_ideal (powser_ring (l:L ring) {i:num | i < r}) I0`
  ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC]) THEN
   (SUBGOAL_THEN
   `!e:Y. e IN E ==> e IN group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `module_basis (powser_ring (l:L ring) {i:num | i < r})
                   (N:Y group#(((num->num)->L)->Y->Y)) E` THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN
    REWRITE_TAC[module_basis; module_independent; PAIR] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_kernel (powser_ring (l:L ring) {i:num | i < r},R:R ring) ps = I0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC;
      EXPAND_TAC "I0" THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL;
                   RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; ring_kernel; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM]] THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN
    X_GEN_TAC `f:(num->num)->L` THEN STRIP_TAC THEN
    SUBGOAL_THEN `?e:Y. e IN E` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `N:Y group#(((num->num)->L)->Y->Y)`; `E:Y->bool`;
                   `I0:((num->num)->L)->bool`;
                   `\x:Y. if x = e then (f:(num->num)->L)
                          else ring_0(powser_ring (l:L ring) {i:num | i < r})`]
      MODULE_BASIS_IDEAL_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0]; ALL_TAC] THEN
    (SUBGOAL_THEN
   `(SND(N:Y group#(((num->num)->L)->Y->Y)) (f:(num->num)->L) (e:Y)) IN
    group_carrier(FST N) /\
    (!x:Y. x IN group_carrier(FST N)
           ==> SND N (ring_0(powser_ring (l:L ring) {i:num | i < r})) x =
               group_id(FST N))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_0_SMUL) THEN
    MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST N) E
      (\x. SND N (if x = e then (f:(num->num)->L)
                  else ring_0 (powser_ring (l:L ring) {i:num | i < r})) x) =
    SND (N:Y group#(((num->num)->L)->Y->Y)) f e`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) {e:Y}
        (\x. SND N (if x = e then (f:(num->num)->L)
                    else ring_0 (powser_ring (l:L ring)
                                 {i:num | i < r})) x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_SUPERSET THEN
      ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
      X_GEN_TAC `x:Y` THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[GROUP_SUM_SING]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(SND(N:Y group#(((num->num)->L)->Y->Y)) (f:(num->num)->L) (e:Y)) IN
    module_ideal_product (powser_ring (l:L ring) {i:num | i < r}) N I0
      (group_carrier(FST N))`
  (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(fun th ->
      if (try can (find_term ((=) `module_ideal_product:((num->num)->L)ring->
            Y group#(((num->num)->L)->Y->Y)->(((num->num)->L)->bool)->
            (Y->bool)->Y->bool`)) (concl th) && is_forall(concl th)
          with Failure _ -> false)
      then REWRITE_TAC[GSYM(MP (SPEC `SND(N:Y group#(((num->num)->L)->Y->Y))
             (f:(num->num)->L) (e:Y)` th)
             (ASSUME `(SND(N:Y group#(((num->num)->L)->Y->Y)) (f:(num->num)->L)
                       (e:Y)) IN group_carrier(FST N)`))]
      else NO_TAC) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_0_SMUL) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[group_epimorphism; group_homomorphism; SUBSET; FUN_IN_IMAGE];
    DISCH_THEN(MP_TAC o SPEC `e:Y`) THEN ASM_REWRITE_TAC[]]);
    ALL_TAC]) THEN (ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:Y. x IN E ==> (pr:Y->X) x IN group_carrier(FST(M:X group#(R->X->X)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_epimorphism; group_homomorphism; SUBSET; FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_isomorphism (R:R ring)
    (free_module R (E:Y->bool),M:X group#(R->X->X))
      (\a. group_sum (FST M) E (\x. SND M (a x) ((pr:Y->X) x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MODULE_ISOMORPHISM_GEN] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`R:R ring`; `E:Y->bool`; `FST(M:X group#(R->X->X))`;
                     `SND(M:X group#(R->X->X))`; `pr:Y->X`]
        MODULE_HOMOMORPHISM_FREE_MODULE) THEN
      ASM_REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o
               MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN
    ASM_REWRITE_TAC[GROUP_ISOMORPHISM] THEN
    ((SUBGOAL_THEN
   `!c:Y->(num->num)->L.
      (!x. x IN E ==> c x IN ring_carrier(powser_ring l {i:num | i < r}))
      ==> (pr:Y->X) (group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) E
                       (\x. SND N (c x) x)) =
          group_sum (FST(M:X group#(R->X->X))) E
            (\x. SND M ((ps:((num->num)->L)->R) (c x)) (pr x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:Y->(num->num)->L` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:Y. x IN E
            ==> SND(N:Y group#(((num->num)->L)->Y->Y)) (c x) x IN
                group_carrier(FST N)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                     `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                     `SND(N:Y group#(((num->num)->L)->Y->Y))`] MODULE_SMUL) THEN
      ASM_REWRITE_TAC[PAIR] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`FST(N:Y group#(((num->num)->L)->Y->Y))`;
                   `FST(M:X group#(R->X->X))`; `pr:Y->X`; `E:Y->bool`;
                   `\x. SND(N:Y group#(((num->num)->L)->Y->Y))
                           ((c:Y->(num->num)->L) x) x`]
      GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                       `FST(N:Y group#(((num->num)->L)->Y->Y))`;
                       `SND(N:Y group#(((num->num)->L)->Y->Y))`]
          MODULE_IMP_ABELIAN_GROUP) THEN
        ASM_REWRITE_TAC[PAIR];
        MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                       `SND(M:X group#(R->X->X))`]
                         MODULE_IMP_ABELIAN_GROUP) THEN
        ASM_REWRITE_TAC[PAIR];
        MATCH_MP_TAC GROUP_EPIMORPHISM_IMP_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `E:Y->bool` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[]];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
      ASM_SIMP_TAC[o_THM]];
    ALL_TAC]) THEN (MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                 `N:Y group#(((num->num)->L)->Y->Y)`; `E:Y->bool`]
    MODULE_ISOMORPHISM_FREE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  STRIP_TAC THEN CONJ_TAC) THENL
   [((MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC) THENL
   [(FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) =
            "group_homomorphism" with Failure _ -> false)
    then ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM] th))
    else NO_TAC));
    (REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:X` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?x:Y. x IN
                  group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y))) /\
                        (pr:Y->X) x = y`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(fun th ->
        if (try fst(dest_const(fst(strip_comb(concl th)))) =
                "group_epimorphism" with Failure _ -> false)
        then MP_TAC th else NO_TAC) THEN
      REWRITE_TAC[group_epimorphism] THEN ASM SET_TAC[];
      ALL_TAC]) THEN
    (SUBGOAL_THEN
   `?c:Y->(num->num)->L.
      c IN group_carrier(FST(free_module
                             (powser_ring (l:L ring) {i:num | i < r})
                                         (E:Y->bool))) /\
      group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) E
        (\x. SND N (c x) x) = x`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if (try is_eq(concl th) &&
              fst(dest_const(fst(strip_comb(lhs(concl th))))) = "IMAGE" &&
              rand(concl th) =
                `group_carrier(FST(N:Y group#(((num->num)->L)->Y->Y)))`
          with Failure _ -> false)
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `x:Y`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:Y. x IN E ==> c x IN
    ring_carrier(powser_ring (l:L ring) {i:num | i < r})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_MODULE_COORDINATE]; ALL_TAC] THEN
  EXISTS_TAC `RESTRICTION E (\x:Y. (ps:((num->num)->L)->R) (c x))` THEN
  CONJ_TAC) THENL
     [(UNDISCH_TAC `(pr:Y->X) x = y` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) E
                   (\x. SND N ((c:Y->(num->num)->L) x) x) = x` THEN
    DISCH_THEN(SUBST1_TAC o SYM)) THEN
    (FIRST_X_ASSUM(MP_TAC o SPEC `c:Y->(num->num)->L` o check (fun th ->
      is_forall(concl th) &&
      type_of(fst(dest_forall(concl th))) = `:Y->(num->num)->L` &&
      can (find_term ((=) `ps:((num->num)->L)->R`)) (concl th))) THEN
  ASM_REWRITE_TAC[]) THEN
  (DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
   SIMP_TAC[RESTRICTION]);
      (MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN ASM_REWRITE_TAC[] THEN
       ASM_SMT_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM;
                     RING_HOMOMORPHISM_IN_CARRIER])]]);
    ((MAP_EVERY X_GEN_TAC [`a:Y->R`; `a':Y->R`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:Y. x IN E ==> (a:Y->R) x IN ring_carrier R /\ (a':Y->R) x IN
    ring_carrier R`
  ASSUME_TAC THENL [ASM_SMT_TAC[FREE_MODULE_COORDINATE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_sum (FST(M:X group#(R->X->X))) E
      (\x:Y. SND M (ring_sub R ((a:Y->R) x) ((a':Y->R) x)) ((pr:Y->X) x)) =
    group_id(FST M)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) =
          "group_homomorphism" &&
              can (find_term ((=) `pr:Y->X`)) (concl th)
          with Failure _ -> false)
      then MP_TAC(SPECL [`a:Y->R`; `a':Y->R`]
                  (MATCH_MP GROUP_HOMOMORPHISM_DIV th))
      else NO_TAC) THEN
    ASM_REWRITE_TAC[FREE_MODULE_INV_DIV] THEN
    SUBGOAL_THEN
     `group_sum (FST(M:X group#(R->X->X))) E
      (\x:Y. SND M ((a':Y->R) x) ((pr:Y->X) x))
      IN group_carrier(FST M)`
    (fun th -> SIMP_TAC[th; GROUP_DIV_REFL]) THENL
     [REWRITE_TAC[GROUP_SUM]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC GROUP_SUM_EQ THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC]) THEN (SUBGOAL_THEN
   `?f:Y->(num->num)->L.
      !x. x IN E
          ==> f x IN ring_carrier(powser_ring (l:L ring) {i:num | i < r}) /\
              (ps:((num->num)->L)->R) (f x) = ring_sub R ((a:Y->R) x)
                ((a':Y->R) x)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) = "ring_epimorphism"
          with Failure _ -> false)
      then MP_TAC(CONJUNCT2(GEN_REWRITE_RULE I [ring_epimorphism] th))
      else NO_TAC) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_sub R ((a:Y->R) x) ((a':Y->R) x)`) THEN
    ASM_SIMP_TAC[RING_SUB] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(pr:Y->X) (group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) E
      (\x. SND N ((f:Y->(num->num)->L) x) x)) =
        group_id(FST(M:X group#(R->X->X)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if (try is_forall(concl th) &&
              type_of(fst(dest_forall(concl th))) = `:Y->(num->num)->L` &&
              can (find_term ((=) `ps:((num->num)->L)->R`)) (concl th)
          with Failure _ -> false)
      then MP_TAC(SPEC `f:Y->(num->num)->L` th) else NO_TAC) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if (try is_eq(concl th) && rand(concl th) =
          `group_id(FST(M:X group#(R->X->X)))`
          with Failure _ -> false)
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC]) THEN (SUBGOAL_THEN
   `!x:Y. x IN E ==> (f:Y->(num->num)->L) x IN I0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                   `N:Y group#(((num->num)->L)->Y->Y)`; `E:Y->bool`;
                   `I0:((num->num)->L)->bool`; `f:Y->(num->num)->L`]
      MODULE_BASIS_IDEAL_PRODUCT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      if (try can (find_term ((=) `module_ideal_product:((num->num)->L)ring->
            Y group#(((num->num)->L)->Y->Y)->(((num->num)->L)->bool)->
            (Y->bool)->Y->bool`)) (concl th) && is_forall(concl th)
          with Failure _ -> false)
      then MP_TAC(SPEC `group_sum (FST(N:Y group#(((num->num)->L)->Y->Y)))
             E (\x. SND N ((f:Y->(num->num)->L) x) x)` th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[GROUP_SUM];
    ALL_TAC]) THENL
   [(UNDISCH_TAC `(pr:Y->X)
                  (group_sum (FST(N:Y group#(((num->num)->L)->Y->Y))) E
      (\x. SND N ((f:Y->(num->num)->L) x) x)) =
        group_id(FST(M:X group#(R->X->X)))` THEN
  MATCH_MP_TAC EQ_IMP THEN
  FIRST_ASSUM(fun th ->
      if (try can (find_term ((=) `module_ideal_product:((num->num)->L)ring->
            Y group#(((num->num)->L)->Y->Y)->(((num->num)->L)->bool)->
            (Y->bool)->Y->bool`)) (concl th) && is_forall(concl th) &&
            can (find_term ((=) `pr:Y->X`)) (concl th)
          with Failure _ -> false)
      then MATCH_MP_TAC(SPEC `group_sum (FST(N:Y group#(((num->num)->L)->Y->Y)))
             E (\x. SND N ((f:Y->(num->num)->L) x) x)` th)
      else NO_TAC) THEN
  REWRITE_TAC[GROUP_SUM]);
    (SUBGOAL_THEN `!x:Y. x IN E ==> (a:Y->R) x = (a':Y->R) x` ASSUME_TAC THENL
   [X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_sub R ((a:Y->R) x) ((a':Y->R) x) = ring_0 R` MP_TAC THENL
     [FIRST_ASSUM(fun th -> if (try is_forall(concl th) &&
           can (find_term ((=) `f:Y->(num->num)->L`)) (concl th) &&
           can (find_term ((=) `ps:((num->num)->L)->R`)) (concl th)
         with Failure _ -> false)
       then REWRITE_TAC[GSYM(CONJUNCT2(MP (SPEC `x:Y` th)
                                       (ASSUME `(x:Y) IN E`)))]
       else NO_TAC) THEN
      SUBGOAL_THEN `(f:Y->(num->num)->L) x IN
                    ring_kernel (powser_ring (l:L ring) {i:num | i < r},
                                 R:R ring) ps`
      MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
                    SIMP_TAC[]];
      ASM_SIMP_TAC[RING_SUB_EQ_0]];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:Y` THEN
  ASM_CASES_TAC `(x:Y) IN E` THEN ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `(a:Y->R) IN
               group_carrier(FST(free_module (R:R ring) (E:Y->bool)))` THEN
  UNDISCH_TAC `(a':Y->R) IN
               group_carrier(FST(free_module (R:R ring) (E:Y->bool)))` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; IN_ELIM_THM; EXTENSIONAL] THEN
  ASM_SIMP_TAC[IN_ELIM_THM])])]);
    ALL_TAC]) THEN (SUBGOAL_THEN `?e:Y. e IN E` STRIP_ASSUME_TAC THENL
                    [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `IMAGE (\a. group_sum (FST(M:X group#(R->X->X))) E
                          (\x:Y. SND M (a x) ((pr:Y->X) x)))
                      (IMAGE (free_module_basis (R:R ring) E) E)` THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN
    MATCH_MP_TAC MODULE_BASIS_ISOMORPHIC_IMAGE_GEN THEN
    EXISTS_TAC `free_module (R:R ring) (E:Y->bool)` THEN
    ASM_REWRITE_TAC[MODULE_FREE_MODULE; MODULE_BASIS_FREE_MODULE];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SING_SUBSET] THEN ONCE_REWRITE_TAC[GSYM PAIR] THEN
    REWRITE_TAC[module_annihilator; IN_ELIM_THM; PAIR; RING_0] THEN
    MP_TAC(ISPECL [`R:R ring`; `FST(M:X group#(R->X->X))`;
                   `SND(M:X group#(R->X->X))`] MODULE_0_SMUL) THEN
    ASM_REWRITE_TAC[PAIR]] THEN
  ONCE_REWRITE_TAC[GSYM PAIR] THEN
  REWRITE_TAC[module_annihilator; SUBSET; IN_ELIM_THM; IN_SING; PAIR] THEN
  X_GEN_TAC `c:R` THEN STRIP_TAC THEN
  ALL_TAC) THEN (SUBGOAL_THEN `free_module_basis (R:R ring) (E:Y->bool) e IN
                group_carrier(FST(free_module R E))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FREE_MODULE_BASIS_IN_FREE_MODULE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(free_module (R:R ring) (E:Y->bool)) c (free_module_basis R E e) IN
    group_carrier(FST(free_module R E))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`R:R ring`; `free_module (R:R ring) (E:Y->bool)`]
      MODULE_SMUL_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `module_isomorphism (R:R ring)
               (free_module R (E:Y->bool),M:X group#(R->X->X))
      (\a. group_sum (FST M) E (\x. SND M (a x) ((pr:Y->X) x)))` THEN
  REWRITE_TAC[MODULE_ISOMORPHISM_GEN; MODULE_HOMOMORPHISM_GEN;
              GROUP_ISOMORPHISM;
              group_homomorphism] THEN
  STRIP_TAC) THEN (SUBGOAL_THEN
   `group_sum (FST(M:X group#(R->X->X))) E
      (\x. SND M (free_module_basis (R:R ring) (E:Y->bool) e x)
       ((pr:Y->X) x)) IN
    group_carrier(FST M)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `IMAGE (\a. group_sum (FST(M:X group#(R->X->X))) E
                   (\x. SND M (a x) ((pr:Y->X) x)))
            (group_carrier (FST (free_module (R:R ring) (E:Y->bool)))) SUBSET
      group_carrier (FST M)` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `free_module_basis (R:R ring) (E:Y->bool) e`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(free_module (R:R ring) (E:Y->bool)) c (free_module_basis R E e) =
    group_id(FST(free_module R E))`
  MP_TAC THENL
   [UNDISCH_TAC
     `!u v. u IN group_carrier (FST (free_module (R:R ring) (E:Y->bool))) /\
            v IN group_carrier (FST (free_module R E)) /\
            group_sum (FST(M:X group#(R->X->X))) E
              (\x. SND M (u x) ((pr:Y->X) x)) =
            group_sum (FST M) E (\x. SND M (v x) (pr x))
            ==> u = v` THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[GROUP_ID] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FREE_MODULE_OPERATIONS; free_module_basis; FUN_EQ_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `e:Y`) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN ASM_SIMP_TAC[RING_MUL_RID]));;

let PATCHING_LEVEL_BIJECTIVE_AND_FREE_OF_SURJECTIVE = prove
 (`!(l:L ring) r (R:R ring) hR (M:X group#(R->X->X))
    (N:Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->Y)
    (Tr:U ring) (eT:U->X->X) (u:R->U).
        PID l /\ local_ring l /\ ~field l /\
        module R M /\ ~(group_carrier(FST M) = {group_id(FST M)}) /\
        patching_level l r (R,hR) M {ring_0(powser_ring l {i:num | i < r})}
          (N,ph,ps,pr,d,b) /\
        module Tr (FST M,eT) /\ ring_epimorphism(R,Tr) u /\
        (!x m. x IN ring_carrier R /\ m IN group_carrier(FST M)
               ==> eT (u x) m = SND M x m)
        ==> ring_isomorphism(R,Tr) u /\
            (?s. FINITE s /\ module_basis R M s) /\
            (?s. FINITE s /\ module_basis Tr (FST M,eT) s) /\
            module_annihilator R M = {ring_0 R} /\
            ring_isomorphism
             (quotient_ring (powser_ring l {i:num | i < r})
                (ideal_generated (powser_ring l {i:num | i < r})
                   {ph(poly_var l i) | i < r}),Tr)
             (ring_quotient_lift (powser_ring l {i:num | i < r})
                (ideal_generated (powser_ring l {i:num | i < r})
                   {ph(poly_var l i) | i < r})
                (u o ps))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`;
                `M:X group#(R->X->X)`; `N:Y group#(((num->num)->L)->Y->Y)`;
                `ph:((num->num)->L)->(num->num)->L`;
                `ps:((num->num)->L)->R`; `pr:Y->X`; `d:num`; `b:num->Y`]
    PATCHING_LEVEL_FREE_AND_KER_EQ_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `s:X->bool` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_epimorphism(powser_ring (l:L ring) {i:num | i < r},R:R ring) ps`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[patching_level] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "patching_level" with Failure _ -> false)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_isomorphism(R:R ring,Tr:U ring) u` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_MONOMORPHISM_EPIMORPHISM] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM; RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[SING_SUBSET; ring_kernel; IN_ELIM_THM; RING_0] THEN
      ASM_SMT_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM; ring_homomorphism]] THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN X_GEN_TAC `x:R` THEN
    STRIP_TAC THEN
    UNDISCH_TAC `module_annihilator R (M:X group#(R->X->X)) = {ring_0 R}` THEN
    ONCE_REWRITE_TAC[GSYM PAIR] THEN
    REWRITE_TAC[module_annihilator; PAIR; EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:X` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:R`; `m:X`] o
      check (fun th -> can (find_term ((=) `eT:U->X->X`)) (concl th) &&
                       is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`Tr:U ring`; `FST(M:X group#(R->X->X))`; `eT:U->X->X`]
      MODULE_0_SMUL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [EXISTS_TAC `s:X->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `s:X->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MODULE_BASIS_RING_EPIMORPHISM THEN
    MAP_EVERY EXISTS_TAC [`R:R ring`; `u:R->U`; `SND(M:X group#(R->X->X))`] THEN
    ASM_REWRITE_TAC[PAIR];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ring_kernel"
     with Failure _ -> false))) THEN
  SUBGOAL_THEN `ring_homomorphism(powser_ring (l:L ring)
                                  {i:num | i < r},Tr:U ring)
                  ((u:R->U) o (ps:((num->num)->L)->R))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `R:R ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM;
                 RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `Tr:U ring`;
                 `ring_kernel(powser_ring (l:L ring) {i:num | i < r},
                              R:R ring) ps`;
                 `(u:R->U) o (ps:((num->num)->L)->R)`] RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; RING_EPIMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[ring_kernel; IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `x:(num->num)->L` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`u:R->U`; `R:R ring`; `Tr:U ring`]
      RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[ring_homomorphism];
    STRIP_TAC] THEN
  ASM_REWRITE_TAC[RING_ISOMORPHISM_EPIMORPHISM; ring_epimorphism] THEN
  (SUBGOAL_THEN
   `ring_ideal (powser_ring (l:L ring) {i:num | i < r})
      (ring_kernel(powser_ring l {i:num | i < r},R:R ring) ps)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL; RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  CONJ_TAC) THENL
   [(MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `a:(num->num)->L` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `R:R ring` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM]];
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `t:U` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `?a:(num->num)->L.
                    a IN ring_carrier(powser_ring l {i:num | i < r}) /\
                    (u:R->U) ((ps:((num->num)->L)->R) a) = t`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_epimorphism(R:R ring,Tr:U ring) u` THEN
      UNDISCH_TAC `ring_epimorphism(powser_ring (l:L ring) {i:num | i < r},
                                    R:R ring) ps` THEN
      REWRITE_TAC[ring_epimorphism] THEN ASM SET_TAC[];
      EXISTS_TAC `ring_coset (powser_ring (l:L ring) {i:num | i < r})
                    (ring_kernel(powser_ring l {i:num | i < r},R:R ring) ps)
                    (a:(num->num)->L)` THEN
      ASM_SIMP_TAC[o_THM] THEN EXISTS_TAC `a:(num->num)->L` THEN
      ASM_REWRITE_TAC[]]]);
    (X_GEN_TAC `a:(num->num)->L` THEN DISCH_TAC THEN
  X_GEN_TAC `a':(num->num)->L` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[o_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(ps:((num->num)->L)->R) a IN ring_carrier R /\
                (ps:((num->num)->L)->R) a' IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `powser_ring (l:L ring) {i:num | i < r}` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ps:((num->num)->L)->R) a = ps a'` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_isomorphism(R:R ring,Tr:U ring) u` THEN
    REWRITE_TAC[RING_ISOMORPHISM_EPIMORPHISM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`;
                 `ring_kernel(powser_ring (l:L ring) {i:num | i < r},
                              R:R ring) ps`;
                 `a:(num->num)->L`; `a':(num->num)->L`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_kernel; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_SUB] THEN
  MP_TAC(ISPECL [`powser_ring (l:L ring) {i:num | i < r}`; `R:R ring`;
                 `ps:((num->num)->L)->R`] RING_HOMOMORPHISM_SUB) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM; RING_SUB_REFL])]);;

let PATCHING_DATUM_BIJECTIVE_AND_FREE_OF_SURJECTIVE_FIN = prove
 (`!(l:L ring) m r (R:R ring) hR (M:X group#(R->X->X)) dk (e:num->X)
    (J:num->((num->num)->L)->bool)
    (N:num->Y group#(((num->num)->L)->Y->Y)) ph ps pr d (b:num->num->Y)
    (Tr:U ring) (eT:U->X->X) (u:R->U).
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        FINITE(ring_carrier(quotient_ring l m)) /\ adically_complete l m /\
        module R M /\ ~(group_carrier(FST M) = {group_id(FST M)}) /\
        ring_homomorphism(l,R) hR /\
        (!i. i < dk ==> e i IN group_carrier(FST M)) /\
        module_isomorphism l
          (free_module l {i:num | i < dk},(FST M,\a. SND M (hR a)))
          (\a. group_sum (FST M) {i:num | i < dk}
                 (\i. SND M (hR(a i)) (e i))) /\
        (!n. ring_ideal (powser_ring l {i:num | i < r}) (J n)) /\
        (!n. J n SUBSET
             ideal_pow (powser_ring l {i:num | i < r})
               {q | q IN ring_carrier(powser_ring l {i:num | i < r}) /\
                    q monomial_1 IN m} n) /\
        (!n q. q IN J n ==> q monomial_1 IN ideal_pow l m (SUC n)) /\
        (!n. patching_level l r (R,hR)
               (quotient_module M
                  (module_ideal_pow l (FST M,\a. SND M (hR a)) m (SUC n)))
               (J n) (N n,ph n,ps n,pr n,d n,b n)) /\
        module Tr (FST M,eT) /\ ring_epimorphism(R,Tr) u /\
        (!x y. x IN ring_carrier R /\ y IN group_carrier(FST M)
               ==> eT (u x) y = SND M x y)
        ==> ring_isomorphism(R,Tr) u /\
            (?s. FINITE s /\ module_basis R M s) /\
            (?s. FINITE s /\ module_basis Tr (FST M,eT) s) /\
            module_annihilator R M = {ring_0 R} /\
            ?f g. (!i. i < r
                       ==> f i IN ring_carrier(powser_ring l
                                               {i:num | i < r})) /\
                  ring_isomorphism
                   (quotient_ring (powser_ring l {i:num | i < r})
                      (ideal_generated (powser_ring l {i:num | i < r})
                         {f i | i < r}),Tr) g /\
                  !c. c IN ring_carrier l
                      ==> g(ring_coset (powser_ring l {i:num | i < r})
                              (ideal_generated (powser_ring l {i:num | i < r})
                                 {f i | i < r})
                              (poly_const l c)) = u(hR c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`l:L ring`;
    `m:L->bool`;
    `r:num`;
    `R:R ring`;
    `hR:L->R`;
    `M:X group#(R->X->X)`;
    `dk:num`;
    `e:num->X`;
    `J:num->((num->num)->L)->bool`;
    `N:num->Y group#(((num->num)->L)->Y->Y)`;
    `ph:num->((num->num)->L)->(num->num)->L`;
    `ps:num->((num->num)->L)->R`;
    `pr:num->Y->X->bool`;
    `d:num->num`;
    `b:num->num->Y`] PATCHING_DATUM_LEVEL_BOT_FIN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`l:L ring`; `r:num`; `R:R ring`; `hR:L->R`; `M:X group#(R->X->X)`;
    `N':(num->(num->num)->L) group#(((num->num)->L)->(num->(num->num)->L)->
                                    (num->(num->num)->L))`;
    `ph':((num->num)->L)->(num->num)->L`; `ps':((num->num)->L)->R`;
    `pr':(num->(num->num)->L)->X`; `d':num`; `b':num->num->(num->num)->L`;
    `Tr:U ring`; `eT:U->X->X`; `u:R->U`]
    PATCHING_LEVEL_BIJECTIVE_AND_FREE_OF_SURJECTIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(e ==> f) ==> a /\ b /\ c /\ d /\ e ==> a /\ b /\ c /\ d /\ f`) THEN
  DISCH_TAC THEN
  EXISTS_TAC `\i. (ph':((num->num)->L)->(num->num)->L)
              (poly_var (l:L ring) i)` THEN
  EXISTS_TAC
   `ring_quotient_lift (powser_ring (l:L ring) {i:num | i < r})
      (ideal_generated (powser_ring l {i:num | i < r})
         {(ph':((num->num)->L)->(num->num)->L) (poly_var l i) | i < r})
      ((u:R->U) o (ps':((num->num)->L)->R))` THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [patching_level] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "patching_level" with Failure _ -> false)) THEN
  ABBREV_TAC `B = powser_ring (l:L ring) {i:num | i < r}` THEN
  SUBGOAL_THEN
   `!i:num. i < r
            ==> (ph':((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) IN
                ring_carrier (B:((num->num)->L) ring)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `B:((num->num)->L) ring` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "B" THEN ASM_REWRITE_TAC[POWSER_VAR; IN_ELIM_THM];
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `c:L` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(B:((num->num)->L) ring,Tr:U ring)
      ((u:R->U) o (ps':((num->num)->L)->R))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `R:R ring` THEN
    ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`B:((num->num)->L) ring`; `Tr:U ring`;
    `ideal_generated (B:((num->num)->L) ring)
       {(ph':((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) | i < r}`;
    `(u:R->U) o (ps':((num->num)->L)->R)`] RING_QUOTIENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    MP_TAC(ISPECL
     [`B:((num->num)->L) ring`;
      `ring_kernel (B:((num->num)->L) ring,Tr:U ring)
         ((u:R->U) o (ps':((num->num)->L)->R))`;
      `{(ph':((num->num)->L)->(num->num)->L) (poly_var (l:L ring) i) |
        i < r}`] IDEAL_GENERATED_MINIMAL) THEN
    ASM_SIMP_TAC[RING_IDEAL_RING_KERNEL] THEN ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; ring_kernel; IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_SIMP_TAC[RING_EPIMORPHISM_IMP_HOMOMORPHISM];
      REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM] THEN MESON_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `poly_const (l:L ring) c:(num->num)->L` o
      CONJUNCT2) THEN
    ANTS_TAC THENL [EXPAND_TAC "B" THEN ASM_SIMP_TAC[POWSER_CONST];
                    ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]]);;
