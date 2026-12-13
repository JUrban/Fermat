(* ======================================================================= *)
(* Hecke eigenforms with character on Gamma1(N), normalized eigenforms on  *)
(* Gamma0(N) as such eigenforms, and change of level.                      *)
(*                                                                         *)
(*   gamma1_eigenform_with                                                 *)
(*     (the weight k is a num, as in heckerel).                            *)
(*   HECKEREL_PRIME_MUL                                                    *)
(*     (helper: a(p * n) + chi(p) p^(k - 1) a(n / p) = a(p) a(n), the last *)
(*     term only when p divides n, for a heckerel sequence a with a(0) = 0 *)
(*     and a(1) = 1, every prime p and every n).                           *)
(*   GAMMA0_NORMALIZED_EIGENFORM_GAMMA1_EIGENFORM_WITH                     *)
(*     (any weight k; ~(N = 0) is assumed).                                *)
(*   GAMMA1_EIGENFORM_WITH_CHANGE_LEVEL                                    *)
(*     (1 <= k and dirichlet_character M chi are assumed; the change of    *)
(*     level of chi is inlined as chi_0 N n * chi n; the same form at a    *)
(*     level whose primes divide M, the coefficient relations of b(n) =    *)
(*     a(n) - beta a(n / p) and the p-stabilization are local lemmas).     *)
(*   gamma1_eigenpacket_occurs_at, gamma1_primitive_form.                  *)
(*   GAMMA1_PRIMITIVE_FORM_QCOEFF_ZERO                                     *)
(*     (prime q and 1 <= k are assumed; the helper is a local lemma).      *)
(*   GAMMA1_PRIMITIVE_FORM_CONJ                                            *)
(*     (the inverse character is \n. cnj(chi n); the helper is a local     *)
(*     lemma).                                                             *)
(*   GAMMA1_EIGENFORM_WITH_DEGENERACY_INDEPENDENT                          *)
(*     (indices i < n; Artin independence over the primes not dividing M   *)
(*     after the diamond step; local lemmas).                              *)
(*                                                                         *)
(* Proof: write n = p^r m with p not dividing m; r = 0 is multiplicativity *)
(* and r >= 1 the p^(r + 1) recursion of heckerel. A prime l dividing N    *)
(* has chi_0 N l = 0, and the nebentypus comes from                        *)
(* CUSP_FORM_GAMMA0_GAMMA1_CHI_0 and GAMMA1_HAS_NEBENTYPUS_IFF_CHAR.       *)
(* Change of level: strong induction on N / M. If every prime dividing N   *)
(* divides M, the same form works. Else take a prime p dividing N but not  *)
(* M and roots alpha, beta of X^2 - a(p) X +                               *)
(* chi(p) p^(k - 1); g(z) - beta g(p z) is an eigenform at level M p with  *)
(* U_p eigenvalue alpha and the same a(l) for every prime l other than p.  *)
(*                                                                         *)
(* The interface is saved after the needs lines, then prioritize_num(),    *)
(* prioritize_real() and prioritize_complex() are called, and the saved    *)
(* interface is restored at the end of the file.                           *)
(* ======================================================================= *)
(* Pruned for this repository: 4 of the 6 theorems of this file are kept.    *)

needs "FLT/mf_heckealgeigen.ml";;
needs "FLT/mf_nebentypus.ml";;
needs "FLT/mf_newform_late.ml";;
needs "FLT/mf_newform_transport.ml";;
let mf_primitiveform_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Hecke eigenforms with character on Gamma1(N).                             *)
(* ------------------------------------------------------------------------- *)

let gamma1_eigenform_with = new_definition
 `gamma1_eigenform_with N k (chi:num->complex) f <=>
    qcoefficient (&1) f 1 = Cx(&1) /\
    (!p n. prime p /\ ~(p divides N)
           ==> qcoefficient (&1) f (p * n) +
               chi p * Cx(&p) pow (k - 1) *
               (if p divides n then qcoefficient (&1) f (n DIV p) else Cx(&0))
                   =
               qcoefficient (&1) f p * qcoefficient (&1) f n) /\
    (!l n. prime l /\ l divides N
           ==> qcoefficient (&1) f (l * n) =
               qcoefficient (&1) f l * qcoefficient (&1) f n) /\
    gamma1_has_nebentypus N k chi f`;;

(* ------------------------------------------------------------------------- *)
(* The Hecke relation a(p * n) of a heckerel sequence.                       *)
(* ------------------------------------------------------------------------- *)

let HECKEREL_PRIME_MUL = prove
 (`!chi k (a:num->complex) p n.
        heckerel chi k a /\ a 0 = Cx(&0) /\ a 1 = Cx(&1) /\ prime p
        ==> a(p * n) + chi p * Cx(&p) pow (k - 1) *
                       (if p divides n then a(n DIV p) else Cx(&0)) =
            a p * a n`,
  let lemma = prove
   (`!p n. prime p /\ ~(n = 0) ==> ?r m. n = p EXP r * m /\ ~(p divides m)`,
    GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `(p:num) divides n` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `q:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [divides]) THEN
      SUBGOAL_THEN `2 <= p` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_GE_2]; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [ONCE_REWRITE_TAC[ARITH_RULE `(q:num) < p * q <=> 1 * q < p * q`] THEN
        ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:num` (X_CHOOSE_THEN `m:num`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`r + 1:num`; `m:num`] THEN
      ASM_REWRITE_TAC[EXP_ADD; EXP_1] THEN REWRITE_TAC[MULT_AC];
      MAP_EVERY EXISTS_TAC [`0`; `n:num`] THEN
      ASM_REWRITE_TAC[EXP; MULT_CLAUSES]]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[heckerel] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_0; DIV_0; COMPLEX_MUL_RZERO;
                    COMPLEX_ADD_LID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] lemma) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:num`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. a(p EXP j * m) = a(p EXP j) * (a:num->complex) m`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COPRIME_LEXP] THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `s:num` SUBST_ALL_TAC)
   (SPEC `r:num` num_CASES) THENL
   [ASM_REWRITE_TAC[EXP; MULT_CLAUSES; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID;
                    COMPLEX_MUL_LID] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `p * p EXP SUC s * m = p EXP (SUC s + 1) * m` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD; EXP_1; MULT_AC]; ALL_TAC] THEN
  SUBGOAL_THEN `p divides p EXP SUC s * m` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[EXP; GSYM MULT_ASSOC] THEN MATCH_MP_TAC DIVIDES_RMUL THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p EXP SUC s * m) DIV p = p EXP s * m` SUBST1_TAC THENL
   [REWRITE_TAC[EXP; GSYM MULT_ASSOC] THEN MATCH_MP_TAC DIV_MULT THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `SUC s`]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC s`; SUC_SUB1] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Normalized eigenforms on Gamma0(N) are eigenforms on Gamma1(N).           *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_NORMALIZED_EIGENFORM_GAMMA1_EIGENFORM_WITH = prove
 (`!N k f. ~(N = 0) /\ gamma0_normalized_eigenform N k f
           ==> gamma1_eigenform_with N k (chi_0 N) f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[gamma0_normalized_eigenform; gamma1_eigenform_with] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CUSP_FORM_GAMMA0_QCOEFF_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`chi_0 N`; `k:num`; `qcoefficient (&1) f`] HECKEREL_PRIME_MUL)
  THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `n:num`]) THEN
    SUBGOAL_THEN `~coprime(l:num,N)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[chi_0; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    MP_TAC(ISPECL [`N:num`; `k:num`; `chi_0 N`; `f:complex->complex`]
      GAMMA1_HAS_NEBENTYPUS_IFF_CHAR) THEN
    ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[CUSP_FORM_GAMMA0_GAMMA1_CHI_0]]);;

(* ----------------------------------------------------------------------- *)
(* Change of level: p-stabilization and raising the level.                 *)
(* ----------------------------------------------------------------------- *)

let GAMMA1_EIGENFORM_WITH_CHANGE_LEVEL =
  let GAMMA1_EIGENFORM_WITH_LEVEL_RADICAL = prove
   (`!M N k chi g.
          ~(N = 0) /\ M divides N /\ dirichlet_character M chi /\
          (!p. prime p /\ p divides N ==> p divides M) /\
          gamma1_eigenform_with M k chi g
          ==> gamma1_eigenform_with N k
                (\a. if coprime(a,N) then chi a else Cx(&0)) g`,
    REPEAT GEN_TAC THEN REWRITE_TAC[gamma1_eigenform_with] THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `coprime(p:num,N)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ASM_SMT_TAC[DIVIDES_TRANS]];
      ASM_MESON_TAC[];
      MP_TAC(ISPECL [`N:num`; `M:num`; `1:num`; `k:num`; `chi:num->complex`;
                     `g:complex->complex`] GAMMA1_NEBENTYPUS_DEGENERACY) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; MOEBIUS_HECKE_DIAG_MATRIX;
                      COMPLEX_MUL_LID; ETA_AX]]) in
  let HECKEREL_STABILIZE_UOP = prove
   (`!(a:num->complex) b (chi:num->complex) k p alpha beta.
          prime p /\ a 1 = Cx(&1) /\ alpha + beta = a p /\
          alpha * beta = chi p * Cx(&p) pow (k - 1) /\
          (!n. a(p * n) + chi p * Cx(&p) pow (k - 1) *
                          (if p divides n then a(n DIV p) else Cx(&0)) =
               a p * a n) /\
          (!n. b n = a n - beta * (if p divides n then a(n DIV p) else Cx(&0)))
          ==> !n. b(p * n) = b p * b n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check
      (fun th -> is_forall(concl th) &&
                 free_in `chi:num->complex` (concl th))) THEN
    ASM_SIMP_TAC[DIV_MULT; DIV_REFL; DIVIDES_REFL;
                 NUMBER_RULE `(p:num) divides p * n`] THEN
    MAP_EVERY UNDISCH_TAC
     [`alpha + beta = (a:num->complex) p`;
      `alpha * beta = (chi:num->complex) p * Cx(&p) pow (k - 1)`] THEN
    ABBREV_TAC
     `X = if p divides n then (a:num->complex)(n DIV p) else Cx(&0)` THEN
    ABBREV_TAC `P = Cx(&p) pow (k - 1)` THEN
    CONV_TAC COMPLEX_RING) in
  let HECKEREL_STABILIZE_BAD = prove
   (`!(a:num->complex) b M l p beta.
          prime p /\ ~(p divides M) /\ l divides M /\
          (!n. a(l * n) = a l * a n) /\
          (!n. b n = a n - beta * (if p divides n then a(n DIV p) else Cx(&0)))
          ==> !n. b(l * n) = b l * b n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `n:num` THEN
    SUBGOAL_THEN `~(p = 0) /\ ~((p:num) divides l)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; DIVIDES_TRANS]; ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides n` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `(l * p * m) DIV p = l * m` ASSUME_TAC THENL
       [SUBGOAL_THEN `(l:num) * p * m = p * l * m` SUBST1_TAC THENL
         [CONV_TAC NUM_RING; ASM_SIMP_TAC[DIV_MULT]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(p:num) divides l * p * m`;
                   NUMBER_RULE `(p:num) divides p * m`] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN CONV_TAC COMPLEX_RING]) in
  let HECKEREL_STABILIZE_GOOD = prove
   (`!(a:num->complex) b (chi:num->complex) k q p beta.
          prime p /\ prime q /\ ~(q = p) /\
          (!n. a(q * n) + chi q * Cx(&q) pow (k - 1) *
                          (if q divides n then a(n DIV q) else Cx(&0)) =
               a q * a n) /\
          (!n. b n = a n - beta * (if p divides n then a(n DIV p) else Cx(&0)))
          ==> !n. b(q * n) + chi q * Cx(&q) pow (k - 1) *
                             (if q divides n then b(n DIV q) else Cx(&0)) =
                  b q * b n`,
    REPEAT GEN_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
    ABBREV_TAC `c = (chi:num->complex) q * Cx(&q) pow (k - 1)` THEN
    INTRO_TAC "pp pq qp ha bdef" THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(q = 0) /\ ~((p:num) divides q)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!m. (a:num->complex)(q * q * m) + c * a m = a q * a(q * m)) /\
      (!m. ~((q:num) divides m) ==> a(q * m) = a q * a m)`
    (DESTRUCT_TAC "ha1 ha2") THENL
     [CONJ_TAC THEN X_GEN_TAC `m:num` THENL
       [REMOVE_THEN "ha" (MP_TAC o SPEC `q * m:num`) THEN
        ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(q:num) divides q * m`];
        DISCH_TAC THEN REMOVE_THEN "ha" (MP_TAC o SPEC `m:num`) THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!m. (b:num->complex)(p * m) = a(p * m) - beta * a m) /\
      (!m. ~((p:num) divides m) ==> b m = a m) /\ b q = a q`
    (DESTRUCT_TAC "bp bn bq") THENL
     [REMOVE_THEN "bdef" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[DIV_MULT; NUMBER_RULE `(p:num) divides p * m`;
                   COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
      ALL_TAC] THEN
    REMOVE_THEN "ha" (K ALL_TAC) THEN REMOVE_THEN "bdef" (K ALL_TAC) THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(q:num) divides n` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      REWRITE_TAC[NUMBER_RULE `(q:num) divides q * m`] THEN
      SIMP_TAC[DIV_MULT; ASSUME `~(q = 0)`] THEN
      ASM_CASES_TAC `(p:num) divides m` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o
          REWRITE_RULE[divides]) THEN
        MAP_EVERY (fun t -> USE_THEN "bp" (MP_TAC o SPEC t))
         [`q * q * r:num`; `r:num`; `q * r:num`] THEN
        MAP_EVERY (fun t -> USE_THEN "ha1" (MP_TAC o SPEC t))
         [`p * r:num`; `r:num`] THEN
        USE_THEN "bq" MP_TAC THEN REWRITE_TAC[MULT_AC] THEN
        CONV_TAC COMPLEX_RING;
        SUBGOAL_THEN `~((p:num) divides q * m) /\ ~(p divides q * q * m)`
        STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[PRIME_DIVPROD_EQ]; ALL_TAC] THEN
        USE_THEN "bn" (fun th -> MAP_EVERY
          (fun t -> MP_TAC(MATCH_MP th (ASSUME t)))
          [`~((p:num) divides m)`; `~((p:num) divides q * m)`;
           `~((p:num) divides q * q * m)`]) THEN
        USE_THEN "ha1" (MP_TAC o SPEC `m:num`) THEN USE_THEN "bq" MP_TAC THEN
        CONV_TAC COMPLEX_RING];
      REWRITE_TAC[ASSUME `~((q:num) divides n)`; COMPLEX_MUL_RZERO;
                  COMPLEX_ADD_RID] THEN
      ASM_CASES_TAC `(p:num) divides n` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `r:num` SUBST_ALL_TAC o
          REWRITE_RULE[divides]) THEN
        SUBGOAL_THEN `~((q:num) divides r)` ASSUME_TAC THENL
         [ASM_MESON_TAC[DIVIDES_LMUL]; ALL_TAC] THEN
        USE_THEN "ha2" (fun th -> MAP_EVERY
          (fun t -> MP_TAC(MATCH_MP th (ASSUME t)))
          [`~((q:num) divides p * r)`; `~((q:num) divides r)`]) THEN
        MAP_EVERY (fun t -> USE_THEN "bp" (MP_TAC o SPEC t))
         [`q * r:num`; `r:num`] THEN
        USE_THEN "bq" MP_TAC THEN REWRITE_TAC[MULT_AC] THEN
        CONV_TAC COMPLEX_RING;
        SUBGOAL_THEN `~((p:num) divides q * n)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[PRIME_DIVPROD_EQ]; ALL_TAC] THEN
        USE_THEN "bn" (fun th -> MAP_EVERY
          (fun t -> MP_TAC(MATCH_MP th (ASSUME t)))
          [`~((p:num) divides n)`; `~((p:num) divides q * n)`]) THEN
        USE_THEN "ha2" (fun th ->
          MP_TAC(MATCH_MP th (ASSUME `~((q:num) divides n)`))) THEN
        USE_THEN "bq" MP_TAC THEN CONV_TAC COMPLEX_RING]]) in
  let GAMMA1_NEBENTYPUS_STABILIZE = prove
   (`!M k (chi:num->complex) g p beta.
          ~(M = 0) /\ prime p /\ dirichlet_character M chi /\
          gamma1_has_nebentypus M k chi g
          ==> gamma1_has_nebentypus (M * p) k
                (\a. if coprime(a,M * p) then chi a else Cx(&0))
                (\z. g z -
                 beta *
                     g(fractional_linear
                       (ring_mat2 (&p) (&0) (&0) (&1):int^2^2) z))
                     /\
              !n. qcoefficient (&1)
                    (\z. g z -
                     beta *
                         g(fractional_linear
                           (ring_mat2 (&p) (&0) (&0) (&1):int^2^2)
                           z)) n =
                  qcoefficient (&1) g n -
                  beta * (if p divides n then qcoefficient (&1) g (n DIV p)
                          else Cx(&0))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(M * p = 0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; MULT_EQ_0]; ALL_TAC] THEN
    ABBREV_TAC
     `chi' = \a. if coprime(a,M * p) then (chi:num->complex) a else Cx(&0)` THEN
    SUBGOAL_THEN `dirichlet_character (M * p) (chi':num->complex)`
    ASSUME_TAC THENL
     [EXPAND_TAC "chi'" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
      EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `gamma1_has_nebentypus (M * p) k chi' (g:complex->complex) /\
      gamma1_has_nebentypus (M * p) k chi'
        (\z. g(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):int^2^2) z))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "chi'" THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`M * p:num`; `M:num`; `1:num`; `k:num`;
                       `chi:num->complex`; `g:complex->complex`]
          GAMMA1_NEBENTYPUS_DEGENERACY) THEN
        ASM_REWRITE_TAC[MULT_CLAUSES; ARITH_EQ; MOEBIUS_HECKE_DIAG_MATRIX;
                        COMPLEX_MUL_LID; ETA_AX;
                        NUMBER_RULE `(M:num) divides M * p`];
        MP_TAC(ISPECL [`M * p:num`; `M:num`; `p:num`; `k:num`;
                       `chi:num->complex`; `g:complex->complex`]
          GAMMA1_NEBENTYPUS_DEGENERACY) THEN
        ASM_REWRITE_TAC[DIVIDES_REFL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `qexp1 (g:complex->complex) /\
      qexp1
          (\z. g(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):int^2^2) z))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC QEXP1_GAMMA1 THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `M * p:num`] THEN
      MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
      ASM_SMT_TAC[gamma1_has_nebentypus];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\z. g z -
       beta * g(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):int^2^2) z))
         =
      (\z. Cx(&1) * g z +
       --beta *
           g(fractional_linear (ring_mat2 (&p) (&0) (&0) (&1):int^2^2) z))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`M * p:num`; `k:num`; `chi':num->complex`]
        GAMMA1_HAS_NEBENTYPUS_IFF_CHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
      MATCH_MP_TAC CUSP_FORM_CHAR_LINEAR THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[QCOEFF_QEXP1_LINEAR; QCOEFF_COMP_HECKE_DIAG_MATRIX;
                   qexpand] THEN
      GEN_TAC THEN CONV_TAC COMPLEX_RING]) in
  let GAMMA1_EIGENFORM_WITH_STABILIZE = prove
   (`!M k (chi:num->complex) g p.
          ~(M = 0) /\ prime p /\ ~(p divides M) /\
          dirichlet_character M chi /\ gamma1_eigenform_with M k chi g
          ==> ?h. gamma1_eigenform_with (M * p) k
                    (\a. if coprime(a,M * p) then chi a else Cx(&0)) h /\
                  !l. ~(p divides l)
                      ==> qcoefficient (&1) h l = qcoefficient (&1) g l`,
    REPEAT GEN_TAC THEN REWRITE_TAC[gamma1_eigenform_with] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_0; PRIME_1]; ALL_TAC] THEN
    MP_TAC(ISPECL [`qcoefficient (&1) (g:complex->complex) p`;
                   `(chi:num->complex) p * Cx(&p) pow (k - 1)`]
     (prove
       (`!a c:complex. ?x y. x + y = a /\ x * y = c`,
        REPEAT GEN_TAC THEN
        EXISTS_TAC `(a + csqrt(a pow 2 - Cx(&4) * c)) / Cx(&2)` THEN
        EXISTS_TAC `(a - csqrt(a pow 2 - Cx(&4) * c)) / Cx(&2)` THEN
        MP_TAC(SPEC `a pow 2 - Cx(&4) * c` CSQRT) THEN
        CONV_TAC COMPLEX_FIELD))) THEN
    DISCH_THEN(X_CHOOSE_THEN `alpha:complex`
     (X_CHOOSE_THEN `beta:complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`M:num`; `k:num`; `chi:num->complex`; `g:complex->complex`;
                   `p:num`; `beta:complex`] GAMMA1_NEBENTYPUS_STABILIZE) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `h = \z. (g:complex->complex) z -
                        beta *
                            g(fractional_linear
                              (ring_mat2 (&p) (&0) (&0) (&1):int^2^2)
                              z)` THEN
    STRIP_TAC THEN EXISTS_TAC `h:complex->complex` THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_ONE; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
      MAP_EVERY X_GEN_TAC [`q:num`; `n:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `coprime(q:num,M * p)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
      MP_TAC(ISPECL [`qcoefficient (&1) (g:complex->complex)`;
                     `qcoefficient (&1) (h:complex->complex)`;
                     `chi:num->complex`;
                     `k:num`; `q:num`; `p:num`; `beta:complex`]
        HECKEREL_STABILIZE_GOOD) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_MESON_TAC[DIVIDES_LMUL; DIVIDES_REFL];
          ASM_SMT_TAC[DIVIDES_RMUL]];
        DISCH_THEN(fun th -> REWRITE_TAC[th])];
      MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(l:num) divides M \/ l = p` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME];
        MP_TAC(ISPECL [`qcoefficient (&1) (g:complex->complex)`;
                       `qcoefficient (&1) (h:complex->complex)`; `M:num`;
                       `l:num`;
                       `p:num`; `beta:complex`] HECKEREL_STABILIZE_BAD) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
          DISCH_THEN(fun th -> REWRITE_TAC[th])];
        FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MP_TAC(ISPECL [`qcoefficient (&1) (g:complex->complex)`;
                       `qcoefficient (&1) (h:complex->complex)`;
                       `chi:num->complex`;
                       `k:num`; `p:num`; `alpha:complex`; `beta:complex`]
          HECKEREL_STABILIZE_UOP) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
          DISCH_THEN(fun th -> REWRITE_TAC[th])]];
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]]) in
  prove
   (`!M N k chi g.
          1 <= k /\ ~(N = 0) /\ M divides N /\
          dirichlet_character M chi /\ gamma1_eigenform_with M k chi g
          ==> ?h. gamma1_eigenform_with N k (\n. chi_0 N n * chi n) h /\
                  !l. prime l /\ (l divides N ==> l divides M)
                      ==> qcoefficient (&1) h l = qcoefficient (&1) g l`,
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     `!d L (xi:num->complex) f.
          ~(L * d = 0) /\ dirichlet_character L xi /\
          gamma1_eigenform_with L k xi f
          ==> ?h. gamma1_eigenform_with (L * d) k
                    (\a. if coprime(a,L * d) then xi a else Cx(&0)) h /\
                  !l. prime l /\ (l divides L * d ==> l divides L)
                      ==> qcoefficient (&1) h l = qcoefficient (&1) f l`
    (LABEL_TAC "aux") THENL
     [MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN
      DISCH_THEN(LABEL_TAC "ih") THEN
      MAP_EVERY X_GEN_TAC
       [`L:num`; `xi:num->complex`; `f:complex->complex`] THEN
      STRIP_TAC THEN
      ASM_CASES_TAC `!p. prime p /\ p divides L * d ==> p divides L` THENL
       [EXISTS_TAC `f:complex->complex` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC GAMMA1_EIGENFORM_WITH_LEVEL_RADICAL THEN
        EXISTS_TAC `L:num` THEN ASM_REWRITE_TAC[] THEN
        MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `?e. d = (p:num) * e`
      (X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THENL
       [REWRITE_TAC[GSYM divides] THEN ASM_SMT_TAC[PRIME_DIVPROD_EQ];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`L:num`; `k:num`; `xi:num->complex`; `f:complex->complex`;
                     `p:num`] GAMMA1_EIGENFORM_WITH_STABILIZE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[MULT_EQ_0]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `h1:complex->complex` STRIP_ASSUME_TAC) THEN
      REMOVE_THEN "ih" (MP_TAC o SPEC `e:num`) THEN ANTS_TAC THENL
       [SUBGOAL_THEN `~(e:num = 0) /\ 2 <= (p:num)` MP_TAC THENL
         [ASM_MESON_TAC[MULT_EQ_0; PRIME_GE_2]; ALL_TAC] THEN
        DISCH_THEN(fun th -> MP_TAC th THEN MP_TAC th) THEN
        DISCH_THEN(MP_TAC o MATCH_MP (MESON[LE_MULT_RCANCEL]
          `~(e:num = 0) /\ 2 <= (p:num) ==> 2 * e <= p * e`)) THEN
        ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`L * p:num`; `\a. if coprime(a,L * p) then (xi:num->complex) a
                          else Cx(&0)`; `h1:complex->complex`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ASM_MESON_TAC[MULT_ASSOC];
          MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN EXISTS_TAC `L:num` THEN
          ASM_REWRITE_TAC[] THEN
          ASM_MESON_TAC[MULT_EQ_0; DIVIDES_RMUL; DIVIDES_REFL];
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[GSYM MULT_ASSOC] THEN
      DISCH_THEN(X_CHOOSE_THEN `h:complex->complex` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `h:complex->complex` THEN CONJ_TAC THENL
       [UNDISCH_TAC `gamma1_eigenform_with (L * p * e) k
          (\a. if coprime(a,L * p * e)
               then if coprime(a,L * p) then (xi:num->complex) a else Cx(&0)
               else Cx(&0)) h` THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; COPRIME_RMUL] THEN X_GEN_TAC `a:num` THEN
        MAP_EVERY ASM_CASES_TAC
         [`coprime(a:num,L)`; `coprime(a:num,p)`; `coprime(a:num,e)`] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `l:num` THEN STRIP_TAC THEN
        SUBGOAL_THEN `~((p:num) divides l)` ASSUME_TAC THENL
         [DISCH_TAC THEN SUBGOAL_THEN `l:num = p` SUBST_ALL_TAC THENL
           [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
          ASM_SMT_TAC[DIVIDES_LMUL; DIVIDES_RMUL; DIVIDES_REFL];
          ALL_TAC] THEN
        MATCH_MP_TAC EQ_TRANS THEN
        EXISTS_TAC `qcoefficient (&1) (h1:complex->complex) l` THEN
        CONJ_TAC THENL [ASM_SMT_TAC[DIVIDES_RMUL]; ASM_SMT_TAC[]]];
      ALL_TAC] THEN
    STRIP_TAC THEN UNDISCH_TAC `(M:num) divides N` THEN
    REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC) THEN
    REMOVE_THEN "aux" (MP_TAC o SPECL
     [`d:num`; `M:num`; `chi:num->complex`; `g:complex->complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\n. chi_0 (M * d) n * (chi:num->complex) n) =
      (\a. if coprime(a,M * d) then chi a else Cx(&0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; chi_0] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
      REWRITE_TAC[divides]]);;

(* ------------------------------------------------------------------------- *)
(* Primitive forms: eigen-packets at lower levels, vanishing of the         *)
(* coefficients at q with q^2 dividing the level, conjugate forms and the   *)
(* independence of degeneracy translates.                                   *)
(* ------------------------------------------------------------------------- *)

let gamma1_eigenpacket_occurs_at = new_definition
 `gamma1_eigenpacket_occurs_at k (a:num->complex) (e:num->complex) M <=>
    ?chi h. dirichlet_character M chi /\
            ~(!z. z IN upper_halfplane ==> h z = Cx(&0)) /\
            gamma1_has_nebentypus M k chi h /\
            ?S. FINITE S /\
                !p. prime p /\ ~(p IN S)
                    ==> chi p = e p /\
                        !n. qcoefficient (&1) h (p * n) +
                            chi p * Cx(&p) pow (k - 1) *
                            (if p divides n then qcoefficient (&1) h (n DIV p)
                             else Cx(&0)) =
                            a p * qcoefficient (&1) h n`;;

let gamma1_primitive_form = new_definition
 `gamma1_primitive_form N k (chi:num->complex) f <=>
    gamma1_eigenform_with N k chi f /\
    !M. M divides N /\ ~(M = N)
        ==> ~gamma1_eigenpacket_occurs_at k (qcoefficient (&1) f) chi M`;;

let GAMMA1_PRIMITIVE_FORM_CONJ =
  let PRIMFORM_NEBENTYPUS_UHP_EQ = prove
   (`!N k chi f g.
          gamma1_has_nebentypus N k chi f /\
              cusp_form k (congruence_subgroup_1 N) g /\
          (!z. z IN upper_halfplane ==> g z = f z)
          ==> gamma1_has_nebentypus N k chi g`,
    REWRITE_TAC[gamma1_has_nebentypus; diamond; MODULAR_SLASH_NUM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `&d:int`] GAMMA0D) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN STRIP_TAC THEN
    SUBGOAL_THEN `fractional_linear (gamma0d N (&d)) z IN
        upper_halfplane` ASSUME_TAC THENL
     [ASM_MESON_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; GAMMA0_DET_POS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[])
 in
  prove
   (`!M k chi g g'.
          ~(M = 0) /\ dirichlet_character M chi /\
          gamma1_primitive_form M k chi g /\
              cusp_form k (congruence_subgroup_1 M) g' /\
          (!n. qcoefficient (&1) g' n = cnj(qcoefficient (&1) g n))
          ==> gamma1_primitive_form M k (\n. cnj(chi n)) g'`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[gamma1_primitive_form; gamma1_eigenform_with] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `qexp1 (g:complex->complex)` ASSUME_TAC THENL
     [UNDISCH_TAC `gamma1_has_nebentypus M k chi g` THEN
      REWRITE_TAC[gamma1_has_nebentypus] THEN
      MESON_TAC[CUSP_FORM_IMP_MODULAR_FORM; QEXP1_GAMMA1]; ALL_TAC] THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> g' z = conjform g z` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`g':complex->complex`; `conjform g`]
                   QCOEFF_EQ_QEXP1) THEN
      MP_TAC(ISPEC `g:complex->complex` QEXP1_CONJFORM) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `cusp_form k (congruence_subgroup_1 M) g'` THEN
      MESON_TAC[CUSP_FORM_IMP_MODULAR_FORM; QEXP1_GAMMA1]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CNJ_CX];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `n:num`] o
        check (free_in `(~):bool->bool` o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
      REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_CX; COND_RAND];
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`l:num`; `n:num`] o
        check (fun th -> free_in `(*):num->num->num` (concl th) &&
                         not (free_in `(~):bool->bool` (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
      REWRITE_TAC[CNJ_MUL];
      MATCH_MP_TAC PRIMFORM_NEBENTYPUS_UHP_EQ THEN
      EXISTS_TAC `conjform g` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR; DIRICHLET_CHARACTER_CNJ] THEN
      MATCH_MP_TAC CUSP_FORM_CHAR_CONJFORM THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`M:num`; `k:num`; `chi:num->complex`;
                    `g:complex->complex`] GAMMA1_HAS_NEBENTYPUS_IFF_CHAR) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `M':num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(M':num = 0)` ASSUME_TAC THENL
       [UNDISCH_TAC `(M':num) divides M` THEN
        ASM_CASES_TAC `M':num = 0` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `M':num` o
        check (free_in `gamma1_eigenpacket_occurs_at` o concl)) THEN
      ASM_REWRITE_TAC[gamma1_eigenpacket_occurs_at; CONTRAPOS_THM] THEN
      REPEAT STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`\n:num. cnj((chi':num->complex) n)`;
                           `conjform (h:complex->complex)`] THEN
      SUBGOAL_THEN `qexp1 (h:complex->complex)` ASSUME_TAC THENL
       [UNDISCH_TAC `gamma1_has_nebentypus M' k chi' h` THEN
        REWRITE_TAC[gamma1_has_nebentypus] THEN
        MESON_TAC[CUSP_FORM_IMP_MODULAR_FORM; QEXP1_GAMMA1]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; QEXP1_CONJFORM] THEN
      REPEAT CONJ_TAC THENL
       [DISCH_TAC THEN
        UNDISCH_TAC `~(!z. z IN upper_halfplane ==> h z = Cx(&0))` THEN
        REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`conjform h`; `\z:complex. Cx(&0)`] CONJFORM_UHP_EQ) THEN
        ASM_SIMP_TAC[CONJFORM_CONJFORM] THEN
        DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
        ASM_REWRITE_TAC[conjform; CNJ_CX];
        ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR; DIRICHLET_CHARACTER_CNJ]
            THEN
        MATCH_MP_TAC CUSP_FORM_CHAR_CONJFORM THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`M':num`; `k:num`; `chi':num->complex`;
                      `h:complex->complex`] GAMMA1_HAS_NEBENTYPUS_IFF_CHAR) THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `S:num->bool` THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `p:num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o
          check (free_in `S:num->bool` o concl)) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[CNJ_CNJ] THEN X_GEN_TAC `n:num` THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `cnj` o SPEC `n:num`) THEN
        ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_POW; CNJ_CX; CNJ_CNJ;
                        COND_RAND]]]);;

the_interface := mf_primitiveform_saved_interface;;
