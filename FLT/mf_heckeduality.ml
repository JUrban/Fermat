(* ========================================================================= *)
(* The duality between the Hecke ring gamma0_hecke_algebra N S of weight 2   *)
(* and S_2(Gamma0(N)) under the integral structure, and the Z-freeness of    *)
(* the Hecke ring. The linear functionals on an fspace and the functional    *)
(* form of a Z-linear map on the Hecke ring.                                 *)
(*                                                                           *)
(*   FSPACE_FUNCTIONALS_SOLVE, _CONSISTENT: finitely many linear functionals *)
(*   on an fspace take every set of values that satisfies their linear       *)
(*   relations. gamma0_hecke_zc N Q k: elements of the ring of a Hecke       *)
(*   family that are independent over Z are independent over C; it holds     *)
(*   under the integral structure (GAMMA0_INTEGRAL_STRUCTURE_HECKE_ZC).      *)
(*   GAMMA0_HECKE_ALGEBRA_FUNCTIONAL_FORM: under gamma0_integral_structure   *)
(*   N 2 a Z-linear map ev from the ring to C is x |-> a(1) of x f for a     *)
(*   cusp form f.                                                            *)
(*                                                                           *)
(*   Z-freeness (with the library's PID_TORSION_FREE_FREE of                 *)
(*   Library/pidmodules.ml): the ring is torsion-free                        *)
(*   (GAMMA0_HECKE_ALGEBRA_TORSION_FREE) and finitely generated as a         *)
(*   Z-module (GAMMA0_HECKE_ALGEBRA_FINITELY_GENERATED), so it has a finite  *)
(*   Z-basis (GAMMA0_HECKE_ALGEBRA_MODULE_BASIS), and an additive map to Z/m *)
(*   lifts to a Z-linear map to Z (GAMMA0_HECKE_ALGEBRA_ZMOD_LIFT).          *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 16 theorems of this file are kept.  *)

needs "FLT/mf_heckeintegral.ml";;
needs "Library/pidmodules.ml";;

(* ------------------------------------------------------------------------- *)
(* Linear functionals on an fspace: they commute with finite combinations;   *)
(* finitely many linearly independent functionals take every prescribed set  *)
(* of values, and so do finitely many arbitrary ones on every set of values  *)
(* that satisfies their linear relations.                                    *)
(* ------------------------------------------------------------------------- *)

let FSPACE_FUNCTIONAL_VSUM = prove
 (`!S (lam:(complex->complex)->complex) (u:A->complex->complex) c J.
        fspace S /\
        (!f g a b. f IN S /\ g IN S
                   ==> lam (\z. a * f z + b * g z) = a * lam f + b * lam g) /\
        FINITE J /\ (!j. j IN J ==> u j IN S)
        ==> lam (\z. vsum J (\j. c j * u j z)) = vsum J (\j. c j * lam (u j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                 `\(f:complex->complex) (n:num).
                     (lam:(complex->complex)->complex) f`;
                 `u:A->complex->complex`; `c:A->complex`; `J:A->bool`]
    FDIMLE_CRD_VSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o C AP_THM `0`) THEN REWRITE_TAC[]);;

let FSPACE_FUNCTIONALS_SOLVE = prove
 (`!S (J:K->bool) (lam:K->(complex->complex)->complex).
        fspace S /\ FINITE J /\
        (!j f g a b. j IN J /\ f IN S /\ g IN S
                     ==> lam j (\z. a * f z + b * g z) =
                         a * lam j f + b * lam j g) /\
        (!c. (!f. f IN S ==> vsum J (\j. c j * lam j f) = Cx(&0))
             ==> !j. j IN J ==> c j = Cx(&0))
        ==> !t. ?f. f IN S /\ !j. j IN J ==> lam j f = t j`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[FSPACE_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:K`; `J:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "IH") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `lam:K->(complex->complex)->complex` THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(LABEL_TAC "L") THEN DISCH_THEN(LABEL_TAC "I") THEN
  SUBGOAL_THEN
   `!c. (!f. f IN S
             ==> vsum J (\j. c j * (lam:K->(complex->complex)->complex) j f) =
                 Cx(&0))
        ==> !j. j IN J ==> c j = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:K->complex` THEN DISCH_TAC THEN
    USE_THEN "I" (MP_TAC o SPEC
      `\j:K. if j = i then Cx(&0) else (c:K->complex) j`) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE (J:K->bool)`;
               ASSUME `~((i:K) IN J)`] THEN
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID] THEN
      TRANS_TAC EQ_TRANS
       `vsum J (\j. (c:K->complex) j *
                    (lam:K->(complex->complex)->complex) j f)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN COND_CASES_TAC THENL
         [ASM_SMT_TAC[]; REWRITE_TAC[]];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      DISCH_THEN(fun th -> X_GEN_TAC `j:K` THEN DISCH_TAC THEN
                           MP_TAC(SPEC `j:K` th)) THEN
      REWRITE_TAC[ASSUME `(j:K) IN J`] THEN
      SUBGOAL_THEN `~((j:K) = i)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "IH" (MP_TAC o SPEC `lam:K->(complex->complex)->complex`) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    USE_THEN "L" (MP_TAC o SPEC `j:K`) THEN
    REWRITE_TAC[ASSUME `(j:K) IN J`];
    ALL_TAC] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:(K->complex)->complex->complex`
    (LABEL_TAC "G")) THEN
  ABBREV_TAC
   `v = \k:K. (G:(K->complex)->complex->complex)
                 (\l. if l = k then Cx(&1) else Cx(&0))` THEN
  SUBGOAL_THEN
   `!k l. k IN J /\ l IN J
          ==> (lam:K->(complex->complex)->complex) l
                ((v:K->complex->complex) k) =
              if l = k then Cx(&1) else Cx(&0)`
  (LABEL_TAC "V") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "v" THEN REWRITE_TAC[] THEN
    USE_THEN "G" (MP_TAC o CONJUNCT2 o SPEC
      `\l:K. if l = k then Cx(&1) else Cx(&0)`) THEN
    DISCH_THEN(MP_TAC o SPEC `l:K`) THEN REWRITE_TAC[ASSUME `(l:K) IN J`];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k:K. (v:K->complex->complex) k IN S` (LABEL_TAC "VS") THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?u. u IN S /\
        ~((lam:K->(complex->complex)->complex) i u =
          vsum J (\k. lam i ((v:K->complex->complex) k) * lam k u))`
  STRIP_ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
    DISCH_THEN(LABEL_TAC "N" o REWRITE_RULE
      [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    USE_THEN "I" (MP_TAC o SPEC
     `\j:K. if j = i then Cx(&1)
            else --((lam:K->(complex->complex)->complex) i
                      ((v:K->complex->complex) j))`) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE (J:K->bool)`;
               ASSUME `~((i:K) IN J)`] THEN
      REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `Cx(&1) * (lam:K->(complex->complex)->complex) i f +
        vsum J (\j. --(lam i ((v:K->complex->complex) j)) * lam j f)` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
         [ASM_SMT_TAC[]; REWRITE_TAC[]];
        ALL_TAC] THEN
      REWRITE_TAC[COMPLEX_MUL_LNEG] THEN
      SIMP_TAC[VSUM_NEG; ASSUME `FINITE (J:K->bool)`] THEN
      USE_THEN "N" (MP_TAC o SPEC `f:complex->complex`) THEN
      REWRITE_TAC[ASSUME `(f:complex->complex) IN S`] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_ADD_RINV];
      DISCH_THEN(MP_TAC o SPEC `i:K`) THEN
      REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j = i \/ j IN J
        ==> !f g a b. f IN S /\ g IN S
                      ==> (lam:K->(complex->complex)->complex) j
                            (\z. a * f z + b * g z) =
                          a * lam j f + b * lam j g`
  (LABEL_TAC "L'") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "L" (MP_TAC o SPEC `j:K`) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `w = \z. vsum J (\k. (lam:K->(complex->complex)->complex) k u *
                       (v:K->complex->complex) k z)` THEN
  SUBGOAL_THEN `(w:complex->complex) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN MATCH_MP_TAC FSPACE_VSUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j = i \/ j IN J
        ==> (lam:K->(complex->complex)->complex) j w =
            vsum J (\k. lam k u * lam j ((v:K->complex->complex) k))`
  (LABEL_TAC "W0") THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN EXPAND_TAC "w" THEN
    MP_TAC(ISPECL [`S:(complex->complex)->bool`;
                   `(lam:K->(complex->complex)->complex) j`;
                   `v:K->complex->complex`;
                   `\k:K. (lam:K->(complex->complex)->complex) k u`;
                   `J:K->bool`] FSPACE_FUNCTIONAL_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "L'" (MP_TAC o SPEC `j:K`) THEN
      REWRITE_TAC[ASSUME `(j:K) = i \/ j IN J`];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN J ==> (lam:K->(complex->complex)->complex) l w = lam l u`
  (LABEL_TAC "W") THENL
   [X_GEN_TAC `l:K` THEN DISCH_TAC THEN
    USE_THEN "W0" (MP_TAC o SPEC `l:K`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum J (\k:K. if k = l then (lam:K->(complex->complex)->complex) l u
                    else Cx(&0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      USE_THEN "V" (MP_TAC o SPECL [`k:K`; `l:K`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      ASM_CASES_TAC `k:K = l` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RID] THEN
      SUBGOAL_THEN `~(l:K = k)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_SMT_TAC[]; REWRITE_TAC[COMPLEX_MUL_RZERO]];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_DELTA] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "L'"
   (LABEL_TAC "L2" o REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]) THEN
  ABBREV_TAC
   `u' = \z. Cx(&1) * (u:complex->complex) z +
             --Cx(&1) * (w:complex->complex) z` THEN
  SUBGOAL_THEN `(u':complex->complex) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "u'" THEN MATCH_MP_TAC FSPACE_LINEAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. l IN J ==> (lam:K->(complex->complex)->complex) l u' = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:K` THEN DISCH_TAC THEN EXPAND_TAC "u'" THEN
    USE_THEN "L2" (MP_TAC o SPECL [`l:K`; `u:complex->complex`;
      `w:complex->complex`; `Cx(&1)`; `--Cx(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "W"
     (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `(l:K) IN J`)]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((lam:K->(complex->complex)->complex) i u' = Cx(&0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "u'" THEN
    USE_THEN "L2" (MP_TAC o SPECL [`i:K`; `u:complex->complex`;
      `w:complex->complex`; `Cx(&1)`; `--Cx(&1)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "W0" (MP_TAC o SPEC `i:K`) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `~((lam:K->(complex->complex)->complex) i u =
        vsum J (\k. lam i ((v:K->complex->complex) k) * lam k u))` THEN
    ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXISTS_TAC
   `\t z. Cx(&1) * (G:(K->complex)->complex->complex) t z +
          ((t i - (lam:K->(complex->complex)->complex) i (G t)) / lam i u') *
          (u':complex->complex) z` THEN
  X_GEN_TAC `t:K->complex` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FSPACE_LINEAR THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN
  USE_THEN "L2" (MP_TAC o SPECL [`j:K`; `(G:(K->complex)->complex->complex) t`;
      `u':complex->complex`; `Cx(&1)`;
      `((t:K->complex) i - (lam:K->(complex->complex)->complex) i
          ((G:(K->complex)->complex->complex) t)) / lam i u'`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th -> is_disj(concl th))) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ASM_SIMP_TAC[COMPLEX_DIV_RMUL] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_MUL_LID]]);;

let FSPACE_FUNCTIONALS_SOLVE_CONSISTENT = prove
 (`!S (J:K->bool) (lam:K->(complex->complex)->complex) t.
        fspace S /\ FINITE J /\
        (!j f g a b. j IN J /\ f IN S /\ g IN S
                     ==> lam j (\z. a * f z + b * g z) =
                         a * lam j f + b * lam j g) /\
        (!c. (!f. f IN S ==> vsum J (\j. c j * lam j f) = Cx(&0))
             ==> vsum J (\j. c j * t j) = Cx(&0))
        ==> ?f. f IN S /\ !j. j IN J ==> lam j f = t j`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!n (J:K->bool) (lam:K->(complex->complex)->complex) t.
        fspace S /\ FINITE J /\ CARD J = n /\
        (!j f g a b. j IN J /\ f IN S /\ g IN S
                     ==> lam j (\z. a * f z + b * g z) =
                         a * lam j f + b * lam j g) /\
        (!c. (!f. f IN S ==> vsum J (\j. c j * lam j f) = Cx(&0))
             ==> vsum J (\j. c j * t j) = Cx(&0))
        ==> ?f. f IN S /\ !j. j IN J ==> lam j f = t j`
  (fun th -> REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
             EXISTS_TAC `CARD(J:K->bool)` THEN ASM_REWRITE_TAC[]) THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `CARD(J:K->bool) = 0` THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[FSPACE_0; NOT_IN_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "L")
     (LABEL_TAC "T"))))) THEN
  ASM_CASES_TAC
   `!c. (!f. f IN S ==> vsum J (\j. c j *
                (lam:K->(complex->complex)->complex) j f) = Cx(&0))
        ==> !j. j IN J ==> c j = Cx(&0)` THENL
   [MP_TAC(ISPECL [`S:(complex->complex)->bool`; `J:K->bool`;
                   `lam:K->(complex->complex)->complex`]
      FSPACE_FUNCTIONALS_SOLVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `t:K->complex`);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
                                is_forall(rand(concl th)))) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:K->complex` (CONJUNCTS_THEN2 (LABEL_TAC "C")
    (X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!d (g:K->complex).
      vsum J (\j. (if j = i then Cx(&0) else d j) * g j) =
      vsum (J DELETE i) (\j. d j * g j)`
  (LABEL_TAC "E") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\j:K. (if j = i then Cx(&0) else (d:K->complex) j) *
                          (g:K->complex) j`; `J:K->bool`; `i:K`]
      VSUM_DELETE) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    SIMP_TAC[IN_DELETE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(J:K->bool) DELETE i`; `lam:K->(complex->complex)->complex`;
    `t:K->complex`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; SUC_SUB1] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      USE_THEN "L" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `d:K->complex` THEN DISCH_TAC THEN
      USE_THEN "T" (MP_TAC o SPEC
        `\j:K. if j = i then Cx(&0) else (d:K->complex) j`) THEN
      REWRITE_TAC[] THEN USE_THEN "E" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_CASES_TAC `j:K = i` THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DELETE]] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REMOVE_THEN "T" (MP_TAC o SPEC `c:K->complex`) THEN
  ANTS_TAC THENL [USE_THEN "C" ACCEPT_TAC; ALL_TAC] THEN
  REMOVE_THEN "C" (MP_TAC o SPEC `f:complex->complex`) THEN
  REWRITE_TAC[ASSUME `(f:complex->complex) IN S`] THEN
  MP_TAC(ISPECL [`\j:K. (c:K->complex) j * (t:K->complex) j`;
                 `J:K->bool`; `i:K`] VSUM_DELETE) THEN
  MP_TAC(ISPECL [`\j:K. (c:K->complex) j *
                        (lam:K->(complex->complex)->complex) j f`;
                 `J:K->bool`; `i:K`] VSUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum (J DELETE i) (\j. (c:K->complex) j *
                          (lam:K->(complex->complex)->complex) j f) =
    vsum (J DELETE i) (\j. c j * t j)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
    UNDISCH_TAC `~((c:K->complex) i = Cx(&0))` THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `vsum:(K->bool)->(K->complex)->complex`))
        (concl th)))) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Under the integral structure, the complex linear relations among elements *)
(* of the ring of a Hecke family are combinations of integer ones, so every  *)
(* Z-linear map from the ring to C respects them.                            *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_SUBRING_SUM_INT_APPLY = prove
 (`!N Q (J:K->bool) x m f z.
        gamma0_hecke_family N Q /\ FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_subring N Q)) /\
        cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
        ==> ring_sum (gamma0_hecke_subring N Q) J
              (\j. ring_mul (gamma0_hecke_subring N Q)
                     (ring_of_int (gamma0_hecke_subring N Q) (m j)) (x j))
              f z =
            vsum J (\j. Cx(real_of_int(m j)) * x j f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?s. !j. j IN J
            ==> Q((s:K->(complex->complex)->complex->complex) j) /\
                x j = heckerest N (s j)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                   `(x:K->(complex->complex)->complex->complex) j`]
       IN_GAMMA0_HECKE_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (gamma0_hecke_subring N Q) J
     (\j. ring_mul (gamma0_hecke_subring N Q)
            (ring_of_int (gamma0_hecke_subring N Q) ((m:K->int) j))
            (heckerest N ((s:K->(complex->complex)->complex->complex) j)))
     f z` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_THM_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                 `m:K->int`;
                 `s:K->(complex->complex)->complex->complex`; `J:K->bool`]
    GAMMA0_HECKE_SUBRING_SUM_INT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[HECKEREST_UHP] THEN MATCH_MP_TAC VSUM_EQ THEN
  ASM_SIMP_TAC[HECKEREST_UHP]);;

(* ------------------------------------------------------------------------- *)
(* Z-to-C independence in a Hecke ring as a hypothesis: gamma0_hecke_zc N Q  *)
(* k says that elements of the ring of the family Q, indexed by a finite     *)
(* subset of k, that are linearly independent over Z are linearly            *)
(* independent over C as operators on S_2(Gamma0(N)). It holds under the     *)
(* integral structure (GAMMA0_INTEGRAL_STRUCTURE_HECKE_ZC) and under         *)
(* GENUS_LB (GAMMA0_GENUS_LB_HECKE_ZC, mf_genusintegral.ml).                 *)
(* ------------------------------------------------------------------------- *)

let gamma0_hecke_zc = new_definition
 `gamma0_hecke_zc N Q (k:K->bool) <=>
    !J x. J SUBSET k /\ FINITE J /\
          (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_subring N Q)) /\
          (!m. ring_sum (gamma0_hecke_subring N Q) J
                 (\j. ring_mul (gamma0_hecke_subring N Q)
                        (ring_of_int (gamma0_hecke_subring N Q) (m j))
                        (x j)) =
               ring_0 (gamma0_hecke_subring N Q)
               ==> !j. j IN J ==> m j = &0)
          ==> !c.
              (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
               z IN upper_halfplane
                         ==> vsum J (\j. c j * x j f z) = Cx(&0))
                  ==> !j. j IN J ==> c j = Cx(&0)`;;

let GAMMA0_INTEGRAL_STRUCTURE_HECKE_ZC = prove
 (`!N Q (k:K->bool).
        ~(N = 0) /\ gamma0_hecke_family N Q /\ gamma0_integral_structure N 2
        ==> gamma0_hecke_zc N Q k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[gamma0_hecke_zc] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GAMMA0_HECKE_SUBRING_LINEAR_INDEPENDENT THEN
  EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
  ASM_REWRITE_TAC[]);;

let GAMMA0_HECKE_SUBRING_INTEGER_RELATION = prove
 (`!N Q (J:K->bool) x c.
        ~(N = 0) /\ gamma0_hecke_family N Q /\ gamma0_hecke_zc N Q (:K) /\
        FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_subring N Q)) /\
        (?j. j IN J /\ ~(c j = Cx(&0))) /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum J (\j. c j * x j f z) = Cx(&0))
        ==> ?m. (?j. j IN J /\ ~(m j = &0)) /\
                ring_sum (gamma0_hecke_subring N Q) J
                  (\j. ring_mul (gamma0_hecke_subring N Q)
                         (ring_of_int (gamma0_hecke_subring N Q) (m j))
                         (x j)) =
                ring_0 (gamma0_hecke_subring N Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`J:K->bool`; `x:K->(complex->complex)->complex->complex`] o
   REWRITE_RULE[gamma0_hecke_zc]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET_UNIV] THEN X_GEN_TAC `m:K->int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:K->int` o
      REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN(MP_TAC o SPEC `c:K->complex`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[]]);;

let GAMMA0_HECKE_SUBRING_COMPLEX_RELATION = prove
 (`!N Q (ev:((complex->complex)->complex->complex)->complex) (J:K->bool) x c.
        ~(N = 0) /\ gamma0_hecke_family N Q /\ gamma0_hecke_zc N Q (:K) /\
        (!s (m:K->int) y.
            FINITE s /\
            (!i. i IN s ==> y i IN ring_carrier(gamma0_hecke_subring N Q))
            ==> ev(ring_sum (gamma0_hecke_subring N Q) s
                      (\i. ring_mul (gamma0_hecke_subring N Q)
                             (ring_of_int (gamma0_hecke_subring N Q) (m i))
                             (y i))) =
                vsum s (\i. Cx(real_of_int(m i)) * ev(y i))) /\
        FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_subring N Q)) /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum J (\j. c j * x j f z) = Cx(&0))
        ==> vsum J (\j. c j * ev(x j)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "P")
     MP_TAC)))) THEN
  SPEC_TAC(`c:K->complex`,`c:K->complex`) THEN
  SPEC_TAC(`J:K->bool`,`J:K->bool`) THEN
  SUBGOAL_THEN
   `!n (J:K->bool) c.
        FINITE J /\ CARD J = n /\
        (!j. j IN J
             ==> (x:K->(complex->complex)->complex->complex) j IN
                 ring_carrier(gamma0_hecke_subring N Q)) /\
        (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
               ==> vsum J (\j. c j * x j f z) = Cx(&0))
        ==> vsum J (\j. c j *
              (ev:((complex->complex)->complex->complex)->complex)(x j)) =
            Cx(&0)`
  (fun th -> REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
             EXISTS_TAC `CARD(J:K->bool)` THEN ASM_REWRITE_TAC[]) THEN
  SUBGOAL_THEN
   `(ev:((complex->complex)->complex->complex)->complex)
      (ring_0 (gamma0_hecke_subring N Q)) = Cx(&0)`
  ASSUME_TAC THENL
   [USE_THEN "P" (MP_TAC o ISPECL
      [`{}:K->bool`; `m:K->int`;
       `x:K->(complex->complex)->complex->complex`]) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RING_SUM_CLAUSES;
                VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `CARD(J:K->bool) = 0` THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "C")))) THEN
  ASM_CASES_TAC `!j:K. j IN J ==> (c:K->complex) j = Cx(&0)` THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                 `J:K->bool`; `x:K->(complex->complex)->complex->complex`;
                 `c:K->complex`] GAMMA0_HECKE_SUBRING_INTEGER_RELATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:K->int` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC) (LABEL_TAC "M"))) THEN
  SUBGOAL_THEN
   `vsum J (\j. Cx(real_of_int((m:K->int) j)) *
               (ev:((complex->complex)->complex->complex)->complex)
                 ((x:K->(complex->complex)->complex->complex) j)) = Cx(&0)`
  ASSUME_TAC THENL
   [USE_THEN "P" (MP_TAC o ISPECL
      [`J:K->bool`; `m:K->int`;
       `x:K->(complex->complex)->complex->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "M" SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
          ==> vsum J (\j. Cx(real_of_int((m:K->int) j)) *
                (x:K->(complex->complex)->complex->complex) j f z) = Cx(&0)`
  (LABEL_TAC "MZ") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                   `J:K->bool`; `x:K->(complex->complex)->complex->complex`;
                   `m:K->int`; `f:complex->complex`; `z:complex`]
      GAMMA0_HECKE_SUBRING_SUM_INT_APPLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "M" SUBST1_TAC THEN
    ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `r = (c:K->complex) i / Cx(real_of_int((m:K->int) i))` THEN
  SUBGOAL_THEN `(c:K->complex) i - r * Cx(real_of_int((m:K->int) i)) = Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN
    SUBGOAL_THEN `~(Cx(real_of_int((m:K->int) i)) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
      ASM_REWRITE_TAC[];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h:K->complex.
      vsum (J DELETE i)
        (\j. ((c:K->complex) j - r * Cx(real_of_int((m:K->int) j))) * h j) =
      vsum J (\j. c j * h j) - r * vsum J (\j. Cx(real_of_int(m j)) * h j)`
  (LABEL_TAC "D") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`\j:K. ((c:K->complex) j - r * Cx(real_of_int((m:K->int) j))) *
             (h:K->complex) j`; `J:K->bool`; `i:K`] VSUM_DELETE) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(J:K->bool) DELETE i`;
    `\j:K. (c:K->complex) j - r * Cx(real_of_int((m:K->int) j))`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; SUC_SUB1; IN_DELETE] THEN
    REPEAT STRIP_TAC THEN
    USE_THEN "D" (fun th -> REWRITE_TAC[BETA_RULE(ISPEC
      `\j:K. (x:K->(complex->complex)->complex->complex) j f z` th)]) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  USE_THEN "D" (fun th -> REWRITE_TAC[BETA_RULE(ISPEC
      `\j:K. (ev:((complex->complex)->complex->complex)->complex)
               ((x:K->(complex->complex)->complex->complex) j)` th)]) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The duality between a Hecke ring and S_2(Gamma0(N)): under the integral   *)
(* structure every Z-linear map to C is x |-> a(1) of x f for a cusp form f. *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_SUBRING_HECKEOPS_COMMUTE = prove
 (`!N Q x s f z.
        gamma0_hecke_family N Q /\
        x IN ring_carrier(gamma0_hecke_subring N Q) /\ heckeops N s /\
        cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
        ==> s (x f) z = x (s f) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(x:(complex->complex)->complex->complex) IN
               ring_carrier(gamma0_hecke_subring N Q)` THEN
  ASM_SIMP_TAC[IN_GAMMA0_HECKE_SUBRING] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN `heckeops N (t:(complex->complex)->complex->complex)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GAMMA0_HECKE_FAMILY_IN_HECKEOPS]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
                 ((s:(complex->complex)->complex->complex) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
                 HECKEOPS_CUSP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HECKEREST_UHP] THEN
  TRANS_TAC EQ_TRANS
   `(s:(complex->complex)->complex->complex)
      ((t:(complex->complex)->complex->complex) f) z` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`]
      HECKEOPS_UHP_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[HECKEREST_UHP];
    MP_TAC(SPECL [`N:num`; `s:(complex->complex)->complex->complex`;
                  `t:(complex->complex)->complex->complex`]
      HECKEOPS_COMMUTE) THEN
    ASM_SIMP_TAC[]]);;

let GAMMA0_HECKE_SUBRING_PAIRING_VSUM = prove
 (`!N Q (J:K->bool) x c.
        ~(N = 0) /\ gamma0_hecke_family N Q /\ FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_subring N Q)) /\
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
             ==> vsum J (\j. c j * qcoefficient (&1) (x j f) 1) = Cx(&0))
        ==> !f z. cusp_form 2 (congruence_subgroup_0 N) f /\
            z IN upper_halfplane
                  ==> vsum J (\j. c j * x j f z) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "X")
     (LABEL_TAC "A"))))) THEN
  SUBGOAL_THEN
   `!f. cusp_form 2 (congruence_subgroup_0 N) f
        ==> cusp_form 2 (congruence_subgroup_0 N)
              (\z. vsum J (\j. (c:K->complex) j *
                    (x:K->(complex->complex)->complex->complex) j f z))`
  (LABEL_TAC "CU") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
           [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
                   `\j:K. (x:K->(complex->complex)->complex->complex) j f`;
                   `c:K->complex`; `J:K->bool`] FSPACE_VSUM) THEN
    REWRITE_TAC[FSPACE_CUSP_GAMMA0; IN_ELIM_THM] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CUSP THEN
    EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 N) f
    ==> !z. z IN upper_halfplane
            ==> (\z. vsum J (\j. (c:K->complex) j *
                    (x:K->(complex->complex)->complex->complex) j f z)) z =
                Cx(&0)`
  (fun th -> MESON_TAC[th]) THEN
  DISCH_TAC THEN MATCH_MP_TAC QCOEFF_ZERO_QEXP1 THEN CONJ_TAC THENL
   [ASM_SMT_TAC[QEXP1_GAMMA0; CUSP_FORM_IMP_MODULAR_FORM]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_SMT_TAC[CUSP_FORM_GAMMA0_QCOEFF_0]; ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `n:num`] GAMMA0_HECKEOPS_QCOEFF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
    STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N)
                  ((s:(complex->complex)->complex->complex) f)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
                 HECKEOPS_CUSP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&1)
      (\z. vsum J (\j. (c:K->complex) j *
              (x:K->(complex->complex)->complex->complex) j
                ((s:(complex->complex)->complex->complex) f) z)) 1` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
           [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
                   `{s:(complex->complex)->complex->complex | heckeops N s}`;
                   `\s:(complex->complex)->complex->complex. s`;
                   `s:(complex->complex)->complex->complex`;
                   `\j:K. (x:K->(complex->complex)->complex->complex) j f`;
                   `c:K->complex`; `J:K->bool`; `z:complex`] OPFAM_VSUM) THEN
    ASM_SIMP_TAC[OPFAM_HECKEOPS; FSPACE_CUSP_GAMMA0; IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CUSP THEN
      EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC GAMMA0_HECKE_SUBRING_HECKEOPS_COMMUTE THEN
    MAP_EVERY EXISTS_TAC
     [`N:num`; `Q:((complex->complex)->complex->complex)->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\j:K. (x:K->(complex->complex)->complex->complex) j
                          ((s:(complex->complex)->complex->complex) f)`;
                 `c:K->complex`; `J:K->bool`] QCOEFF_VSUM_QEXP1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP1_GAMMA0 THEN MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
    MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CUSP THEN
    EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `1`) THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN USE_THEN "A" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let GAMMA0_HECKE_SUBRING_APPLY_LINEAR = prove
 (`!N Q x f g a b z.
        gamma0_hecke_family N Q /\
        x IN ring_carrier(gamma0_hecke_subring N Q) /\
        cusp_form 2 (congruence_subgroup_0 N) f /\
            cusp_form 2 (congruence_subgroup_0 N) g /\ z IN upper_halfplane
        ==> x (\w. a * f w + b * g w) z = a * x f z + b * x g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(x:(complex->complex)->complex->complex) IN
               ring_carrier(gamma0_hecke_subring N Q)` THEN
  ASM_SIMP_TAC[IN_GAMMA0_HECKE_SUBRING] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(complex->complex)->complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 N)
       (\w. a * (f:complex->complex) w + b * g w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`N:num`; `2`] FSPACE_CUSP_GAMMA0) THEN
    REWRITE_TAC[fspace; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HECKEREST_UHP] THEN
  MP_TAC(SPECL [`N:num`; `t:(complex->complex)->complex->complex`]
    HECKEOPS_LINEAR) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GAMMA0_HECKE_FAMILY_IN_HECKEOPS]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let GAMMA0_HECKE_SUBRING_FUNCTIONAL_FORM = prove
 (`!N Q (ev:((complex->complex)->complex->complex)->complex).
        ~(N = 0) /\ gamma0_hecke_family N Q /\
        gamma0_hecke_zc N Q (:(complex->complex)->complex->complex) /\
        (!s (m:((complex->complex)->complex->complex)->int) y.
            FINITE s /\
            (!i. i IN s ==> y i IN ring_carrier(gamma0_hecke_subring N Q))
            ==> ev(ring_sum (gamma0_hecke_subring N Q) s
                     (\i. ring_mul (gamma0_hecke_subring N Q)
                            (ring_of_int (gamma0_hecke_subring N Q) (m i))
                            (y i))) =
                vsum s (\i. Cx(real_of_int(m i)) * ev(y i)))
        ==> ?f. cusp_form 2 (congruence_subgroup_0 N) f /\
                !x. x IN ring_carrier(gamma0_hecke_subring N Q)
                    ==> qcoefficient (&1) (x f) 1 = ev x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P")))) THEN
  MP_TAC(SPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`]
    GAMMA0_HECKE_SUBRING_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:((complex->complex)->complex->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "SP")))) THEN
  SUBGOAL_THEN
   `!b. b IN B ==> b IN ring_carrier(gamma0_hecke_subring N Q)`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
                 `B:((complex->complex)->complex->complex)->bool`;
                 `\(b:(complex->complex)->complex->complex) f.
                     qcoefficient (&1) (b f) 1`;
                 `ev:((complex->complex)->complex->complex)->complex`]
    FSPACE_FUNCTIONALS_SOLVE_CONSISTENT) THEN
  REWRITE_TAC[FSPACE_CUSP_GAMMA0; IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`b:(complex->complex)->complex->complex`; `f:complex->complex`;
        `g:complex->complex`; `a:complex`; `c:complex`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `qcoefficient (&1)
          ((b:(complex->complex)->complex->complex)
             (\z. a * f z + c * g z)) =
        qcoefficient (&1) (\z. a * b f z + c * b g z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC GAMMA0_HECKE_SUBRING_APPLY_LINEAR THEN
        MAP_EVERY EXISTS_TAC
         [`N:num`; `Q:((complex->complex)->complex->complex)->bool`] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `qexp1 ((b:(complex->complex)->complex->complex) f) /\ qexp1 (b g)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC QEXP1_GAMMA0 THEN
        MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
        MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
        MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CUSP THEN
        EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(b:(complex->complex)->complex->complex) f`;
                     `(b:(complex->complex)->complex->complex) g`;
                     `a:complex`; `c:complex`] QCOEFF_QEXP1_LINEAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      X_GEN_TAC `c:((complex->complex)->complex->complex)->complex` THEN
  DISCH_TAC THEN
  MATCH_MP_TAC GAMMA0_HECKE_SUBRING_COMPLEX_RELATION THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `Q:((complex->complex)->complex->complex)->bool`] THEN
  ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                 `B:((complex->complex)->complex->complex)->bool`;
                 `\b:(complex->complex)->complex->complex. b`;
                 `c:((complex->complex)->complex->complex)->complex`]
    GAMMA0_HECKE_SUBRING_PAIRING_VSUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:(complex->complex)->complex->complex` THEN DISCH_TAC THEN
  USE_THEN "SP" (MP_TAC o C MATCH_MP (ASSUME
    `(x:(complex->complex)->complex->complex) IN
     ring_carrier(gamma0_hecke_subring N Q)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:((complex->complex)->complex->complex)->int`
    SUBST1_TAC) THEN
  USE_THEN "P" (MP_TAC o ISPECL
   [`B:((complex->complex)->complex->complex)->bool`;
    `k:((complex->complex)->complex->complex)->int`;
    `\b:(complex->complex)->complex->complex. b`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[ETA_AX]] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `qcoefficient (&1)
      (\z. vsum B (\b:(complex->complex)->complex->complex.
             Cx(real_of_int(k b)) * b f z)) 1` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                   `B:((complex->complex)->complex->complex)->bool`;
                   `\b:(complex->complex)->complex->complex. b`;
                   `k:((complex->complex)->complex->complex)->int`;
                   `f:complex->complex`; `z:complex`]
      GAMMA0_HECKE_SUBRING_SUM_INT_APPLY) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\b:(complex->complex)->complex->complex. b f`;
                 `\b:(complex->complex)->complex->complex.
                     Cx(real_of_int(k b))`;
                 `B:((complex->complex)->complex->complex)->bool`]
    QCOEFF_VSUM_QEXP1) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC QEXP1_GAMMA0 THEN MAP_EVERY EXISTS_TAC [`2`; `N:num`] THEN
    MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
    MATCH_MP_TAC GAMMA0_HECKE_SUBRING_CUSP THEN
    EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The Hecke ring is a free Z-module of finite rank (torsion-free and        *)
(* finitely generated over Z, with the library's PID_TORSION_FREE_FREE), so  *)
(* an additive map to Z/m lifts to a Z-linear map to Z.                      *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKE_ALGEBRA_TORSION_FREE = prove
 (`!N S (n:int) (x:(complex->complex)->complex->complex).
        x IN ring_carrier(gamma0_hecke_algebra N S) /\ ~(n = &0) /\
        ring_mul (gamma0_hecke_algebra N S)
          (ring_of_int (gamma0_hecke_algebra N S) n) x =
        ring_0 (gamma0_hecke_algebra N S)
        ==> x = ring_0 (gamma0_hecke_algebra N S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gamma0_hecke_algebra] THEN
  SIMP_TAC[IN_GAMMA0_HECKE_SUBRING; GAMMA0_HECKE_ALGEBRA_OPS_FAMILY] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
     STRIP_ASSUME_TAC) MP_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_INT_MUL; GAMMA0_HECKE_ALGEBRA_OPS_FAMILY;
               GAMMA0_HECKE_SUBRING_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[heckerest; FUN_EQ_THM] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ] THEN
  SUBGOAL_THEN `~(real_of_int n = &0)` (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `~(n:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th]);;

let GAMMA0_HECKE_ALGEBRA_FINITELY_GENERATED = prove
 (`!N S. ~(N = 0)
         ==> finitely_generated_module integer_ring
               (algebra_module (integer_ring,gamma0_hecke_algebra N S)
                               (ring_of_int (gamma0_hecke_algebra N S)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `S:num->bool`] GAMMA0_HECKE_ALGEBRA_FINITE_OVER_Z) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:((complex->complex)->complex->complex)->bool`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`integer_ring`; `gamma0_hecke_algebra N S`;
                 `ring_of_int (gamma0_hecke_algebra N S)`]
    MODULE_ALGEBRA_MODULE) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; algebra_module] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `b0:((complex->complex)->complex->complex)->bool` o
    MATCH_MP SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[submodule; subgroup_of; RING_ADDITIVE_GROUP; INTEGER_RING;
              IN_UNIV] THEN
  BETA_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`;
                 `ring_additive_group(gamma0_hecke_algebra N S)`;
                 `\a:int x:(complex->complex)->complex->complex.
                    ring_mul (gamma0_hecke_algebra N S)
                      (ring_of_int (gamma0_hecke_algebra N S) a) x`;
                 `b0:((complex->complex)->complex->complex)->bool`]
    MODULE_SPAN_SUPERSET) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN DISCH_TAC THEN
  REWRITE_TAC[finitely_generated_module; RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `b0:((complex->complex)->complex->complex)->bool` THEN
  ASM_REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
  REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `x:(complex->complex)->complex->complex` THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:((complex->complex)->complex->complex)->int`
    SUBST1_TAC) THEN
  SUBGOAL_THEN
   `!t. FINITE t
        ==> t SUBSET b0
            ==> ring_sum (gamma0_hecke_algebra N S) t
                 (\b. ring_mul (gamma0_hecke_algebra N S)
                        (ring_of_int (gamma0_hecke_algebra N S)
                           ((c:((complex->complex)->complex->complex)->int) b))
                        b) IN
                module_span integer_ring
                 (ring_additive_group (gamma0_hecke_algebra N S),
                  (\a:int x:(complex->complex)->complex->complex.
                     ring_mul (gamma0_hecke_algebra N S)
                       (ring_of_int (gamma0_hecke_algebra N S) a) x)) b0`
   (fun th -> ASM_MESON_TAC[th; SUBSET_REFL]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; INSERT_SUBSET] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[]);;

let GAMMA0_HECKE_ALGEBRA_MODULE_BASIS = prove
 (`!N S. ~(N = 0)
         ==> ?b. FINITE b /\
                 module_basis integer_ring
                  (algebra_module (integer_ring,gamma0_hecke_algebra N S)
                                  (ring_of_int (gamma0_hecke_algebra N S))) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `S:num->bool`]
    GAMMA0_HECKE_ALGEBRA_FINITELY_GENERATED) THEN
  MP_TAC(ISPECL [`integer_ring`; `gamma0_hecke_algebra N S`;
                 `ring_of_int (gamma0_hecke_algebra N S)`]
    MODULE_ALGEBRA_MODULE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; algebra_module] THEN
  REPEAT DISCH_TAC THEN MATCH_MP_TAC PID_TORSION_FREE_FREE THEN
  ASM_REWRITE_TAC[PID_INTEGER_RING] THEN
  REWRITE_TAC[module_torsion; RING_ADDITIVE_GROUP; INTEGER_RING; IN_UNIV;
              EXTENSION; IN_ELIM_THM; IN_SING] THEN
  BETA_TAC THEN X_GEN_TAC `x:(complex->complex)->complex->complex` THEN
  EQ_TAC THENL
   [MESON_TAC[GAMMA0_HECKE_ALGEBRA_TORSION_FREE];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RING_0] THEN
    EXISTS_TAC `&1:int` THEN
    SIMP_TAC[RING_MUL_RZERO; RING_OF_INT; INT_OF_NUM_EQ; ARITH_EQ]]);;
