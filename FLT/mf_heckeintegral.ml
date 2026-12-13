(* ========================================================================= *)
(* The integral structure of S_2(Gamma0(N)) and the Hecke algebra over Z     *)
(* versus C, the q-expansion pairing and multiplicity one.                   *)
(*   gamma0_integral_structure N k: a finite set of cusp forms of weight k   *)
(*   on Gamma0(N) with integral q-expansions spans S_k(Gamma0(N)) over C.    *)
(*   This is the hypothesis of the theorems that need it; it follows from    *)
(*   the genus bound GENUS_LB and the periods, through a bound on the        *)
(*   parabolic homomorphisms of Gamma0(N) that is not formalized here.       *)
(*   HECKEOPS_ZQEXP: every member of heckeops N preserves integral           *)
(*   q-expansions.                                                           *)
(*   GAMMA0_HECKE_SUBRING_LINEAR_INDEPENDENT: under the integral structure,  *)
(*   elements of the ring of a Hecke family that are linearly independent    *)
(*   over Z are linearly independent over C as operators.                    *)
(*   GAMMA0_INTEGRAL_FORMS_FINITELY_GENERATED: the cusp forms with integral  *)
(*   q-expansions are the integer combinations of finitely many of them.     *)
(*   GAMMA0_HECKEOPS_QCOEFF: a(n) of a cusp form is a(1) of its image under  *)
(*   a member of heckeops N.                                                 *)
(*   GAMMA0_NORMALIZED_EIGENFORM_QCOEFF_ALGEBRAIC_INTEGER: every a(n) of a   *)
(*   normalized eigenform of weight 2 on Gamma0(N) is an algebraic integer.  *)
(*   GAMMA0_HECKE_RING_PAIRING_LEFT, _RIGHT: the pairing (x,f) |-> a(1) of   *)
(*   x f is nondegenerate on both sides.                                     *)
(*   GAMMA0_NORMALIZED_EIGENFORM_UNIQUE: a normalized eigenform is           *)
(*   determined by its eigenvalues on gamma0_hecke_ring N.                   *)
(*   HECKEREL_UNIQUE, GAMMA0_NORMALIZED_EIGENFORM_EQ_OF_PRIME_QCOEFF: a      *)
(*   normalized eigenform is also determined by its q-coefficients at the    *)
(*   primes (HECKEREL_UNIQUE: the relations heckerel fix a(n) from a(1) and  *)
(*   the a(p)), in any weight k.                                             *)
(*   HECKEREL_PSTAB, GAMMA0_NORMALIZED_EIGENFORM_LEVEL_MUL: a normalized     *)
(*   eigenform f of level M (M nonzero, any weight k) gives one g of level M *)
(*   p, p prime, with the same q-coefficients a(n) for p not dividing n: g = *)
(*   f if p divides M, else g(z) = f(z) - be f(p z) with al + be = a(p) and  *)
(*   al be = p^(k-1) (HECKEREL_PSTAB: the relations heckerel at level M p    *)
(*   for b(n) = a(n) - be a(n/p), a(n/p) read as 0 when p does not divide    *)
(*   n).                                                                     *)
(*   GAMMA0_NORMALIZED_EIGENFORM_STABILIZATION: for p prime not dividing M   *)
(*   and eps a root of X^2 - a(p) X + p^(k-1), some normalized eigenform     *)
(*   f of level M p has b(n) = a(n) for p not dividing n and b(p) = eps      *)
(*   (the LEVEL_MUL proof with al = eps, be = a(p) - eps).                   *)
(*   GAMMA0_NORMALIZED_EIGENFORM_DEPLETE: for q prime and e >= 1 (e >= 2     *)
(*   when q does not divide M), some normalized eigenform g of level M q^e   *)
(*   has b(n) = 0 when q divides n and b(n) = a(n) otherwise (q | M: f -     *)
(*   a(q) f(q z) at level M q, then CUSP_FORM_GAMMA0_MONO; else first the    *)
(*   stabilization at level M q).                                            *)
(*   GAMMA0_NORMALIZED_EIGENFORM_LEVEL_DIVIDES: for M dividing N, N nonzero, *)
(*   a normalized eigenform f of level M gives one g of level N with b(n) =  *)
(*   a(n) for n coprime to N (LEVEL_MUL along the prime factors of N / M).   *)
(*   GAMMA0_NORMALIZED_EIGENFORM_LEVEL_DIVIDES_ROOT: for M dividing N, N     *)
(*   nonzero, and alpha(q) a root of X^2 - a(q) X + q^(k-1) at the primes q  *)
(*   dividing N, not M, with q^2 not dividing N, some normalized eigenform g *)
(*   of level N has b(l) = a(l) at primes l not dividing N or with q M not   *)
(*   dividing N, b(q) = alpha(q) at those q, and b(q) = 0 when q^2 and q M   *)
(*   divide N (STABILIZATION or DEPLETE at each prime power of N / M, glued  *)
(*   along coprime factors).                                                 *)
(*                                                                           *)
(* Proofs. COMPLEX_RELATION_INTEGER: integer vectors with a nonzero complex  *)
(* relation have a nonzero integer one (induction on the number of vectors:  *)
(* if the coefficients are Z-linearly independent each coordinate kills the  *)
(* vectors, otherwise one vector is eliminated). Applied to the integral     *)
(* q-coefficients a(n) of x_j b for the basis forms b, it gives the linear   *)
(* independence. The lattice is finite by IZSPAN_NOETHERIAN on the           *)
(* coefficients up to the Sturm bound (STURM_GAMMA0). The pairing comes from *)
(* HECKE_QCOEFF_GAMMA0 and UOP_QCOEFF_GAMMA0: s_n = T_n for (n,N) = 1, and   *)
(* s_(pm) = s_m o U_p for a prime p dividing n and N.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 10 of the 24 theorems of this file are kept.  *)

needs "FLT/mf_heckealgeigen.ml";;
let mf_heckeintegral_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Integral q-expansions: zqexp f through the coefficients, and the Hecke    *)
(* operators T_n, U_p and every member of heckeops N preserve them.          *)
(* ------------------------------------------------------------------------- *)

let ZQEXP_IFF_QCOEFF = prove
 (`!f. zqexp f
  <=> qexp1 f /\ !n. ?x. integer x /\ qcoefficient (&1) f n = Cx x`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ASM_SIMP_TAC[ZQEXP_QCOEFF] THEN
    UNDISCH_TAC `zqexp f` THEN REWRITE_TAC[zqexp; qexp1] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `qcoefficient (&1) f =
        \n. Cx((a:num->real) n)` SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01];
      ASM_REWRITE_TAC[]];
    STRIP_TAC THEN MATCH_MP_TAC ZQEXP_SERIES THEN
    EXISTS_TAC `qcoefficient (&1) f` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[qexp1]) THEN ASM_REWRITE_TAC[]]);;

let HECKE_ZQEXP_GAMMA0 = prove
 (`!N n k f.
        ~(n = 0) /\ 1 <= k /\ modular_form k (congruence_subgroup_0 N) f /\
            zqexp f
        ==> zqexp (hecke n k f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ZQEXP_IFF_QCOEFF] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\a:num. Cx(&1)`; `n:num`; `k:num`; `f:complex->complex`]
      QEXP1_HECKEW) THEN
    ASM_REWRITE_TAC[HECKEW_ONE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `n:num`; `k:num`; `f:complex->complex`]
    HECKE_QCOEFF_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[heckecoeff] THEN X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o GEN `j:num` o SPEC `j:num` o
    check (fun th -> is_forall(concl th))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; VSUM_CX] THEN
  EXISTS_TAC
   `sum {a | a divides n /\ a divides m}
        (\a. &a pow (k - 1) * (x:num->real) (n DIV a * m DIV a))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC INTEGER_SUM THEN
  ASM_SIMP_TAC[INTEGER_MUL; INTEGER_POW; INTEGER_CLOSED]);;

let UOP_ZQEXP_GAMMA0 = prove
 (`!N p k f.
        ~(p = 0) /\ p divides N /\ 1 <= k /\
            modular_form k (congruence_subgroup_0 N) f /\
        zqexp f
        ==> zqexp (uop p k f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ZQEXP_IFF_QCOEFF] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC QEXP1_GAMMA0 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`] THEN
    ASM_MESON_TAC[UOP_MODULAR_FORM];
    MP_TAC(SPECL [`N:num`; `p:num`; `k:num`; `f:complex->complex`]
      UOP_QCOEFF_GAMMA0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

let HECKEOPS_ZQEXP = prove
 (`!N s. heckeops N s
         ==> !f. cusp_form 2 (congruence_subgroup_0 N) f /\ zqexp f
             ==> zqexp (s f)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!s. heckeops N s
        ==> heckeops N s /\
            !f. cusp_form 2 (congruence_subgroup_0 N) f /\ zqexp f
                ==> zqexp (s f)`
  (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC heckeops_INDUCT THEN CONJ_TAC THENL
   [SIMP_TAC[HECKEOPS_ID]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_HECKE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HECKE_ZQEXP_GAMMA0 THEN
    EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_UOP] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC UOP_ZQEXP_GAMMA0 THEN
    EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_SUB] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ZQEXP_SUB THEN REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`s1:(complex->complex)->complex->complex`;
                         `s2:(complex->complex)->complex->complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[HECKEOPS_COMPOSE] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `s1:(complex->complex)->complex->complex`))
          (concl th) && is_forall(concl th))) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_CUSP) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A complex linear relation among integer vectors gives an integer          *)
(* relation; under the integral structure of S_2(Gamma0(N)) elements         *)
(* of a Hecke ring that are independent over Z are independent over          *)
(* C.                                                                        *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_RELATION_INTEGER = prove
 (`!J (w:K->A->real) (c:K->complex).
        FINITE J /\ (!j a. j IN J ==> integer(w j a)) /\
        (?j. j IN J /\ ~(c j = Cx(&0))) /\
        (!a. vsum J (\j. c j * Cx(w j a)) = Cx(&0))
        ==> ?m. (!j. j IN J ==> integer(m j)) /\
                (?j. j IN J /\ ~(m j = &0)) /\
                (!a. sum J (\j. m j * w j a) = &0)`,
  SUBGOAL_THEN
   `!n (J:K->bool) (w:K->A->real) (c:K->complex).
        FINITE J /\ CARD J = n /\ (!j a. j IN J ==> integer(w j a)) /\
        (?j. j IN J /\ ~(c j = Cx(&0))) /\
        (!a. vsum J (\j. c j * Cx(w j a)) = Cx(&0))
        ==> ?m. (!j. j IN J ==> integer(m j)) /\
                (?j. j IN J /\ ~(m j = &0)) /\
                (!a. sum J (\j. m j * w j a) = &0)`
  (fun th -> REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC th THEN
             MAP_EVERY EXISTS_TAC [`CARD(J:K->bool)`; `c:K->complex`] THEN
             ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]) THEN
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `CARD(J:K->bool) = 0` THEN ASM_SIMP_TAC[CARD_EQ_0] THEN
    DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[NOT_IN_EMPTY];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `j0:K` STRIP_ASSUME_TAC) (LABEL_TAC "R"))))) THEN
  ASM_CASES_TAC
   `!m:K->real. (!j. j IN J ==> integer(m j)) /\
                vsum J (\j. Cx(m j) * (c:K->complex) j) = Cx(&0)
                ==> !j. j IN J ==> m j = &0` THENL
   [SUBGOAL_THEN `!j a. j IN J ==> (w:K->A->real) j a = &0` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `\j:K. (w:K->A->real) j a`) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
        USE_THEN "R" (fun th -> REWRITE_TAC[th]);
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `\j:K. if j = j0 then &1 else (&0:real)` THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
      EXISTS_TAC `j0:K` THEN ASM_REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ];
      GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
      ASM_SIMP_TAC[REAL_MUL_RZERO]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
                                is_forall(rand(concl th)))) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `nn:K->real` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (X_CHOOSE_THEN `i:K` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(J:K->bool) DELETE i`;
    `\(j:K) (a:A). (nn:K->real) i * (w:K->A->real) j a - nn j * w i a`;
    `c:K->complex`]) THEN
  REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[CARD_DELETE; SUC_SUB1]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGER_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(MESON[] `(~p ==> F) ==> p`) THEN
      DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
      SUBGOAL_THEN `j0:K = i` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `vsum J (\j. Cx((nn:K->real) j) * (c:K->complex) j) = Cx(&0)` THEN
      SUBGOAL_THEN
       `vsum J (\j. Cx((nn:K->real) j) * (c:K->complex) j) =
        vsum {i} (\j. Cx(nn j) * c j)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC VSUM_SUPERSET THEN
        ASM_REWRITE_TAC[SING_SUBSET; IN_SING] THEN
        REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
        SUBGOAL_THEN `(c:K->complex) x = Cx(&0)` SUBST1_TAC THENL
         [ASM_MESON_TAC[]; REWRITE_TAC[COMPLEX_MUL_RZERO]];
        REWRITE_TAC[VSUM_SING; COMPLEX_ENTIRE; CX_INJ] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN
    SUBGOAL_THEN
     `!j. (c:K->complex) j *
          Cx((nn:K->real) i * (w:K->A->real) j a - nn j * w i a) =
          Cx(nn i) * (c j * Cx(w j a)) - Cx(w i a) * (Cx(nn j) * c j)`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN REWRITE_TAC[CX_SUB; CX_MUL] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_SUB; FINITE_DELETE; VSUM_COMPLEX_LMUL; VSUM_DELETE] THEN
    USE_THEN "R" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:K->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j1:K` STRIP_ASSUME_TAC)
      (LABEL_TAC "M")))) THEN
  EXISTS_TAC `\j:K. if j = i then --(sum (J DELETE i)
                                         (\j. m j * (nn:K->real) j))
                    else m j * nn i` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:K` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [REWRITE_TAC[INTEGER_NEG] THEN MATCH_MP_TAC INTEGER_SUM THEN
      REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC INTEGER_MUL THEN ASM_SIMP_TAC[]];
    EXISTS_TAC `j1:K` THEN ASM_REWRITE_TAC[REAL_ENTIRE];
    X_GEN_TAC `a:A` THEN REMOVE_THEN "M" (MP_TAC o SPEC `a:A`) THEN
    SUBGOAL_THEN `(J:K->bool) = i INSERT (J DELETE i)`
     (fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RATOR_CONV o
                                 RAND_CONV) [th])
    THENL [ASM_SIMP_TAC[INSERT_DELETE]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
    SUBGOAL_THEN
     `sum (J DELETE i)
          (\j:K. (if j = i then --sum (J DELETE i) (\j. m j * nn j)
                  else m j * nn i) * (w:K->A->real) j a) =
      nn i * sum (J DELETE i) (\j. m j * w j a)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
      SIMP_TAC[IN_DELETE] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j:K. (m:K->real) j * ((nn:K->real) i * (w:K->A->real) j a -
                             nn j * w i a) =
            nn i * (m j * w j a) - w i a * (m j * nn j)`
    (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_SUB; FINITE_DELETE; SUM_LMUL] THEN REAL_ARITH_TAC]);;

let gamma0_integral_structure = new_definition
 `gamma0_integral_structure N k <=>
    ?B. FINITE B /\
        (!f. f IN B ==> cusp_form k (congruence_subgroup_0 N) f /\ zqexp f) /\
        (!f. cusp_form k (congruence_subgroup_0 N) f
             ==> ?c. !z. z IN upper_halfplane
                 ==> f z = vsum B (\g. c g * g z))`;;

let GAMMA0_HECKE_SUBRING_LINEAR_INDEPENDENT = prove
 (`!N Q (J:K->bool) x.
        ~(N = 0) /\ gamma0_hecke_family N Q /\ gamma0_integral_structure N 2 /\
        FINITE J /\
        (!j. j IN J ==> x j IN ring_carrier(gamma0_hecke_subring N Q)) /\
        (!m. ring_sum (gamma0_hecke_subring N Q) J
               (\j. ring_mul (gamma0_hecke_subring N Q)
                      (ring_of_int (gamma0_hecke_subring N Q) (m j)) (x j)) =
             ring_0 (gamma0_hecke_subring N Q)
             ==> !j. j IN J ==> m j = &0)
        ==> !c.
            (!f z. cusp_form 2 (congruence_subgroup_0 N) f /\
             z IN upper_halfplane
                       ==> vsum J (\j. c j * x j f z) = Cx(&0))
                ==> !j. j IN J ==> c j = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "X") (LABEL_TAC "I")))))) THEN
  REWRITE_TAC[gamma0_integral_structure] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:(complex->complex)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "B") (LABEL_TAC "S")))) THEN
  X_GEN_TAC `c:K->complex` THEN DISCH_THEN(LABEL_TAC "C") THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN
  DISCH_THEN(X_CHOOSE_THEN `j0:K` STRIP_ASSUME_TAC o
             REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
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
  SUBGOAL_THEN
   `!j. j IN J ==> heckeops N ((s:K->(complex->complex)->complex->complex) j)`
  (LABEL_TAC "H") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GAMMA0_HECKE_FAMILY_IN_HECKEOPS THEN
    EXISTS_TAC `Q:((complex->complex)->complex->complex)->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f z. cusp_form 2 (congruence_subgroup_0 N) f /\ z IN upper_halfplane
          ==> vsum J (\j. (c:K->complex) j *
                          (s:K->(complex->complex)->complex->complex) j f z) =
              Cx(&0)`
  (LABEL_TAC "C'") THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "C" (MP_TAC o SPECL [`f:complex->complex`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[HECKEREST_UHP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j b. j IN J /\ b IN B
          ==> cusp_form 2 (congruence_subgroup_0 N)
                ((s:K->(complex->complex)->complex->complex) j b) /\
              zqexp (s j b)`
  (LABEL_TAC "SB") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_CUSP) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        HECKEOPS_ZQEXP) THEN
      EXISTS_TAC `N:num` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`J:K->bool`;
    `\(j:K) (bn:(complex->complex)#num).
        if FST bn IN B
        then Re(qcoefficient (&1)
               ((s:K->(complex->complex)->complex->complex) j (FST bn))
               (SND bn))
        else &0`;
    `c:K->complex`] COMPLEX_RELATION_INTEGER) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; FST; SND] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:K`; `b:complex->complex`; `n:num`] THEN
      DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED] THEN
      USE_THEN "SB" (MP_TAC o SPECL [`j:K`; `b:complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP ZQEXP_QCOEFF o
                 CONJUNCT2) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RE_CX];
      ALL_TAC] THEN
    CONJ_TAC THENL [EXISTS_TAC `j0:K` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`b:complex->complex`; `n:num`] THEN
    ASM_CASES_TAC `(b:complex->complex) IN B` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC;
      REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0; VSUM_0]] THEN
    TRANS_TAC EQ_TRANS
     `vsum J (\j. (c:K->complex) j *
                 qcoefficient (&1)
                   ((s:K->(complex->complex)->complex->complex) j b) n)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN AP_TERM_TAC THEN
      USE_THEN "SB" (MP_TAC o SPECL [`j:K`; `b:complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP ZQEXP_QCOEFF o
                 CONJUNCT2) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[RE_CX];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\j:K. (s:K->(complex->complex)->complex->complex) j b`;
                   `c:K->complex`; `J:K->bool`] QCOEFF_VSUM_QEXP1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
      USE_THEN "SB" (MP_TAC o SPECL [`j:K`; `b:complex->complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MESON_TAC[ZQEXP_IFF_QCOEFF];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `qcoefficient (&1) (\z. vsum J (\j. (c:K->complex) j *
                 (s:K->(complex->complex)->complex->complex) j b z)) =
      qcoefficient (&1) (\z. Cx(&0))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "C'" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      SIMP_TAC[QCOEFF_CONST; REAL_LT_01; COND_ID]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:K->real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `j1:K` STRIP_ASSUME_TAC)
      (LABEL_TAC "M")))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_PAIR_THM; FST; SND]) THEN
  SUBGOAL_THEN
   `!b z. b IN B /\ z IN upper_halfplane
          ==> vsum J (\j. Cx((m:K->real) j) *
                          (s:K->(complex->complex)->complex->complex) j b z) =
              Cx(&0)`
  (LABEL_TAC "Z") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPEC `\z. vsum J (\j. Cx((m:K->real) j) *
                     (s:K->(complex->complex)->complex->complex) j b z)`
      QCOEFF_ZERO_QEXP1) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [SUBGOAL_THEN
       `!j. j IN J
            ==> qexp1 ((s:K->(complex->complex)->complex->complex) j b) /\
                !n. Cx(Re(qcoefficient (&1) (s j b) n)) =
                    qcoefficient (&1) (s j b) n`
      ASSUME_TAC THENL
       [X_GEN_TAC `j:K` THEN DISCH_TAC THEN
        USE_THEN "SB" (MP_TAC o SPECL [`j:K`; `b:complex->complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[ZQEXP_IFF_QCOEFF] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[RE_CX];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`\j:K. (s:K->(complex->complex)->complex->complex) j b`;
                     `\j:K. Cx((m:K->real) j)`; `J:K->bool`]
        QCOEFF_VSUM_QEXP1) THEN
      MP_TAC(ISPECL [`\j:K. (s:K->(complex->complex)->complex->complex) j b`;
                     `\j:K. Cx((m:K->real) j)`; `J:K->bool`] QEXP1_VSUM) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `n:num` THEN
      TRANS_TAC EQ_TRANS
       `vsum J (\j:K. Cx((m:K->real) j) *
             Cx(Re(qcoefficient (&1)
                  ((s:K->(complex->complex)->complex->complex) j b) n)))` THEN
      CONJ_TAC THENL [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM CX_MUL; VSUM_CX; CX_INJ] THEN
      USE_THEN "M" (MP_TAC o SPECL [`b:complex->complex`; `n:num`]) THEN
      REWRITE_TAC[ASSUME `(b:complex->complex) IN B`];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "I" (MP_TAC o SPEC `\j:K. int_of_real((m:K->real) j)`) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ ~q ==> ~(p ==> q)`) THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `j1:K` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((m:K->real) j1 = &0)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `integer((m:K->real) j1)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[int_tybij] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[int_of_num_th]] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (gamma0_hecke_subring N Q) J
     (\j. ring_mul (gamma0_hecke_subring N Q)
            (ring_of_int (gamma0_hecke_subring N Q)
               (int_of_real((m:K->real) j)))
            (heckerest N
               ((s:K->(complex->complex)->complex->complex) j)))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `Q:((complex->complex)->complex->complex)->bool`;
                 `\j:K. int_of_real((m:K->real) j)`;
                 `s:K->(complex->complex)->complex->complex`; `J:K->bool`]
    GAMMA0_HECKE_SUBRING_SUM_INT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GAMMA0_HECKE_SUBRING_CLAUSES] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM HECKEREST_ZERO] THEN
  REWRITE_TAC[HECKEREST_EQ] THEN
  MAP_EVERY X_GEN_TAC [`f:complex->complex`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "S" (MP_TAC o SPEC `f:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:(complex->complex)->complex`) THEN
  TRANS_TAC EQ_TRANS
   `vsum J (\j:K. Cx((m:K->real) j) *
       vsum B (\b. (d:(complex->complex)->complex) b *
                   (s:K->(complex->complex)->complex->complex) j b z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:K` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN BINOP_TAC THENL
     [AP_TERM_TAC THEN ASM_SMT_TAC[int_tybij]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `(s:K->(complex->complex)->complex->complex) j
        (\w. vsum B (\b. (d:(complex->complex)->complex) b * b w)) z` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`N:num`; `(s:K->(complex->complex)->complex->complex) j`]
        HECKEOPS_UHP_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL
             [`{f:complex->complex | cusp_form 2 (congruence_subgroup_0 N) f}`;
                     `{s:(complex->complex)->complex->complex | heckeops N s}`;
                     `\s:(complex->complex)->complex->complex. s`;
                     `(s:K->(complex->complex)->complex->complex) j`;
                     `\b:complex->complex. b`;
                     `d:(complex->complex)->complex`;
                     `B:(complex->complex)->bool`; `z:complex`]
        OPFAM_VSUM) THEN
      ASM_SIMP_TAC[OPFAM_HECKEOPS; FSPACE_CUSP_GAMMA0; IN_ELIM_THM]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `b:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  TRANS_TAC EQ_TRANS
   `(d:(complex->complex)->complex) b *
    vsum J (\j:K. Cx((m:K->real) j) *
                  (s:K->(complex->complex)->complex->complex) j b z)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    USE_THEN "Z" (MP_TAC o SPECL [`b:complex->complex`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The q-expansion pairing: a(n) of a cusp form is a(1) of its image under a *)
(* member of heckeops N, so the pairing (x,f) |-> a(1) of x f between the    *)
(* Hecke ring and S_2(Gamma0(N)) is nondegenerate on both sides, and a       *)
(* normalized eigenform is determined by its eigenvalues (multiplicity one). *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_HECKEOPS_QCOEFF = prove
 (`!N n. ~(N = 0) /\ ~(n = 0)
         ==> ?s. heckeops N s /\
                 !f. cusp_form 2 (congruence_subgroup_0 N) f
                     ==> qcoefficient (&1) f n = qcoefficient (&1) (s f) 1`,
  GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "W") THEN STRIP_TAC THEN
  ASM_CASES_TAC `coprime(n:num,N)` THENL
   [EXISTS_TAC `hecke n 2` THEN ASM_SIMP_TAC[HECKEOPS_HECKE] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`N:num`; `n:num`; `2`; `f:complex->complex`]
      HECKE_QCOEFF_GAMMA0) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[heckecoeff; DIVIDES_ONE] THEN
    SUBGOAL_THEN `{a:num | a divides n /\ a = 1} = {1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN MESON_TAC[DIVIDES_1];
      ALL_TAC] THEN
    REWRITE_TAC[VSUM_SING; DIV_1; MULT_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[COMPLEX_POW_1; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  UNDISCH_TAC `~coprime(n:num,N)` THEN REWRITE_TAC[COPRIME_PRIME_EQ] THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  UNDISCH_TAC `(p:num) divides n` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(m = 0) /\ m < p * m` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(p * m = 0)` THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
    UNDISCH_TAC `~(m = 0)` THEN
    REWRITE_TAC[ARITH_RULE `m < p * m <=> 1 * m < p * m`] THEN
    REWRITE_TAC[LT_MULT_RCANCEL] THEN ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "W" (MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(complex->complex)->complex->complex`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\f:complex->complex. (s:(complex->complex)->complex->complex)
                                      (uop p 2 f)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKEOPS_COMPOSE THEN ASM_SIMP_TAC[HECKEOPS_UOP; ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `uop p 2 f`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[UOP_MODULAR_FORM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`N:num`; `p:num`; `2`; `f:complex->complex`]
    UOP_QCOEFF_GAMMA0) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH]);;

let HECKEREL_PSTAB = prove
 (`!M k p (a:num->complex) al be.
        heckerel (chi_0 M) k a /\ a 1 = Cx(&1) /\ prime p /\
        ~(p divides M) /\ al + be = a p /\ al * be = Cx(&p) pow (k - 1)
        ==> heckerel (chi_0 (M * p)) k
              (\n. a n - be * (if p divides n then a(n DIV p) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `chi_0 M p = Cx(&1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[chi_0; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "mul") (LABEL_TAC "rec") o
    GEN_REWRITE_RULE I [heckerel]) THEN
  ABBREV_TAC
   `b = \n. (a:num->complex) n -
            be * (if p divides n then a(n DIV p) else Cx(&0))` THEN
  SUBGOAL_THEN
   `b 1 = Cx(&1) /\ b p = al /\
    (!n. ~(p divides n) ==> b n = (a:num->complex) n) /\
    (!j. b(p * p * p EXP j) = al * b(p * p EXP j)) /\
    (!d n. coprime(p * d,n) ==> b((p * d) * n) = b(p * d) * b n)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_ONE; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
      ASM_SIMP_TAC[DIVIDES_REFL; DIV_REFL] THEN
      UNDISCH_TAC `al + be = (a:num->complex) p` THEN CONV_TAC COMPLEX_RING;
      SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
      X_GEN_TAC `j:num` THEN
      ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT] THEN
      USE_THEN "rec" (MP_TAC o SPECL [`p:num`; `SUC j`]) THEN
      REWRITE_TAC[ARITH_RULE `1 <= SUC j`; GSYM ADD1; EXP; SUC_SUB1] THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `al + be = (a:num->complex) p` THEN
      UNDISCH_TAC `al * be = Cx(&p) pow (k - 1)` THEN CONV_TAC COMPLEX_RING;
      MAP_EVERY X_GEN_TAC [`d:num`; `n:num`] THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [COPRIME_LMUL]) THEN
      SUBGOAL_THEN `~((p:num) divides n)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
      SUBGOAL_THEN `((p:num) * d) * n = p * (d * n)` SUBST1_TAC THENL
       [REWRITE_TAC[MULT_ASSOC]; ALL_TAC] THEN
      ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL; DIV_MULT;
                   COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO] THEN
      USE_THEN "mul" (fun th ->
        REWRITE_TAC[REWRITE_RULE[GSYM MULT_ASSOC]
                     (MATCH_MP th (ASSUME `coprime(p * d:num,n)`));
                    MATCH_MP th (ASSUME `coprime(d:num,n)`)]) THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[heckerel] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(p:num) divides m` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `(p:num) divides n` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
        REWRITE_RULE[divides]) THEN
      SUBST1_TAC(SPECL [`m:num`; `p * d:num`] MULT_SYM) THEN
      SUBST1_TAC(ISPECL [`(b:num->complex) m`; `(b:num->complex)(p * d)`]
        COMPLEX_MUL_SYM) THEN
      ASM_SMT_TAC[COPRIME_SYM];
      ASM_SIMP_TAC[PRIME_DIVPROD_EQ]];
    MAP_EVERY X_GEN_TAC [`q:num`; `r:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `q:num = p` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [LE_EXISTS]) THEN
      REWRITE_TAC[ARITH_RULE `(1 + j) + 1 = SUC(SUC j)`;
                  ARITH_RULE `1 + j = SUC j`; SUC_SUB1; EXP] THEN
      ASM_SIMP_TAC[chi_0; PRIME_COPRIME_EQ; DIVIDES_LMUL; DIVIDES_REFL;
                   COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO];
      SUBGOAL_THEN `!i. ~(p divides q EXP i)` ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
      SUBGOAL_THEN `~((p:num) divides q)` ASSUME_TAC THENL
       [ASM_SMT_TAC[DIVIDES_PRIME_PRIME]; ALL_TAC] THEN
      SUBGOAL_THEN `chi_0 (M * p) q = chi_0 M q` SUBST1_TAC THENL
       [REWRITE_TAC[chi_0; COPRIME_RMUL] THEN
        ASM_SMT_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME];
        ALL_TAC] THEN
      ASM_SIMP_TAC[]]]);;

let GAMMA0_NORMALIZED_EIGENFORM_LEVEL_MUL = prove
 (`!M k p (f:complex->complex).
     ~(M = 0) /\ prime p /\ gamma0_normalized_eigenform M k f
     ==> ?g. gamma0_normalized_eigenform (M * p) k g /\
             !n. ~(p divides n)
                 ==> qcoefficient (&1) g n = qcoefficient (&1) f n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gamma0_normalized_eigenform] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(p = 1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ; PRIME_1]; ALL_TAC] THEN
  SUBGOAL_THEN `~(M * p = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form k (congruence_subgroup_0 (M * p))
      (f:complex->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_GAMMA0_MONO THEN EXISTS_TAC `M:num` THEN
    ASM_SIMP_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `(p:num) divides M` THENL
   [EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `chi_0 (M * p) = chi_0 M` (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM; chi_0] THEN X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `x:num` SUBST_ALL_TAC o
      REWRITE_RULE[divides]) THEN
    REWRITE_TAC[COPRIME_RMUL] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  ABBREV_TAC
   `s = csqrt(qcoefficient (&1) f p pow 2 - Cx(&4) * Cx(&p) pow (k - 1))` THEN
  SUBGOAL_THEN
   `s pow 2 = qcoefficient (&1) f p pow 2 - Cx(&4) * Cx(&p) pow (k - 1)`
  ASSUME_TAC THENL [EXPAND_TAC "s" THEN REWRITE_TAC[CSQRT]; ALL_TAC] THEN
  ABBREV_TAC `al = (qcoefficient (&1) f p + s) / Cx(&2)` THEN
  ABBREV_TAC `be = (qcoefficient (&1) f p - s) / Cx(&2)` THEN
  SUBGOAL_THEN
   `al + be = qcoefficient (&1) f p /\ al * be = Cx(&p) pow (k - 1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["al"; "be"] THEN
    UNDISCH_TAC
     `s pow 2 = qcoefficient (&1) f p pow 2 - Cx(&4) * Cx(&p) pow (k - 1)` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form k (congruence_subgroup_0 (M * p))
       (\z. (f:complex->complex)(Cx(&p) * z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_DILATE_DIVIDES THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form k (congruence_subgroup_0 (M * p))
       (\z. be * (f:complex->complex)(Cx(&p) * z))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num`; `congruence_subgroup_0 (M * p)`; `be:complex`;
                   `\z. (f:complex->complex)(Cx(&p) * z)`] CUSP_FORM_CMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. f z - be * f(Cx(&p) * z)) =
    \n. qcoefficient (&1) f n -
        be * (if p divides n then qcoefficient (&1) f (n DIV p) else Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:num`; `M * p:num`; `f:complex->complex`;
                   `\z. be * (f:complex->complex)(Cx(&p) * z)`]
                  QCOEFF_GAMMA0_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `M * p:num`; `be:complex`;
                   `\z. (f:complex->complex)(Cx(&p) * z)`]
                  QCOEFF_GAMMA0_CMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:num`; `M:num`; `p:num`; `f:complex->complex`]
                  QCOEFF_DILATE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\z. (f:complex->complex) z - be * f(Cx(&p) * z)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_SUB THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[DIVIDES_ONE; COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO];
    MATCH_MP_TAC HECKEREL_PSTAB THEN EXISTS_TAC `al:complex` THEN
    ASM_REWRITE_TAC[ETA_AX];
    SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]]);;

let GAMMA0_NORMALIZED_EIGENFORM_LEVEL_DIVIDES = prove
 (`!(M:num) (N:num) (k:num) (f:complex->complex).
     ~(N = 0) /\ M divides N /\ gamma0_normalized_eigenform M k f
     ==> ?g. gamma0_normalized_eigenform N k g /\
             !n:num. coprime(n,N)
                 ==> qcoefficient (&1) g n = qcoefficient (&1) f n`,
  SUBGOAL_THEN
   `!t:num. ~(t = 0)
       ==> !(M:num) (k:num) (f:complex->complex).
             ~(M = 0) /\ gamma0_normalized_eigenform M k f
             ==> ?g. gamma0_normalized_eigenform (M * t) k g /\
                     !n:num. coprime(n,t)
                         ==> qcoefficient (&1) g n = qcoefficient (&1) f n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRIME_FACTOR_INDUCT THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES; ARITH_EQ] THEN MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `t:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`M:num`; `k:num`; `f:complex->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`M:num`; `k:num`; `p:num`; `f:complex->complex`]
      GAMMA0_NORMALIZED_EIGENFORM_LEVEL_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g1:complex->complex` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`M * p:num`; `k:num`; `g1:complex->complex`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `g:complex->complex` THEN
    ONCE_REWRITE_TAC[MULT_ASSOC] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[COPRIME_RMUL] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `qcoefficient (&1) (g1:complex->complex) n` THEN
    ASM_MESON_TAC[COPRIME_SYM; PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC o
    REWRITE_RULE[divides]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`M:num`; `k:num`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  MESON_TAC[COPRIME_RMUL]);;

the_interface := mf_heckeintegral_saved_interface;;
