(* ========================================================================= *)
(* The operators U_q and T_q on the part of a system of Hecke eigenvalues in *)
(* the parabolic cohomology of Gamma_0(L) over a field of characteristic 0.  *)
(*                                                                           *)
(* Let L >= 1, sp a finite set that holds the primes dividing L, f0 a        *)
(* normalized newform of weight 2 and level M0 | L, rk a field of            *)
(* characteristic 0 and e a monomorphism into rk of the ring R0 generated    *)
(* by the a_l(f0), l prime outside sp, with e(a_l(f0)) = c l. Write top for  *)
(* group_carrier(unit_group(integer_mod_ring L)). The part of the system is  *)
(* the set of the classes z in period_parabolic_homs                         *)
(* (cohcarrier_gamma_h L top) (ring_module rk) with T_l z = c l z for all    *)
(* primes l outside sp (T_l = cohcarrier_hecke_t L top l; U_q is the same    *)
(* operator at a prime q dividing L). The theorems, for a prime q:           *)
(*   ML_DSCALAR  q | M0, q^2 not | L: U_q = a_q(f0) = 1 or -1 on the part.   *)
(*   ML_DQUAD    q || L, q not | M0: U_q^2 - a U_q + q = 0 on the part,      *)
(*               a^2 <> (q + 1)^2.                                           *)
(*   ML_DGOOD    q not | L: T_q = a on the part; a is tied to a_q(f0),       *)
(*               which is a quotient of elements of R0.                      *)
(*   ML_DCUBIC   q^2 || L: U_q^3 + b U_q = a U_q^2 on the part, a integral   *)
(*               over the integers; b = q, -1 or 1 as q does not divide M0,  *)
(*               divides it once, or twice.                                  *)
(* (The multiplicity statement ML_DMULT of the same family is not proved     *)
(* here; section 7 keeps lemmas for it.)                                     *)
(*                                                                           *)
(* How the proofs go.                                                        *)
(* 1. Over the complex numbers the part has the basis w d s of               *)
(*    ML_ES_DILATE_BASIS (FLT/ml_aut_esbasis.ml), d a divisor of             *)
(*    n0 = L DIV M0. In coefficients c d s the operator U_q is (section 3,   *)
(*    MLMU_C_COEFFICIENTS)                                                   *)
(*      c' e s = [q not | e] a_q c e s + [e q | n0] c (e q) s                *)
(*               - [q | e, q not | e DIV q, q not | M0] q c (e DIV q) s,     *)
(*    and the relations are arithmetic of this formula for one slot s        *)
(*    (MLMU_SHIFT_SCALAR, _QUAD, _QUAD2, _CUBIC), read on the classes in     *)
(*    MLMU_C_SCALAR, MLMU_C_QUAD, MLMU_C_CUBIC. For T_q at a prime q not     *)
(*    dividing L the forms are used directly (MLMU_C_GOOD).                  *)
(* 2. Coordinates (section 1). A Z-basis b 1, ..., b n of the integer        *)
(*    parabolic homs gives coordinates of the parabolic homs over every      *)
(*    field of characteristic 0 (PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST), and  *)
(*    T_t of a class with coordinates x is a combination with the same x of  *)
(*    the values of T_t (b i) (section 2, MLMU_HECKE_T_COMB,                 *)
(*    MLMU_CLASS_ROWS). So "z is in the part" and each relation above are    *)
(*    linear conditions on x with coefficients in a field kf that maps to    *)
(*    the complex numbers and to rk.                                         *)
(* 3. The field kf is the field of fractions of R0, with uc extending the    *)
(*    inclusion and ur extending e (section 4, MLMU_DESCENT_DATA). The       *)
(*    predicate mlmu_descent packages kf, uc, ur, the eigenvalues in kf and  *)
(*    the basis b.                                                           *)
(* 4. Descent (the first section and section 5). A linear                    *)
(*    equation with coefficients in kf that holds on the solutions of a      *)
(*    linear system over kf read in one extension field holds on its         *)
(*    solutions in any other (MLMU_RELATION_TRANSFER: an echelon form over   *)
(*    kf, MLMU_ECHELON, describes the solutions in every extension,          *)
(*    MLMU_SOLUTIONS_MONOMORPHIC_IMAGE, by FUNCTIONS_INDEPENDENT_            *)
(*    MONOMORPHIC_IMAGE). Hence a relation on the part over the complex      *)
(*    numbers with coefficients uc v holds on the part over rk with the      *)
(*    coefficients ur v (MLMU_ROW_TRANSFER; MLMU_SCALAR_TRANSFER,            *)
(*    MLMU_QUAD_TRANSFER, MLMU_CUBIC_TRANSFER).                              *)
(* 5. The scalars. a_q(f0) is uc of an element of kf for every prime q not   *)
(*    dividing M0 (MLMU_COEFF_RATIONAL: at the level M0 the operator T_q is  *)
(*    the scalar a_q(f0) on a nonzero class with coordinates in kf); the     *)
(*    bound |a_q(f0)| < q + 1 and integrality pass along uc and ur           *)
(*    (MLMU_BOUND_TRANSFER, MLMU_INTEGRAL_TRANSFER).                         *)
(*                                                                           *)
(* The first section holds general lemmas, free of modular notions. Further  *)
(* general lemmas: MLMU_PARABOLIC_SUBMODULE, _OPS, _VALUES, MLMU_INT_BASIS,  *)
(* MLMU_COORDINATES, MLMU_RING_SUM_COMB, MLMU_HECKE_T_VALUES,                *)
(* MLMU_HECKE_T_COMB, MLMU_H1_QUAD_POINTWISE and MLMU_INTEGRAL_TRANSFER.     *)
(* ========================================================================= *)
(* Pruned for this repository: 60 of the 62 theorems of this file are kept.  *)

let ml_aut_mult_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_esbasis.ml";;
type_invention_error := true;;

let ml_aut_mult_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two tactic helpers. MLMU_ASM lbl tms ttac: the labelled assumption lbl,   *)
(* an implication under universal quantifiers, is specialized to tms, its    *)
(* antecedent is proved by rewriting with the assumptions and the consequent *)
(* is passed to ttac. MLMU_SPLIT_LAST ttac: the conjuncts of a theorem but   *)
(* the last are assumed and the last is passed on as a theorem (it is kept   *)
(* out of the assumptions where the simplifier would use it as a rewrite of  *)
(* every term x i).                                                          *)
(* ------------------------------------------------------------------------- *)

let MLMU_ASM lbl tms ttac =
  USE_THEN lbl (fun th ->
    MP_TAC(SPECL tms th) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN ttac]);;

let MLMU_SPLIT_LAST (ttac:thm_tactic) :thm_tactic =
  fun th -> let cs = CONJUNCTS th in
            MAP_EVERY ASSUME_TAC (butlast cs) THEN ttac (last cs);;

(* ========================================================================= *)
(* Linear systems over a field and a field monomorphism.                     *)
(* In the style of the FUNCTIONS_INDEPENDENT theorems of                     *)
(* Library/vectorspaces.ml: a system is a set rw of rows r, functions on a   *)
(* finite index set ix with values in a field k; x solves it when the sum    *)
(* over ix of x i * r i is 0 for every row r of rw, and for a homomorphism   *)
(* u into another field the system is read through u.                        *)
(* ========================================================================= *)

let MLMU_SUM_COMB = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) (ix:N->bool) (pv:N->bool)
    (y:N->C) (w:N->N->K) (r:N->K).
        ring_homomorphism(k,fl) u /\ FINITE ix /\ FINITE pv /\
        (!j. j IN pv ==> y j IN ring_carrier fl) /\
        (!j i. j IN pv /\ i IN ix ==> w j i IN ring_carrier k) /\
        (!i. i IN ix ==> r i IN ring_carrier k)
        ==> ring_sum fl ix
              (\i. ring_mul fl
                    (ring_sum fl pv (\j. ring_mul fl (y j) (u(w j i))))
                    (u(r i))) =
            ring_sum fl pv
              (\j. ring_mul fl (y j)
                    (u(ring_sum k ix (\i. ring_mul k (w j i) (r i)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!j i. j IN pv /\ i IN ix
           ==> (u:K->C)((w:N->N->K) j i) IN ring_carrier fl) /\
    (!i. i IN ix ==> u((r:N->K) i) IN ring_carrier fl)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k:K ring` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum fl ix
      (\i. ring_sum fl pv
            (\j. ring_mul fl ((y:N->C) j)
                  (ring_mul fl ((u:K->C)(w j (i:N))) (u((r:N->K) i)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`fl:C ring`; `\j:N. ring_mul fl ((y:N->C) j) ((u:K->C)(w j (i:N)))`;
      `(u:K->C)((r:N->K) i)`; `pv:N->bool`] RING_SUM_RMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:N` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fl:C ring`;
    `\(i:N) (j:N). ring_mul fl ((y:N->C) j)
                    (ring_mul fl ((u:K->C)(w j i)) (u((r:N->K) i)))`;
    `ix:N->bool`; `pv:N->bool`] RING_SUM_SWAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:N` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:K ring`; `fl:C ring`; `u:K->C`; `ix:N->bool`;
                 `(w:N->N->K) j`; `r:N->K`] RING_HOMOMORPHISM_SUM_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`fl:C ring`;
    `\i:N. ring_mul fl ((u:K->C)(w (j:N) i)) (u((r:N->K) i))`;
    `(y:N->C) j`; `ix:N->bool`] RING_SUM_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[]]);;

(* The solutions of a system over a field have a basis in echelon form:      *)
(* there are a set pv of indices and solutions w j, j in pv, with            *)
(* w j j' = 1 if j' = j and 0 if not (j, j' in pv), and a solution that      *)
(* vanishes on pv is zero. (pv is a set of least cardinality with the last   *)
(* property.)                                                                *)

let MLMU_ECHELON = prove
 (`!(k:K ring) (ix:N->bool) (rw:(N->K)->bool).
        field k /\ FINITE ix /\
        (!r i. r IN rw /\ i IN ix ==> r i IN ring_carrier k)
        ==> ?pv (w:N->N->K).
              pv SUBSET ix /\
              (!j i. j IN pv /\ i IN ix ==> w j i IN ring_carrier k) /\
              (!j r. j IN pv /\ r IN rw
                     ==> ring_sum k ix (\i. ring_mul k (w j i) (r i)) =
                         ring_0 k) /\
              (!j j'. j IN pv /\ j' IN pv
                      ==> w j j' = if j' = j then ring_1 k else ring_0 k) /\
              (!x. (!i. i IN ix ==> x i IN ring_carrier k) /\
                   (!r. r IN rw
                        ==> ring_sum k ix (\i. ring_mul k (x i) (r i)) =
                            ring_0 k) /\
                   (!j. j IN pv ==> x j = ring_0 k)
                   ==> !i. i IN ix ==> x i = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\m. ?pv:N->bool.
          (pv SUBSET ix /\
           !x:N->K.
              (!i. i IN ix ==> x i IN ring_carrier k) /\
              (!r. r IN rw
                   ==> ring_sum k ix (\i. ring_mul k (x i) (r i)) =
                       ring_0 k) /\
              (!j. j IN pv ==> x j = ring_0 k)
              ==> !i. i IN ix ==> x i = ring_0 k) /\
          CARD pv = m` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> ((p <=> q) ==> r)`) THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`CARD(ix:N->bool)`; `ix:N->bool`] THEN
    REWRITE_TAC[SUBSET_REFL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 MP_TAC
    (LABEL_TAC "min"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `pv:N->bool` (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) (SUBST_ALL_TAC o SYM))) THEN
  DISCH_THEN(fun good ->
  SUBGOAL_THEN `FINITE(pv:N->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ix:N->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:N. j IN pv ==> j IN ix` (LABEL_TAC "sub") THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN pv
        ==> ?x:N->K.
               (!i. i IN ix ==> x i IN ring_carrier k) /\
               (!r. r IN rw
                    ==> ring_sum k ix (\i. ring_mul k (x i) (r i)) =
                        ring_0 k) /\
               (!j'. j' IN pv /\ ~(j' = j) ==> x j' = ring_0 k) /\
               ~(x j = ring_0 k)`
  (X_CHOOSE_THEN `xs:N->N->K` (LABEL_TAC "x") o
   REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `j:N` THEN DISCH_TAC THEN
    REMOVE_THEN "min" (MP_TAC o SPEC `CARD(pv DELETE (j:N))`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CARD_DELETE] THEN
      MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> n - 1 < n`) THEN
      ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `j:N` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `pv DELETE (j:N)`) THEN
    REWRITE_TAC[IN_DELETE] THEN
    SUBGOAL_THEN `(pv DELETE (j:N)) SUBSET ix`
     (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `pv:N->bool` THEN
      ASM_REWRITE_TAC[DELETE_SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:N->K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (X_CHOOSE_THEN `i0:N` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((y:N->K) i0 = ring_0 k)` THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `y:N->K` good) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `j':N` THEN DISCH_TAC THEN
      ASM_CASES_TAC `j':N = j` THEN ASM_SIMP_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`pv:N->bool`;
    `\(j:N) (i:N). ring_mul k (ring_inv k ((xs:N->N->K) j j)) (xs j i)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`j:N`; `i:N`] THEN STRIP_TAC THEN
    MLMU_ASM "x" [`j:N`] STRIP_ASSUME_TAC THEN
    MLMU_ASM "sub" [`j:N`] ASSUME_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV];
    MAP_EVERY X_GEN_TAC [`j:N`; `r:N->K`] THEN STRIP_TAC THEN
    MLMU_ASM "x" [`j:N`] STRIP_ASSUME_TAC THEN
    MLMU_ASM "sub" [`j:N`] ASSUME_TAC THEN
    SUBGOAL_THEN `ring_inv k ((xs:N->N->K) j j) IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul k (ring_inv k ((xs:N->N->K) j j))
        (ring_sum k ix (\i. ring_mul k (xs j i) ((r:N->K) i)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:K ring`; `\i:N. ring_mul k ((xs:N->N->K) j i) ((r:N->K) i)`;
        `ring_inv k ((xs:N->N->K) j j)`; `ix:N->bool`] RING_SUM_LMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO]];
    MAP_EVERY X_GEN_TAC [`j:N`; `j':N`] THEN STRIP_TAC THEN
    MLMU_ASM "x" [`j:N`] STRIP_ASSUME_TAC THEN
    MLMU_ASM "sub" [`j:N`] ASSUME_TAC THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIELD_MUL_LINV THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_INV]];
    ACCEPT_TAC good]));;

(* Under a monomorphism u into a field fl the echelon solutions u o w j,     *)
(* j in pv, span the solutions over fl of the system read through u: a       *)
(* solution y is the sum of the y j * u(w j i). (The functions r |-> r i on  *)
(* the rows, i outside pv, are independent over k, hence over fl:            *)
(* FUNCTIONS_INDEPENDENT_MONOMORPHIC_IMAGE.)                                 *)

let MLMU_SOLUTIONS_MONOMORPHIC_IMAGE = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) (ix:N->bool) (rw:(N->K)->bool)
    pv (w:N->N->K).
        field k /\ field fl /\ ring_monomorphism(k,fl) u /\ FINITE ix /\
        (!r i. r IN rw /\ i IN ix ==> r i IN ring_carrier k) /\
        pv SUBSET ix /\
        (!j i. j IN pv /\ i IN ix ==> w j i IN ring_carrier k) /\
        (!j r. j IN pv /\ r IN rw
               ==> ring_sum k ix (\i. ring_mul k (w j i) (r i)) = ring_0 k) /\
        (!j j'. j IN pv /\ j' IN pv
                ==> w j j' = if j' = j then ring_1 k else ring_0 k) /\
        (!x. (!i. i IN ix ==> x i IN ring_carrier k) /\
             (!r. r IN rw
                  ==> ring_sum k ix (\i. ring_mul k (x i) (r i)) = ring_0 k) /\
             (!j. j IN pv ==> x j = ring_0 k)
             ==> !i. i IN ix ==> x i = ring_0 k)
        ==> !y. (!i. i IN ix ==> y i IN ring_carrier fl) /\
                (!r. r IN rw
                     ==> ring_sum fl ix (\i. ring_mul fl (y i) (u(r i))) =
                         ring_0 fl)
                ==> !i. i IN ix
                        ==> y i = ring_sum fl pv
                                   (\j. ring_mul fl (y j) (u(w j i)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MLMU_SPLIT_LAST (fun good ->
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(k,fl) (u:K->C)`)) THEN
  SUBGOAL_THEN `FINITE(pv:N->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ix:N->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:N. j IN pv ==> j IN ix` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:K->C)(ring_0 k) = ring_0 fl /\ u(ring_1 k) = ring_1 fl /\
    (!r i. r IN rw /\ i IN ix ==> u((r:N->K) i) IN ring_carrier fl) /\
    (!j i. j IN pv /\ i IN ix ==> u((w:N->N->K) j i) IN ring_carrier fl)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:N->C.
        (!i. i IN ix DIFF pv ==> a i IN ring_carrier fl) /\
        (!r. r IN rw
             ==> ring_sum fl (ix DIFF pv)
                   (\i. ring_mul fl (a i) ((u:K->C)(r i))) = ring_0 fl)
        ==> !i. i IN ix DIFF pv ==> a i = ring_0 fl`
  MP_TAC THENL
   [MP_TAC(REWRITE_RULE[] (ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `ix DIFF pv:N->bool`;
      `rw:(N->K)->bool`; `\(i:N) (r:N->K). r i`]
     FUNCTIONS_INDEPENDENT_MONOMORPHIC_IMAGE)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[FINITE_DIFF; IN_DIFF] THEN
    X_GEN_TAC `a:N->K` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "asol")) THEN
    MP_TAC(SPEC `\i:N. if i IN pv then ring_0 k else (a:N->K) i` good) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:N` THEN DISCH_TAC THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[RING_0];
        X_GEN_TAC `r:N->K` THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS
         `ring_sum k (ix DIFF pv)
            (\i:N. ring_mul k (if i IN pv then ring_0 k else a i)
                             ((r:N->K) i))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_SUPERSET THEN
          REWRITE_TAC[SUBSET_DIFF; IN_DIFF;
                      TAUT `a /\ ~(a /\ ~b) <=> a /\ b`] THEN
          X_GEN_TAC `i:N` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
          MLMU_ASM "asol" [`r:N->K`]
           (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
          MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[IN_DIFF]];
        SIMP_TAC[]];
      DISCH_TAC THEN X_GEN_TAC `i:N` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:N`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(fun inj ->
  X_GEN_TAC `y:N->C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ysol")) THEN
  SUBGOAL_THEN
   `!j'. j' IN pv
         ==> ring_sum fl pv
               (\j. ring_mul fl ((y:N->C) j) ((u:K->C)((w:N->N->K) j j'))) =
             y j'`
  (LABEL_TAC "f2") THENL
   [X_GEN_TAC `j':N` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum fl pv (\j:N. if j = j' then (y:N->C) j' else ring_0 fl)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:N` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      ASM_CASES_TAC `j:N = j'` THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC RING_MUL_RID THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[]];
      REWRITE_TAC[RING_SUM_DELTA] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN rw
        ==> ring_sum fl ix
              (\i. ring_mul fl
                    (ring_sum fl pv
                      (\j. ring_mul fl ((y:N->C) j)
                                      ((u:K->C)((w:N->N->K) j i))))
                    (u(r i))) = ring_0 fl`
  (LABEL_TAC "f3") THENL
   [X_GEN_TAC `r:N->K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `ix:N->bool`; `pv:N->bool`;
      `y:N->C`; `w:N->N->K`; `r:N->K`] MLMU_SUM_COMB) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS `ring_sum (fl:C ring) pv (\j:N. ring_0 fl)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:N` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RZERO];
      REWRITE_TAC[RING_SUM_0]];
    ALL_TAC] THEN
  X_GEN_TAC `i:N` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(i:N) IN pv` THENL
   [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC
   `\i:N. ring_sub fl ((y:N->C) i)
           (ring_sum fl pv
             (\j. ring_mul fl (y j) ((u:K->C)((w:N->N->K) j i))))` inj) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SIMP_TAC[IN_DIFF] THEN ASM_SIMP_TAC[RING_SUB; RING_SUM]; ALL_TAC] THEN
    X_GEN_TAC `r:N->K` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum fl ix
       (\i. ring_mul fl
             (ring_sub fl ((y:N->C) i)
               (ring_sum fl pv
                 (\j. ring_mul fl (y j) ((u:K->C)((w:N->N->K) j i)))))
             (u((r:N->K) i)))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
      REWRITE_TAC[SUBSET_DIFF; IN_DIFF;
                  TAUT `a /\ ~(a /\ ~b) <=> a /\ b`] THEN
      X_GEN_TAC `j':N` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_MUL_LZERO];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sub fl
       (ring_sum fl ix
         (\i. ring_mul fl ((y:N->C) i) ((u:K->C)((r:N->K) i))))
       (ring_sum fl ix
         (\i. ring_mul fl
               (ring_sum fl pv
                 (\j. ring_mul fl (y j) (u((w:N->N->K) j i))))
               (u(r i))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`fl:C ring`;
        `\i:N. ring_mul fl ((y:N->C) i) ((u:K->C)((r:N->K) i))`;
        `\i:N. ring_mul fl
               (ring_sum fl pv
                 (\j. ring_mul fl ((y:N->C) j) ((u:K->C)((w:N->N->K) j i))))
               (u((r:N->K) i))`;
        `ix:N->bool`] RING_SUM_SUB) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_SUM]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i':N` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB_RDISTRIB THEN
      ASM_SIMP_TAC[RING_SUM];
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUB_REFL THEN
      REWRITE_TAC[RING_0]];
    DISCH_THEN(MP_TAC o SPEC `i:N`) THEN ASM_REWRITE_TAC[IN_DIFF] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUM]]))));;

(* A linear equation with coefficients in k that holds for the solutions of  *)
(* the system over one field holds for its solutions over any other field    *)
(* (both receiving k by a monomorphism).                                     *)

let MLMU_RELATION_TRANSFER = prove
 (`!(k:K ring) (fa:A ring) (fb:B ring) (ua:K->A) (ub:K->B)
    (ix:N->bool) (rw:(N->K)->bool) (r0:N->K).
        field k /\ field fa /\ field fb /\
        ring_monomorphism(k,fa) ua /\ ring_monomorphism(k,fb) ub /\
        FINITE ix /\
        (!r i. r IN rw /\ i IN ix ==> r i IN ring_carrier k) /\
        (!i. i IN ix ==> r0 i IN ring_carrier k) /\
        (!y. (!i. i IN ix ==> y i IN ring_carrier fa) /\
             (!r. r IN rw
                  ==> ring_sum fa ix (\i. ring_mul fa (y i) (ua(r i))) =
                      ring_0 fa)
             ==> ring_sum fa ix (\i. ring_mul fa (y i) (ua(r0 i))) =
                 ring_0 fa)
        ==> !y. (!i. i IN ix ==> y i IN ring_carrier fb) /\
                (!r. r IN rw
                     ==> ring_sum fb ix (\i. ring_mul fb (y i) (ub(r i))) =
                         ring_0 fb)
                ==> ring_sum fb ix (\i. ring_mul fb (y i) (ub(r0 i))) =
                    ring_0 fb`,
  REPEAT GEN_TAC THEN DISCH_THEN(MLMU_SPLIT_LAST (LABEL_TAC "rel")) THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(k,fa) (ua:K->A)`)) THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(k,fb) (ub:K->B)`)) THEN
  SUBGOAL_THEN `(ub:K->B)(ring_0 k) = ring_0 fb` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `ix:N->bool`; `rw:(N->K)->bool`]
        MLMU_ECHELON) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pv:N->bool` (X_CHOOSE_THEN `w:N->N->K`
   (MLMU_SPLIT_LAST (fun good ->
  SUBGOAL_THEN `FINITE(pv:N->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `ix:N->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:N. j IN pv ==> j IN ix` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN pv
        ==> ring_sum k ix (\i. ring_mul k ((w:N->N->K) j i) (r0 i)) =
            ring_0 k`
  (LABEL_TAC "wr0") THENL
   [X_GEN_TAC `j:N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fa:A ring`; `ua:K->A`;
      `ring_sum k ix (\i. ring_mul k ((w:N->N->K) j i) ((r0:N->K) i))`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`k:K ring`; `fa:A ring`; `ua:K->A`; `ix:N->bool`;
                   `(w:N->N->K) j`; `r0:N->K`] RING_HOMOMORPHISM_SUM_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rel" (MP_TAC o SPEC `\i:N. (ua:K->A)((w:N->N->K) j i)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:N` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[];
      X_GEN_TAC `r:N->K` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `fa:A ring`; `ua:K->A`; `ix:N->bool`;
                     `(w:N->N->K) j`; `r:N->K`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `y:N->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ysol")) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `fb:B ring`; `ub:K->B`; `ix:N->bool`; `rw:(N->K)->bool`;
    `pv:N->bool`; `w:N->N->K`] MLMU_SOLUTIONS_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ACCEPT_TAC good; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:N->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun yexp ->
  TRANS_TAC EQ_TRANS
   `ring_sum fb ix
     (\i. ring_mul fb
           (ring_sum fb pv
             (\j. ring_mul fb ((y:N->B) j) ((ub:K->B)((w:N->N->K) j i))))
           (ub((r0:N->K) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC yexp THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `fb:B ring`; `ub:K->B`; `ix:N->bool`; `pv:N->bool`;
    `y:N->B`; `w:N->N->K`; `r0:N->K`] MLMU_SUM_COMB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum (fb:B ring) pv (\j:N. ring_0 fb)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:N` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_RZERO];
    REWRITE_TAC[RING_SUM_0]]))))));;

(* A sum in a group of functions with pointwise operations, at a point.     *)

let MLMU_GROUP_SUM_APPLY = prove
 (`!(gf:(P->R)group) (k:R ring) (dm:P->bool) (s:N->bool) (f:N->P->R) p.
        abelian_group gf /\
        group_id gf = RESTRICTION dm (\h. ring_0 k) /\
        (!x y. x IN group_carrier gf /\ y IN group_carrier gf
               ==> group_mul gf x y =
                   RESTRICTION dm (\h. ring_add k (x h) (y h))) /\
        (!x h. x IN group_carrier gf /\ h IN dm ==> x h IN ring_carrier k) /\
        FINITE s /\ (!i. i IN s ==> f i IN group_carrier gf) /\ p IN dm
        ==> group_sum gf s f p = ring_sum k s (\i. f i p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`gf:(P->R)group`; `ring_additive_group (k:R ring)`;
    `\x:P->R. x (p:P)`; `s:N->bool`; `f:N->P->R`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[ABELIAN_RING_ADDITIVE_GROUP; o_DEF] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                  RING_ADDITIVE_GROUP] THEN
      ASM_SIMP_TAC[RESTRICTION];
      ASM_SIMP_TAC[FINITE_RESTRICT]];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP]]);;

(* ========================================================================= *)
(* 1. COORDINATES. The parabolic homs of a subgroup G of SL2(Z) into a ring  *)
(* k are a module with pointwise operations (as in the proof of              *)
(* PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST, whose lemmas on this are local).    *)
(* A Z-basis b 1, ..., b n of the integer parabolic homs of Gamma_0(L)       *)
(* gives coordinates over every field of characteristic 0: the class of x    *)
(* is the function h |-> sum of x i * b i h.                                 *)
(* ========================================================================= *)

let MLMU_PARABOLIC_SUBMODULE = prove
 (`!G (k:R ring).
        G subgroup_of special_linear_group integer_ring
        ==> submodule k (product_module G (\x:int^2^2. ring_module k))
             (period_parabolic_homs G (ring_module k))`,
  let phm = prove
   (`!(H:A group) (k:R ring) (P:A->bool).
       submodule k (product_module (group_carrier H) (\x:A. ring_module k))
        {f | f IN EXTENSIONAL (group_carrier H) /\
             group_homomorphism (H,FST(ring_module k)) f /\
             !x. x IN group_carrier H /\ P x
                 ==> f x = group_id(FST(ring_module k))}`,
    REPEAT GEN_TAC THEN REWRITE_TAC[product_module; ring_module] THEN
    SIMP_TAC[submodule; subgroup_of; PRODUCT_GROUP; FST; SND;
             RING_ADDITIVE_GROUP; GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
             IN_ELIM_THM; IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
             RESTRICTION; GROUP_MUL] THEN
    REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL] THEN
    FIRST [W(fun (_,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[];
           FIRST_ASSUM(ACCEPT_TAC o REWRITE_RULE[IN]);
           SIMP_TAC[RING_ADD_LZERO; RING_0; RING_NEG_0; RING_MUL_RZERO]]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated (special_linear_group integer_ring)
                   (G:int^2^2->bool)`; `k:R ring`;
                 `\x:int^2^2. ring_matrix_trace integer_ring x pow 2 = &4`]
    phm) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP th]) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; EXTENSION;
              IN_ELIM_THM]);;

let MLMU_PARABOLIC_OPS = prove
 (`!G (k:R ring).
        G subgroup_of special_linear_group integer_ring
        ==> module k
             (subgroup_generated
               (FST(product_module G (\x:int^2^2. ring_module k)))
               (period_parabolic_homs G (ring_module k)),
              SND(product_module G (\x:int^2^2. ring_module k))) /\
            group_carrier
             (subgroup_generated
               (FST(product_module G (\x:int^2^2. ring_module k)))
               (period_parabolic_homs G (ring_module k))) =
            period_parabolic_homs G (ring_module k) /\
            (!f f'. group_mul
                     (subgroup_generated
                       (FST(product_module G (\x:int^2^2. ring_module k)))
                       (period_parabolic_homs G (ring_module k))) f f' =
                    RESTRICTION G (\x. ring_add k (f x) (f' x))) /\
            group_id
             (subgroup_generated
               (FST(product_module G (\x:int^2^2. ring_module k)))
               (period_parabolic_homs G (ring_module k))) =
            RESTRICTION G (\x. ring_0 k) /\
            (!c f. SND(product_module G (\x:int^2^2. ring_module k)) c f =
                   RESTRICTION G (\x. ring_mul k c (f x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULE_SUBMODULE THEN REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[MLMU_PARABOLIC_SUBMODULE; MODULE_PRODUCT_MODULE;
                 MODULE_RING_MODULE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `k:R ring` o
      MATCH_MP MLMU_PARABOLIC_SUBMODULE) THEN
    REWRITE_TAC[product_module] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
    SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    REWRITE_TAC[SUBGROUP_GENERATED; product_module; PRODUCT_GROUP;
                ring_module; RING_ADDITIVE_GROUP; FST; SND]]);;

(* The values of a parabolic hom lie in the ring, and it is determined by    *)
(* its values on G.                                                          *)

let MLMU_PARABOLIC_VALUES = prove
 (`!G (k:R ring) z.
        G subgroup_of special_linear_group integer_ring /\
        z IN period_parabolic_homs G (ring_module k)
        ==> z IN EXTENSIONAL G /\ !h. h IN G ==> z h IN ring_carrier k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[period_parabolic_homs; IN_ELIM_THM; ring_module;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              RING_ADDITIVE_GROUP] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

(* Gamma_0(L) has finite index, and a Z-basis of its integer parabolic homs. *)

let MLMU_FINITE_INDEX = prove
 (`!L tp.
        ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L))
        ==> cohcarrier_gamma_h L tp subgroup_of
            special_linear_group integer_ring /\
            FINITE {left_coset (special_linear_group integer_ring) x
                      (cohcarrier_gamma_h L tp) |x|
                    x IN group_carrier(special_linear_group integer_ring)}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; CONGRUENCE_SUBGROUP_0] THEN
  MATCH_MP_TAC FINITE_LEFT_COSETS_SUBGROUP_SUPERSET THEN
  EXISTS_TAC `principal_congruence_subgroup L` THEN
  ASM_SIMP_TAC[CONGRUENCE_SUBGROUP_0; PRINCIPAL_CONGRUENCE_SUBGROUP;
               NORMAL_SUBGROUP_IMP_SUBGROUP; SUBSET_REFL;
               INDEX_PRINCIPAL_CONGRUENCE_SUBGROUP_PRODUCT] THEN
  REWRITE_TAC[SUBSET; FORALL_RING_MAT2;
              IN_PRINCIPAL_CONGRUENCE_SUBGROUP_MAT2;
              IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  SIMP_TAC[]);;

let MLMU_INT_BASIS = prove
 (`!L tp.
        ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L))
        ==> ?n (b:num->int^2^2->int).
              (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
              module_basis integer_ring
               (subgroup_generated
                 (FST(product_module (cohcarrier_gamma_h L tp)
                       (\x:int^2^2. ring_module integer_ring)))
                 (period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module integer_ring)),
                SND(product_module (cohcarrier_gamma_h L tp)
                     (\x:int^2^2. ring_module integer_ring)))
               (IMAGE b (1..n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MLMU_FINITE_INDEX) THEN
  MP_TAC(SPEC `cohcarrier_gamma_h L tp`
    PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);;

(* Coordinates: for a Z-basis b 1, ..., b n and a field k of characteristic  *)
(* 0 the class of x, h |-> sum of x i * b i h, is a parabolic hom; every     *)
(* parabolic hom is the class of some x; the class of x is 0 only for x = 0. *)

let MLMU_COORDINATES = prove
 (`!L tp n (b:num->int^2^2->int) (k:R ring).
        ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
        (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
        module_basis integer_ring
         (subgroup_generated
           (FST(product_module (cohcarrier_gamma_h L tp)
                 (\x:int^2^2. ring_module integer_ring)))
           (period_parabolic_homs (cohcarrier_gamma_h L tp)
                                  (ring_module integer_ring)),
          SND(product_module (cohcarrier_gamma_h L tp)
               (\x:int^2^2. ring_module integer_ring)))
         (IMAGE b (1..n)) /\
        field k /\ ring_char k = 0
        ==> (!x. (!i. i IN 1..n ==> x i IN ring_carrier k)
                 ==> RESTRICTION (cohcarrier_gamma_h L tp)
                      (\h. ring_sum k (1..n)
                            (\i. ring_mul k (x i) (ring_of_int k (b i h))))
                     IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                              (ring_module k)) /\
            (!z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                            (ring_module k)
                 ==> ?x. (!i. i IN 1..n ==> x i IN ring_carrier k) /\
                         z = RESTRICTION (cohcarrier_gamma_h L tp)
                              (\h. ring_sum k (1..n)
                                    (\i. ring_mul k (x i)
                                          (ring_of_int k (b i h))))) /\
            (!x. (!i. i IN 1..n ==> x i IN ring_carrier k) /\
                 (!h. h IN cohcarrier_gamma_h L tp
                      ==> ring_sum k (1..n)
                            (\i. ring_mul k (x i) (ring_of_int k (b i h))) =
                          ring_0 k)
                 ==> !i. i IN 1..n ==> x i = ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let th1 = MATCH_MP MLMU_FINITE_INDEX
               (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th))) in
    let th2 = MATCH_MP
               (ISPECL [`n:num`; `b:num->int^2^2->int`; `k:R ring`]
                 (CONJUNCT2
                   (MATCH_MP PERIOD_PARABOLIC_HOMS_INT_BASIS_CAST th1)))
               (CONJUNCT2(CONJUNCT2 th)) in
    STRIP_ASSUME_TAC th1 THEN MP_TAC th2) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "mb")) THEN
  DISCH_THEN(fun cinj ->
  MP_TAC(ISPECL [`cohcarrier_gamma_h L tp`; `k:R ring`]
    MLMU_PARABOLIC_OPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gk = subgroup_generated
          (FST(product_module (cohcarrier_gamma_h L tp)
                (\x:int^2^2. ring_module (k:R ring))))
          (period_parabolic_homs (cohcarrier_gamma_h L tp)
                                 (ring_module k))` THEN
  ABBREV_TAC
   `ek = SND(product_module (cohcarrier_gamma_h L tp)
              (\x:int^2^2. ring_module (k:R ring)))` THEN
  DISCH_THEN(fun ops ->
  let cs = CONJUNCTS ops in
  let car = el 1 cs and idth = el 3 cs and smul = el 4 cs in
  ASSUME_TAC(el 0 cs) THEN
  ASSUME_TAC(MATCH_MP MODULE_IMP_ABELIAN_GROUP (el 0 cs)) THEN
  ASSUME_TAC(MATCH_MP MODULE_SMUL (el 0 cs)) THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier gk
        ==> z IN EXTENSIONAL (cohcarrier_gamma_h L tp) /\
            !h. h IN cohcarrier_gamma_h L tp
                ==> (z:int^2^2->R) h IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[car] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC MLMU_PARABOLIC_VALUES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "mb" (MP_TAC o MATCH_MP MODULE_BASIS_SUBSET) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:num->R.
        (!i. i IN 1..n ==> x i IN ring_carrier k)
        ==> group_sum gk (1..n)
             (\i. (ek:R->(int^2^2->R)->(int^2^2->R)) (x i)
                   (RESTRICTION (cohcarrier_gamma_h L tp)
                     (\y. ring_of_int k ((b:num->int^2^2->int) i y)))) =
            RESTRICTION (cohcarrier_gamma_h L tp)
             (\h. ring_sum k (1..n)
                   (\i. ring_mul k (x i) (ring_of_int k (b i h))))`
  (LABEL_TAC "ki") THENL
   [X_GEN_TAC `x:num->R` THEN DISCH_TAC THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `cohcarrier_gamma_h L tp` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_SUM]; ALL_TAC] THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`gk:(int^2^2->R)group`; `k:R ring`; `cohcarrier_gamma_h L tp`;
      `1..n`;
      `\i. (ek:R->(int^2^2->R)->(int^2^2->R)) ((x:num->R) i)
            (RESTRICTION (cohcarrier_gamma_h L tp)
              (\y. ring_of_int k ((b:num->int^2^2->int) i y)))`;
      `h:int^2^2`] MLMU_GROUP_SUM_APPLY) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG] THEN REWRITE_TAC[idth; el 2 cs];
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[smul; RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN 1..n
        ==> (@l. l IN 1..n /\
                 RESTRICTION (cohcarrier_gamma_h L tp)
                  (\y. ring_of_int (k:R ring)
                        ((b:num->int^2^2->int) l y)) =
                 RESTRICTION (cohcarrier_gamma_h L tp)
                  (\y. ring_of_int k (b i y))) = i`
  (LABEL_TAC "sel") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `l:num` THEN REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC cinj THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->R` THEN DISCH_TAC THEN
    MLMU_ASM "ki" [`x:num->R`] (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM car; GROUP_SUM];
    X_GEN_TAC `z:int^2^2->R` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:R ring`; `gk:(int^2^2->R)group`;
      `ek:R->(int^2^2->R)->(int^2^2->R)`;
      `\l:num. RESTRICTION (cohcarrier_gamma_h L tp)
                (\y. ring_of_int (k:R ring) ((b:num->int^2^2->int) l y))`;
      `1..n`; `z:int^2^2->R`] MODULE_SPAN_IMAGE_GROUP_SUM_TOTAL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "mb" (fun th ->
        REWRITE_TAC[CONJUNCT2(REWRITE_RULE[module_basis] th); car]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `x:num->R` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; MLMU_ASM "ki" [`x:num->R`] ACCEPT_TAC];
    X_GEN_TAC `x:num->R` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zero")) THEN
    USE_THEN "mb" (MP_TAC o CONJUNCT2 o REWRITE_RULE[module_independent] o
                   CONJUNCT1 o REWRITE_RULE[module_basis]) THEN
    DISCH_THEN(MP_TAC o SPECL
     [`IMAGE (\l. RESTRICTION (cohcarrier_gamma_h L tp)
                   (\y. ring_of_int (k:R ring)
                         ((b:num->int^2^2->int) l y))) (1..n)`;
      `\z:int^2^2->R. (x:num->R)
         (@l. l IN 1..n /\
              RESTRICTION (cohcarrier_gamma_h L tp)
               (\y. ring_of_int (k:R ring)
                     ((b:num->int^2^2->int) l y)) = z)`]) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; SUBSET_REFL] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`gk:(int^2^2->R)group`;
      `\l:num. RESTRICTION (cohcarrier_gamma_h L tp)
                (\y. ring_of_int (k:R ring) ((b:num->int^2^2->int) l y))`;
      `\z:int^2^2->R. (ek:R->(int^2^2->R)->(int^2^2->R))
         ((x:num->R)
           (@l. l IN 1..n /\
                RESTRICTION (cohcarrier_gamma_h L tp)
                 (\y. ring_of_int (k:R ring)
                       ((b:num->int^2^2->int) l y)) = z)) z`;
      `1..n`] GROUP_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ACCEPT_TAC cinj; DISCH_THEN SUBST1_TAC] THEN
    TRANS_TAC EQ_TRANS
     `group_sum gk (1..n)
       (\i. (ek:R->(int^2^2->R)->(int^2^2->R)) ((x:num->R) i)
             (RESTRICTION (cohcarrier_gamma_h L tp)
               (\y. ring_of_int k ((b:num->int^2^2->int) i y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[];
      MLMU_ASM "ki" [`x:num->R`] SUBST1_TAC THEN
      REWRITE_TAC[idth; RESTRICTION_EXTENSION] THEN
      USE_THEN "zero" ACCEPT_TAC]])));;

(* ========================================================================= *)
(* 2. THE HECKE OPERATORS ON COMBINATIONS. An operator T_t of the carrier    *)
(* at one point is a finite sum of values of its argument, so it commutes    *)
(* with combinations and with a ring homomorphism u of the coefficients.     *)
(* ========================================================================= *)

let MLMU_RING_SUM_COMB = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) (cst:P->bool) (s:N->bool)
    (x:N->C) (a:N->P->K).
        ring_homomorphism(k,fl) u /\ FINITE cst /\ FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier fl) /\
        (!i co. i IN s /\ co IN cst ==> a i co IN ring_carrier k)
        ==> ring_sum fl cst
              (\co. ring_sum fl s (\i. ring_mul fl (x i) (u(a i co)))) =
            ring_sum fl s
              (\i. ring_mul fl (x i) (u(ring_sum k cst (\co. a i co))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i co. i IN s /\ co IN cst
           ==> (u:K->C)((a:N->P->K) i co) IN ring_carrier fl`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fl:C ring`;
    `\(co:P) (i:N). ring_mul fl ((x:N->C) i) ((u:K->C)((a:N->P->K) i co))`;
    `cst:P->bool`; `s:N->bool`] RING_SUM_SWAP) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\co:P. (a:N->P->K) i co`; `cst:P->bool`]
   (MATCH_MP (INST_TYPE [`:P`,`:K`] RING_HOMOMORPHISM_SUM)
     (ASSUME `ring_homomorphism(k,fl) (u:K->C)`))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`fl:C ring`; `\co:P. (u:K->C)((a:N->P->K) i co)`; `(x:N->C) i`;
    `cst:P->bool`] RING_SUM_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]);;

let MLMU_HECKE_T_VALUES = prove
 (`!(k:R ring) M (H:int->bool) t f h.
        h IN cohcarrier_gamma_h M H
        ==> cohcarrier_hecke_t M H t (ring_module k) f h IN ring_carrier k`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; RING_MODULE_FST_SND] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 RING_ADDITIVE_GROUP); GROUP_SUM]);;

let MLMU_HECKE_T_COMB = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) M (H:int->bool) t (s:N->bool)
    (x:N->C) (fs:N->int^2^2->K) (z:int^2^2->C).
        ring_homomorphism(k,fl) u /\ ~(t = 0) /\
        H subgroup_of unit_group(integer_mod_ring M) /\ FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier fl) /\
        (!i h. i IN s /\ h IN cohcarrier_gamma_h M H
               ==> fs i h IN ring_carrier k) /\
        (!h. h IN cohcarrier_gamma_h M H
             ==> z h = ring_sum fl s (\i. ring_mul fl (x i) (u(fs i h))))
        ==> !h. h IN cohcarrier_gamma_h M H
                ==> cohcarrier_hecke_t M H t (ring_module fl) z h =
                    ring_sum fl s
                     (\i. ring_mul fl (x i)
                           (u(cohcarrier_hecke_t M H t (ring_module k)
                                (fs i) h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `h:int^2^2` THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[COHCARRIER_HECKE_T_APPLY; RING_MODULE_FST_SND] THEN
  MP_TAC(SPECL [`M:num`; `H:int->bool`; `t:num`]
    COHCARRIER_HECKE_T_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cst = {left_coset
            (subgroup_generated (special_linear_group integer_ring)
              (cohcarrier_gamma_h M H)) y
            (cohcarrier_gamma_h M H INTER cohcarrier_gamma0_upper t) |y|
           y IN cohcarrier_gamma_h M H}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SPEC `h:int^2^2`)) THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum fl cst
     (\co. ring_sum fl s
            (\i. ring_mul fl ((x:N->C) i)
                  ((u:K->C)((fs:N->int^2^2->K) i
                     (cohcarrier_conj_upper t
                       (group_transfer_element
                         (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h M H)) h co))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `co:int^2^2->bool` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `fl:C ring`; `u:K->C`; `cst:(int^2^2->bool)->bool`;
    `s:N->bool`; `x:N->C`;
    `\(i:N) (co:int^2^2->bool).
        (fs:N->int^2^2->K) i
          (cohcarrier_conj_upper t
            (group_transfer_element
              (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h M H)) h co))`]
   MLMU_RING_SUM_COMB) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]);;

(* Two identities for sums: the homomorphism u through a - al * c and        *)
(* through a + al * c under a combination with coefficients x i.             *)

let MLMU_SUM_OPMUL_TAC hom_th sum_th mid =
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. i IN s ==> (u:K->C)((a:N->K) i) IN ring_carrier fl /\
                    u((c:N->K) i) IN ring_carrier fl) /\
    u(al:K) IN ring_carrier fl`
  STRIP_ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:K ring` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS mid THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:N` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    ASM_SIMP_TAC
     [MATCH_MP hom_th (ASSUME `ring_homomorphism(k,fl) (u:K->C)`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(k,fl) (u:K->C)`);
      RING_MUL] THEN
    W(fun (_,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fl:C ring`; `\i:N. ring_mul fl ((x:N->C) i) ((u:K->C)((a:N->K) i))`;
    `\i:N. ring_mul fl ((u:K->C) al)
                       (ring_mul fl ((x:N->C) i) (u((c:N->K) i)))`;
    `s:N->bool`] sum_th) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`fl:C ring`; `\i:N. ring_mul fl ((x:N->C) i) ((u:K->C)((c:N->K) i))`;
    `(u:K->C) al`; `s:N->bool`] RING_SUM_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; REWRITE_TAC[]];;

let MLMU_SUM_SUBMUL = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) (s:N->bool) (x:N->C) (a:N->K)
    (c:N->K) al.
        ring_homomorphism(k,fl) u /\ FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier fl /\ a i IN ring_carrier k /\
                        c i IN ring_carrier k) /\
        al IN ring_carrier k
        ==> ring_sum fl s
             (\i. ring_mul fl (x i)
                   (u(ring_sub k (a i) (ring_mul k al (c i))))) =
            ring_sub fl
             (ring_sum fl s (\i. ring_mul fl (x i) (u(a i))))
             (ring_mul fl (u al)
               (ring_sum fl s (\i. ring_mul fl (x i) (u(c i)))))`,
  MLMU_SUM_OPMUL_TAC RING_HOMOMORPHISM_SUB RING_SUM_SUB
   `ring_sum (fl:C ring) (s:N->bool)
     (\i. ring_sub fl
           (ring_mul fl ((x:N->C) i) ((u:K->C)((a:N->K) i)))
           (ring_mul fl (u(al:K)) (ring_mul fl (x i) (u((c:N->K) i)))))`);;

let MLMU_SUM_ADDMUL = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) (s:N->bool) (x:N->C) (a:N->K)
    (c:N->K) al.
        ring_homomorphism(k,fl) u /\ FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier fl /\ a i IN ring_carrier k /\
                        c i IN ring_carrier k) /\
        al IN ring_carrier k
        ==> ring_sum fl s
             (\i. ring_mul fl (x i)
                   (u(ring_add k (a i) (ring_mul k al (c i))))) =
            ring_add fl
             (ring_sum fl s (\i. ring_mul fl (x i) (u(a i))))
             (ring_mul fl (u al)
               (ring_sum fl s (\i. ring_mul fl (x i) (u(c i)))))`,
  MLMU_SUM_OPMUL_TAC RING_HOMOMORPHISM_ADD RING_SUM_ADD
   `ring_sum (fl:C ring) (s:N->bool)
     (\i. ring_add fl
           (ring_mul fl ((x:N->C) i) ((u:K->C)((a:N->K) i)))
           (ring_mul fl (u(al:K)) (ring_mul fl (x i) (u((c:N->K) i)))))`);;

(* The class z of the coordinates x over fl, z h = sum of x i * b i h, and   *)
(* an operator T = T_t: the values of T z and of T(T z) and of the           *)
(* combinations T z - al z and T(T z) + c0 z - c1 T z are the sums of        *)
(* x i * u(row i) for rows with entries in k (b i is read in k).             *)

let MLMU_CLASS_ROWS = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) L (tp:int->bool) t n
    (b:num->int^2^2->int) (x:num->C) (z:int^2^2->C).
        ring_homomorphism(k,fl) u /\ ~(t = 0) /\
        tp subgroup_of unit_group(integer_mod_ring L) /\
        (!i. i IN 1..n ==> x i IN ring_carrier fl) /\
        (!h. h IN cohcarrier_gamma_h L tp
             ==> z h = ring_sum fl (1..n)
                        (\i. ring_mul fl (x i) (ring_of_int fl (b i h))))
        ==> !h. h IN cohcarrier_gamma_h L tp
                ==> cohcarrier_hecke_t L tp t (ring_module fl) z h =
                    ring_sum fl (1..n)
                     (\i. ring_mul fl (x i)
                       (u(cohcarrier_hecke_t L tp t (ring_module k)
                            (\y. ring_of_int k (b i y)) h))) /\
                    cohcarrier_hecke_t L tp t (ring_module fl)
                     (cohcarrier_hecke_t L tp t (ring_module fl) z) h =
                    ring_sum fl (1..n)
                     (\i. ring_mul fl (x i)
                       (u(cohcarrier_hecke_t L tp t (ring_module k)
                            (cohcarrier_hecke_t L tp t (ring_module k)
                              (\y. ring_of_int k (b i y))) h))) /\
                    (!al. al IN ring_carrier k
                          ==> ring_sum fl (1..n)
                               (\i. ring_mul fl (x i)
                                 (u(ring_sub k
                                     (cohcarrier_hecke_t L tp t
                                       (ring_module k)
                                       (\y. ring_of_int k (b i y)) h)
                                     (ring_mul k al
                                       (ring_of_int k (b i h)))))) =
                              ring_sub fl
                               (cohcarrier_hecke_t L tp t (ring_module fl)
                                 z h)
                               (ring_mul fl (u al) (z h))) /\
                    (!c0 c1.
                        c0 IN ring_carrier k /\ c1 IN ring_carrier k
                        ==> ring_sum fl (1..n)
                             (\i. ring_mul fl (x i)
                               (u(ring_sub k
                                   (ring_add k
                                     (cohcarrier_hecke_t L tp t
                                       (ring_module k)
                                       (cohcarrier_hecke_t L tp t
                                         (ring_module k)
                                         (\y. ring_of_int k (b i y))) h)
                                     (ring_mul k c0
                                       (ring_of_int k (b i h))))
                                   (ring_mul k c1
                                     (cohcarrier_hecke_t L tp t
                                       (ring_module k)
                                       (\y. ring_of_int k (b i y)) h))))) =
                            ring_sub fl
                             (ring_add fl
                               (cohcarrier_hecke_t L tp t (ring_module fl)
                                 (cohcarrier_hecke_t L tp t (ring_module fl)
                                   z) h)
                               (ring_mul fl (u c0) (z h)))
                             (ring_mul fl (u c1)
                               (cohcarrier_hecke_t L tp t (ring_module fl)
                                 z h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `fl:C ring`; `u:K->C`; `L:num`; `tp:int->bool`; `t:num`;
    `1..n`; `x:num->C`;
    `\(i:num) (y:int^2^2). ring_of_int (k:K ring)
                             ((b:num->int^2^2->int) i y)`;
    `z:int^2^2->C`] MLMU_HECKE_T_COMB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; RING_OF_INT;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(k,fl) (u:K->C)`)];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "tz") THEN
  MP_TAC(ISPECL
   [`k:K ring`; `fl:C ring`; `u:K->C`; `L:num`; `tp:int->bool`; `t:num`;
    `1..n`; `x:num->C`;
    `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
              (\y. ring_of_int k ((b:num->int^2^2->int) i y))`;
    `cohcarrier_hecke_t L tp t (ring_module (fl:C ring))
      (z:int^2^2->C)`] MLMU_HECKE_T_COMB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN SIMP_TAC[MLMU_HECKE_T_VALUES];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ttz") THEN
  X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    X_GEN_TAC `al:K` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `1..n`; `x:num->C`;
      `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                (\y. ring_of_int k ((b:num->int^2^2->int) i y))
                (h:int^2^2)`;
      `\i:num. ring_of_int (k:K ring) ((b:num->int^2^2->int) i h)`;
      `al:K`] MLMU_SUM_SUBMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT; MLMU_HECKE_T_VALUES];
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
                   (ASSUME `ring_homomorphism(k,fl) (u:K->C)`)]];
    MAP_EVERY X_GEN_TAC [`c0:K`; `c1:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `1..n`; `x:num->C`;
      `\i:num. ring_add k
                (cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                  (cohcarrier_hecke_t L tp t (ring_module k)
                    (\y. ring_of_int k ((b:num->int^2^2->int) i y)))
                  (h:int^2^2))
                (ring_mul k c0 (ring_of_int k (b i h)))`;
      `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                (\y. ring_of_int k ((b:num->int^2^2->int) i y))
                (h:int^2^2)`;
      `c1:K`] MLMU_SUM_SUBMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT; MLMU_HECKE_T_VALUES;
                   RING_ADD; RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `1..n`; `x:num->C`;
      `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                (cohcarrier_hecke_t L tp t (ring_module k)
                  (\y. ring_of_int k ((b:num->int^2^2->int) i y)))
                (h:int^2^2)`;
      `\i:num. ring_of_int (k:K ring) ((b:num->int^2^2->int) i h)`;
      `c0:K`] MLMU_SUM_ADDMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT; MLMU_HECKE_T_VALUES];
      ALL_TAC] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
                 (ASSUME `ring_homomorphism(k,fl) (u:K->C)`)] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;


(* The same for T(T(T z)) and the combination                                *)
(* T(T(T z)) + c0 (T z) - c1 (T(T z)).                                       *)

let MLMU_CLASS_ROWS3 = prove
 (`!(k:K ring) (fl:C ring) (u:K->C) L (tp:int->bool) t n
    (b:num->int^2^2->int) (x:num->C) (z:int^2^2->C).
        ring_homomorphism(k,fl) u /\ ~(t = 0) /\
        tp subgroup_of unit_group(integer_mod_ring L) /\
        (!i. i IN 1..n ==> x i IN ring_carrier fl) /\
        (!h. h IN cohcarrier_gamma_h L tp
             ==> z h = ring_sum fl (1..n)
                        (\i. ring_mul fl (x i) (ring_of_int fl (b i h))))
        ==> !h. h IN cohcarrier_gamma_h L tp
                ==> !c0 c1.
                      c0 IN ring_carrier k /\ c1 IN ring_carrier k
                      ==> ring_sum fl (1..n)
                           (\i. ring_mul fl (x i)
                             (u(ring_sub k
                                 (ring_add k
                                   (cohcarrier_hecke_t L tp t (ring_module k)
                                     (cohcarrier_hecke_t L tp t
                                       (ring_module k)
                                       (cohcarrier_hecke_t L tp t
                                         (ring_module k)
                                         (\y. ring_of_int k (b i y)))) h)
                                   (ring_mul k c0
                                     (cohcarrier_hecke_t L tp t
                                       (ring_module k)
                                       (\y. ring_of_int k (b i y)) h)))
                                 (ring_mul k c1
                                   (cohcarrier_hecke_t L tp t (ring_module k)
                                     (cohcarrier_hecke_t L tp t
                                       (ring_module k)
                                       (\y. ring_of_int k (b i y))) h))))) =
                          ring_sub fl
                           (ring_add fl
                             (cohcarrier_hecke_t L tp t (ring_module fl)
                               (cohcarrier_hecke_t L tp t (ring_module fl)
                                 (cohcarrier_hecke_t L tp t (ring_module fl)
                                   z)) h)
                             (ring_mul fl (u c0)
                               (cohcarrier_hecke_t L tp t (ring_module fl)
                                 z h)))
                           (ring_mul fl (u c1)
                             (cohcarrier_hecke_t L tp t (ring_module fl)
                               (cohcarrier_hecke_t L tp t (ring_module fl)
                                 z) h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let rh = UNDISCH(SPEC `h:int^2^2` (MATCH_MP MLMU_CLASS_ROWS th)) in
    let pw c = GEN `h:int^2^2`
                (DISCH `(h:int^2^2) IN cohcarrier_gamma_h L tp` c) in
    let e1 = pw(CONJUNCT1 rh) and e2 = pw(CONJUNCT1(CONJUNCT2 rh)) in
    STRIP_ASSUME_TAC th THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `L:num`; `tp:int->bool`; `t:num`;
      `1..n`; `x:num->C`;
      `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                (cohcarrier_hecke_t L tp t (ring_module k)
                  (\y. ring_of_int k ((b:num->int^2^2->int) i y)))`;
      `cohcarrier_hecke_t L tp t (ring_module (fl:C ring))
        (cohcarrier_hecke_t L tp t (ring_module fl) (z:int^2^2->C))`]
     MLMU_HECKE_T_COMB) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG; e2] THEN
      SIMP_TAC[MLMU_HECKE_T_VALUES];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "e3") THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`c0:K`; `c1:K`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `1..n`; `x:num->C`;
      `\i:num. ring_add k
                (cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                  (cohcarrier_hecke_t L tp t (ring_module k)
                    (cohcarrier_hecke_t L tp t (ring_module k)
                      (\y. ring_of_int k ((b:num->int^2^2->int) i y))))
                  (h:int^2^2))
                (ring_mul k c0
                  (cohcarrier_hecke_t L tp t (ring_module k)
                    (\y. ring_of_int k (b i y)) h))`;
      `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                (cohcarrier_hecke_t L tp t (ring_module k)
                  (\y. ring_of_int k ((b:num->int^2^2->int) i y)))
                (h:int^2^2)`;
      `c1:K`] MLMU_SUM_SUBMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; MLMU_HECKE_T_VALUES; RING_ADD; RING_MUL];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `fl:C ring`; `u:K->C`; `1..n`; `x:num->C`;
      `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                (cohcarrier_hecke_t L tp t (ring_module k)
                  (cohcarrier_hecke_t L tp t (ring_module k)
                    (\y. ring_of_int k ((b:num->int^2^2->int) i y))))
                (h:int^2^2)`;
      `\i:num. cohcarrier_hecke_t L tp t (ring_module (k:K ring))
                (\y. ring_of_int k ((b:num->int^2^2->int) i y))
                (h:int^2^2)`;
      `c0:K`] MLMU_SUM_ADDMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; MLMU_HECKE_T_VALUES]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MLMU_ASM "e3" [`h:int^2^2`] SUBST1_TAC THEN
    SUBST1_TAC(MATCH_MP e2
     (ASSUME `(h:int^2^2) IN cohcarrier_gamma_h L tp`)) THEN
    SUBST1_TAC(MATCH_MP e1
     (ASSUME `(h:int^2^2) IN cohcarrier_gamma_h L tp`)) THEN
    REFL_TAC));;

(* ========================================================================= *)
(* 3. THE COMPLEX SIDE. From ML_ES_DILATE_BASIS: a class z of the part of    *)
(* the system of f0 has coefficients c d s in the basis w d s, d a divisor   *)
(* of n0 = L DIV M0, and U_q z has the coefficients                          *)
(*   [q not | e] a_q c e s + [e q | n0] c (e q) s                            *)
(*     - [q | e, q not | e DIV q, q not | M0] q c (e DIV q) s.               *)
(* The facts on U_q used later are read off from this formula.               *)
(* ========================================================================= *)

let MLMU_VSUM_BOOL = prove
 (`!(s:num->bool) (f:num->bool->complex).
        FINITE s
        ==> vsum (s CROSS (:bool)) (\p. f (FST p) (SND p)) =
            vsum s (\d. f d T + f d F)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CROSS; FINITE_BOOL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `(:bool) = {F,T}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[IN_SING; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
  CONV_TAC COMPLEX_RING);;

(* An operator of the carrier on a class given by a two-slot expansion.      *)

let MLMU_HECKE_T_EXPANSION = prove
 (`!M (H:int->bool) t (s:num->bool) (c:num->bool->complex)
    (w:num->bool->int^2^2->complex) (z:int^2^2->complex).
        ~(t = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        FINITE s /\
        (!h. h IN cohcarrier_gamma_h M H
             ==> z h = vsum s (\d. c d T * w d T h + c d F * w d F h))
        ==> !h. h IN cohcarrier_gamma_h M H
                ==> cohcarrier_hecke_t M H t (ring_module complex_ring) z h =
                    vsum s
                     (\d. c d T *
                          cohcarrier_hecke_t M H t (ring_module complex_ring)
                           (w d T) h +
                          c d F *
                          cohcarrier_hecke_t M H t (ring_module complex_ring)
                           (w d F) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(gw:num->bool->int^2^2->complex) (h:int^2^2).
        vsum (s CROSS (:bool))
             (\p. (c:num->bool->complex) (FST p) (SND p) *
                  gw (FST p) (SND p) h) =
        vsum s (\d. c d T * gw d T h + c d F * gw d F h)`
  (LABEL_TAC "vb") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`s:num->bool`;
      `\(d:num) (v:bool). (c:num->bool->complex) d v *
                          (gw:num->bool->int^2^2->complex) d v h`]
     MLMU_VSUM_BOOL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `complex_ring`; `\x:complex. x`; `M:num`; `H:int->bool`;
    `t:num`; `(s:num->bool) CROSS (:bool)`;
    `\p:num#bool. (c:num->bool->complex) (FST p) (SND p)`;
    `\p:num#bool. (w:num->bool->int^2^2->complex) (FST p) (SND p)`;
    `z:int^2^2->complex`] MLMU_HECKE_T_COMB) THEN
  REWRITE_TAC[RING_HOMOMORPHISM_ID; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_BOOL; COMPLEX_RING_SUM] THEN
  USE_THEN "vb" (fun th -> REWRITE_TAC
   [ISPEC `w:num->bool->int^2^2->complex` th;
    REWRITE_RULE[]
     (ISPEC `\(d:num) (v:bool).
               cohcarrier_hecke_t M H t (ring_module complex_ring)
                ((w:num->bool->int^2^2->complex) d v)` th)]) THEN
  ASM_REWRITE_TAC[]);;

(* The re-indexing behind the formula: a sum over the divisors d of n0 of    *)
(* c d times the image of the d-th basis element, as a sum over the          *)
(* divisors e of the new coefficient times the e-th basis element (m says    *)
(* whether q divides the level of the newform).                              *)

let MLMU_SHIFT_SUM = prove
 (`!n0 q (m:bool) (a:complex) (c:num->complex) (f:num->complex).
        ~(n0 = 0) /\ prime q /\ (~m ==> q divides n0)
        ==> vsum {d | d divides n0}
                 (\d. c d * (if q divides d then f (d DIV q)
                             else if m then a * f d
                             else a * f d - Cx(&q) * f (d * q))) =
            vsum {d | d divides n0}
                 (\e. (((if q divides e then Cx(&0) else a * c e) +
                        (if (e * q) divides n0 then c (e * q)
                         else Cx(&0))) -
                       (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                        then Cx(&q) * c (e DIV q) else Cx(&0))) * f e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {d:num | d divides n0}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. (e * q) DIV q = e` ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. c d * (if q divides d then f (d DIV q)
               else if m then a * f d
               else a * f d - Cx(&q) * f (d * q)) =
        ((if q divides d then c d * f (d DIV q) else Cx(&0)) +
         (if q divides d then Cx(&0) else a * c d * f d)) -
        (if q divides d \/ m then Cx(&0) else Cx(&q) * c d * f (d * q))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. (((if q divides e then Cx(&0) else a * c e) +
          (if (e * q) divides n0 then c (e * q) else Cx(&0))) -
         (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
          then Cx(&q) * c (e DIV q) else Cx(&0))) * f e =
        ((if (e * q) divides n0 then c (e * q) * f e else Cx(&0)) +
         (if q divides e then Cx(&0) else a * c e * f e)) -
        (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
         then Cx(&q) * c (e DIV q) * f e else Cx(&0))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_SUB; VSUM_ADD] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(x1:complex) = y1 /\ x3 = y3
    ==> (x1 + x2) - x3 = (y1 + x2) - y3`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `{d | d divides n0 /\ q divides d} =
      IMAGE (\e. e * q) {e | e divides n0 /\ (e * q) divides n0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `d:num` THEN
      EQ_TAC THENL
       [STRIP_TAC THEN EXISTS_TAC `d DIV q` THEN
        SUBGOAL_THEN `(d DIV q) * q = d` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(NUMBER_RULE
         `!a q d n:num. a * q = d /\ d divides n ==> a divides n`) THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `d:num`] THEN ASM_REWRITE_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `e:num`
         (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\e:num. e * q`; `\d:num. (c:num->complex) d * f (d DIV q)`;
      `{e | e divides n0 /\ (e * q) divides n0}`] VSUM_IMAGE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `{d:num | d divides n0}` THEN
        ASM_REWRITE_TAC[] THEN SET_TAC[];
        REWRITE_TAC[] THEN ASM_SIMP_TAC[EQ_MULT_RCANCEL]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  ASM_CASES_TAC `m:bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `q divides n0` ASSUME_TAC THENL
   [UNDISCH_TAC `~m ==> q divides n0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {d | d divides n0 /\ ~(q divides d)}
         (\d. Cx(&q) * (c:num->complex) d * f (d * q))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{d | d divides n0 /\ ~(q divides d)} =
      {d | d IN {d | d divides n0} /\ ~(q divides d)}`
    SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[VSUM_RESTRICT_SET; COND_SWAP; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `{e | e divides n0 /\ q divides e /\ ~(q divides (e DIV q))} =
    IMAGE (\d. d * q) {d | d divides n0 /\ ~(q divides d)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `e:num` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `e DIV q` THEN
      SUBGOAL_THEN `(e DIV q) * q = e` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(NUMBER_RULE
       `!a q d n:num. a * q = d /\ d divides n ==> a divides n`) THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `e:num`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `d:num`
       (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        CONV_TAC NUMBER_RULE]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\d:num. d * q`; `\e:num. Cx(&q) * (c:num->complex) (e DIV q) * f e`;
    `{d | d divides n0 /\ ~(q divides d)}`] VSUM_IMAGE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{d:num | d divides n0}` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[] THEN ASM_SIMP_TAC[EQ_MULT_RCANCEL]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[o_DEF]]);;

let MLMU_LEVEL_FACTS = prove
 (`!L M0. ~(L = 0) /\ M0 divides L
          ==> ~(L DIV M0 = 0) /\ (L DIV M0) * M0 = L /\
              FINITE {d | d divides L DIV M0} /\
              (!q. prime q /\ q divides L /\ ~(q divides M0)
                   ==> q divides L DIV M0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(L DIV M0) * M0 = L` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(L DIV M0 = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(L DIV M0) * M0 = L` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_DIVISORS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `L DIV M0`; `M0:num`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[]);;

(* With the reversed assumption top = tp: tp is a subgroup of the units.     *)

let MLMU_TP_TAC =
  SUBGOAL_THEN `(tp:int->bool) subgroup_of unit_group(integer_mod_ring L)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `unit_group(integer_mod_ring L)` CARRIER_SUBGROUP_OF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ML_ES_DILATE_BASIS with its last part in coefficients: the basis w d s,   *)
(* its independence and spanning, and the coefficients of U_q z.             *)

let MLMU_C_COEFFICIENTS = prove
 (`!L tp (sp:num->bool) M0 (f0:complex->complex).
     ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
     FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0
     ==> ?w:num->bool->int^2^2->complex.
           (!d s. d divides L DIV M0
                  ==> w d s IN
                      period_parabolic_homs (cohcarrier_gamma_h L tp)
                                            (ring_module complex_ring) /\
                      (!l. prime l /\ ~(l IN sp)
                           ==> cohcarrier_hecke_t L tp l
                                (ring_module complex_ring) (w d s) =
                               SND(cohcarrier_h1 L tp
                                    (ring_module complex_ring))
                                (qcoefficient (&1) f0 l) (w d s))) /\
           (!c:num->bool->complex.
                (!x. x IN cohcarrier_gamma_h L tp
                     ==> vsum {d | d divides L DIV M0}
                              (\d. c d T * w d T x + c d F * w d F x) =
                         Cx(&0))
                ==> !d s. d divides L DIV M0 ==> c d s = Cx(&0)) /\
           (!z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                           (ring_module complex_ring) /\
                (!l. prime l /\ ~(l IN sp)
                     ==> cohcarrier_hecke_t L tp l
                          (ring_module complex_ring) z =
                         SND(cohcarrier_h1 L tp (ring_module complex_ring))
                          (qcoefficient (&1) f0 l) z)
                ==> ?c:num->bool->complex.
                       !x. x IN cohcarrier_gamma_h L tp
                           ==> z x =
                               vsum {d | d divides L DIV M0}
                                    (\d. c d T * w d T x +
                                         c d F * w d F x)) /\
           (!q (c:num->bool->complex) z.
                prime q /\ q divides L /\
                (!x. x IN cohcarrier_gamma_h L tp
                     ==> z x =
                         vsum {d | d divides L DIV M0}
                              (\d. c d T * w d T x + c d F * w d F x))
                ==> !x. x IN cohcarrier_gamma_h L tp
                        ==> cohcarrier_hecke_t L tp q
                             (ring_module complex_ring) z x =
                            vsum {d | d divides L DIV M0}
                             (\d. (((if q divides d then Cx(&0)
                                     else qcoefficient (&1) f0 q * c d T) +
                                    (if (d * q) divides L DIV M0
                                     then c (d * q) T else Cx(&0))) -
                                   (if q divides d /\
                                       ~(q divides (d DIV q)) /\
                                       ~(q divides M0)
                                    then Cx(&q) * c (d DIV q) T
                                    else Cx(&0))) * w d T x +
                                  (((if q divides d then Cx(&0)
                                     else qcoefficient (&1) f0 q * c d F) +
                                    (if (d * q) divides L DIV M0
                                     then c (d * q) F else Cx(&0))) -
                                   (if q divides d /\
                                       ~(q divides (d DIV q)) /\
                                       ~(q divides M0)
                                    then Cx(&q) * c (d DIV q) F
                                    else Cx(&0))) * w d F x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (ASSUME_TAC o SYM) STRIP_ASSUME_TAC)) THEN
  MLMU_TP_TAC THEN
  MP_TAC(SPECL [`L:num`; `M0:num`] MLMU_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `sp:num->bool`; `M0:num`; `f0:complex->complex`]
    ML_ES_DILATE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `w:num->bool->int^2^2->complex` THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(el 0 cs); ACCEPT_TAC(el 1 cs); ACCEPT_TAC(el 2 cs);
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`q:num`; `c:num->bool->complex`; `z:int^2^2->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `tp:int->bool`; `q:num`; `{d | d divides L DIV M0}`;
      `c:num->bool->complex`; `w:num->bool->int^2^2->complex`;
      `z:int^2^2->complex`] MLMU_HECKE_T_EXPANSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[VSUM_ADD] THEN
    SUBGOAL_THEN
     `!s0. vsum {d | d divides L DIV M0}
                (\d. (c:num->bool->complex) d s0 *
                     cohcarrier_hecke_t L tp q (ring_module complex_ring)
                      ((w:num->bool->int^2^2->complex) d s0) x) =
           vsum {d | d divides L DIV M0}
                (\d. (((if q divides d then Cx(&0)
                        else qcoefficient (&1) f0 q * c d s0) +
                       (if (d * q) divides L DIV M0 then c (d * q) s0
                        else Cx(&0))) -
                      (if q divides d /\ ~(q divides (d DIV q)) /\
                          ~(q divides M0)
                       then Cx(&q) * c (d DIV q) s0 else Cx(&0))) *
                     w d s0 x)`
    (fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `s0:bool` THEN
    TRANS_TAC EQ_TRANS
     `vsum {d | d divides L DIV M0}
           (\d. (c:num->bool->complex) d s0 *
                (if q divides d
                 then (w:num->bool->int^2^2->complex) (d DIV q) s0 x
                 else if q divides M0 then qcoefficient (&1) f0 q * w d s0 x
                 else qcoefficient (&1) f0 q * w d s0 x -
                      Cx(&q) * w (d * q) s0 x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC(el 3 cs) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`L DIV M0`; `q:num`; `q divides M0`; `qcoefficient (&1) f0 q`;
        `\d:num. (c:num->bool->complex) d s0`;
        `\d:num. (w:num->bool->int^2^2->complex) d s0 x`]
       MLMU_SHIFT_SUM) THEN
      ASM_SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the coefficient formula, for one slot: c is a function  *)
(* on the divisors of n0, a the eigenvalue at q, m whether q divides the     *)
(* level of the newform, and c1 the coefficients of U_q.                     *)
(* ------------------------------------------------------------------------- *)

let MLMU_SHIFT_SCALAR = prove
 (`!n0 q (m:bool) (a:complex) (c:num->complex) e.
        ~(q divides n0) /\ e divides n0
        ==> ((if q divides e then Cx(&0) else a * c e) +
             (if (e * q) divides n0 then c (e * q) else Cx(&0))) -
            (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
             then Cx(&q) * c (e DIV q) else Cx(&0)) =
            a * c e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q divides e) /\ ~((e * q) divides n0)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NUMBER_RULE
     `!q e n:num. q divides e /\ e divides n ==> q divides n`;
     NUMBER_RULE `!q e n:num. (e * q) divides n ==> q divides n`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let MLMU_SHIFT_QUAD = prove
 (`!n0 q (m:bool) (a:complex) (c:num->complex) c1 c2.
        prime q /\ q divides n0 /\ ~((q * q) divides n0) /\ ~m /\
        (!e. e divides n0
             ==> c1 e =
                 ((if q divides e then Cx(&0) else a * c e) +
                  (if (e * q) divides n0 then c (e * q) else Cx(&0))) -
                 (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                  then Cx(&q) * c (e DIV q) else Cx(&0))) /\
        (!e. e divides n0
             ==> c2 e =
                 ((if q divides e then Cx(&0) else a * c1 e) +
                  (if (e * q) divides n0 then c1 (e * q) else Cx(&0))) -
                 (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                  then Cx(&q) * c1 (e DIV q) else Cx(&0)))
        ==> !e. e divides n0 ==> c2 e + Cx(&q) * c e = a * c1 e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")))))) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. (e * q) DIV q = e` ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `q divides e` THENL
   [SUBGOAL_THEN `(e DIV q) * q = e` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(e DIV q) divides n0 /\ ~(q divides (e DIV q)) /\
      ~((e * q) divides n0)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(NUMBER_RULE
         `!a q e n:num. a * q = e /\ e divides n ==> a divides n`) THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `e:num`] THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~((q * q) divides n0)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(NUMBER_RULE
         `!q a e n:num. q divides a /\ a * q = e /\ e divides n
                        ==> (q * q) divides n`) THEN
        MAP_EVERY EXISTS_TAC [`e DIV q`; `e:num`] THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~((q * q) divides n0)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(NUMBER_RULE
         `!q e n:num. q divides e /\ (e * q) divides n
                      ==> (q * q) divides n`) THEN
        EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MLMU_ASM "c2" [`e:num`] SUBST1_TAC THEN
    MLMU_ASM "c1" [`e:num`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MLMU_ASM "c1" [`e DIV q`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    SUBGOAL_THEN
     `(e * q) divides n0 /\ q divides (e * q) /\
      ~(((e * q) * q) divides n0)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        CONV_TAC NUMBER_RULE;
        DISCH_TAC THEN UNDISCH_TAC `~((q * q) divides n0)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(NUMBER_RULE
         `!q e n:num. ((e * q) * q) divides n ==> (q * q) divides n`) THEN
        EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MLMU_ASM "c2" [`e:num`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MLMU_ASM "c1" [`e * q`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* A prime q against L = n0 * M0.                                            *)
(* ------------------------------------------------------------------------- *)

let MLMU_EXP_FACTS = prove
 (`!q. q EXP 2 = q * q /\ q EXP 3 = (q * q) * q`,
  GEN_TAC THEN CONV_TAC NUM_RING);;

let MLMU_Q_FACTS = prove
 (`!n0 M0 L q.
        n0 * M0 = L /\ prime q
        ==> (~(((q * q) * q) divides L) ==> ~(((q * q) * q) divides n0)) /\
            (~(((q * q) * q) divides L) /\ (q * q) divides n0
             ==> ~(q divides M0)) /\
            ((q * q) divides L /\ ~((q * q) divides n0) ==> q divides M0) /\
            ((q * q) divides L /\ ~(q divides n0) ==> (q * q) divides M0) /\
            (q divides M0 /\ ~((q * q) divides L) ==> ~(q divides n0)) /\
            (~((q * q) divides L) ==> ~((q * q) divides n0)) /\
            (q divides L /\ ~(q divides M0) ==> q divides n0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTRAPOS_THM] THEN UNDISCH_TAC `n0 * M0 = L` THEN
    CONV_TAC NUMBER_RULE;
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~(((q * q) * q) divides L)` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`q divides M0`; `(q * q) divides n0`; `n0 * M0 = L`] THEN
    CONV_TAC NUMBER_RULE;
    STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((q * q) divides n0)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `coprime(q * q,M0)` MP_TAC THENL
     [REWRITE_TAC[COPRIME_LMUL] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`(q * q) divides L`; `n0 * M0 = L`] THEN
    CONV_TAC NUMBER_RULE;
    STRIP_TAC THEN
    SUBGOAL_THEN `coprime(q * q,n0)` MP_TAC THENL
     [REWRITE_TAC[COPRIME_LMUL] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`(q * q) divides L`; `n0 * M0 = L`] THEN
    CONV_TAC NUMBER_RULE;
    REPEAT STRIP_TAC THEN UNDISCH_TAC `~((q * q) divides L)` THEN
    REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`q divides n0`; `q divides M0`; `n0 * M0 = L`] THEN
    CONV_TAC NUMBER_RULE;
    REWRITE_TAC[CONTRAPOS_THM] THEN UNDISCH_TAC `n0 * M0 = L` THEN
    CONV_TAC NUMBER_RULE;
    STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `n0:num`; `M0:num`] PRIME_DIVPROD) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The facts over the complex numbers, for the classes z of the part of the  *)
(* system of f0 (parabolic, T_l z = a_l(f0) z for the primes l outside sp).  *)
(* The lemmas below start alike: MLMU_C_START_TAC ks takes the hypotheses    *)
(* (the first eight are those of MLMU_C_COEFFICIENTS), puts the conclusions  *)
(* of ML_ES_DILATE_BASIS and of MLMU_C_COEFFICIENTS in front of the goal     *)
(* and assumes L <> 0, top = tp, M0 | L and the hypotheses numbered ks.      *)
(* ------------------------------------------------------------------------- *)

let MLMU_C_START_TAC ks =
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let pick l = end_itlist CONJ (map (fun i -> el i cs) l) in
    MP_TAC(MATCH_MP MLMU_C_COEFFICIENTS (pick [0;1;2;3;4;5;6;7])) THEN
    MP_TAC(MATCH_MP ML_ES_DILATE_BASIS (pick [0;2;3;4;5;6;7])) THEN
    MAP_EVERY ASSUME_TAC
     ([el 0 cs; SYM(el 1 cs); el 4 cs] @ map (fun i -> el i cs) ks)) THEN
  MP_TAC(SPECL [`L:num`; `M0:num`] MLMU_LEVEL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC;;

let MLMU_C_SCALAR = prove
 (`!L tp (sp:num->bool) M0 (f0:complex->complex) q.
     ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
     FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     prime q /\ q divides M0 /\ ~((q * q) divides L)
     ==> (qcoefficient (&1) f0 q = Cx(&1) \/ qcoefficient (&1) f0 q = --Cx(&1))
         /\
         !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module complex_ring) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                      SND(cohcarrier_h1 L tp (ring_module complex_ring))
                       (qcoefficient (&1) f0 l) z)
             ==> !x. x IN cohcarrier_gamma_h L tp
                     ==> cohcarrier_hecke_t L tp q
                          (ring_module complex_ring) z x =
                         qcoefficient (&1) f0 q * z x`,
  REPEAT GEN_TAC THEN MLMU_C_START_TAC [8;9;10] THEN
  SUBGOAL_THEN `q divides L /\ ~(q EXP 2 divides M0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[MLMU_EXP_FACTS] THEN DISCH_TAC THEN
      UNDISCH_TAC `~((q * q) divides L)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q divides L DIV M0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`L DIV M0`; `M0:num`; `L:num`; `q:num`] MLMU_Q_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->bool->int^2^2->complex` (fun th ->
    let cs = CONJUNCTS th in
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:int^2^2->complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `z:int^2^2->complex` (el 2 cs)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->bool->complex` (LABEL_TAC "exp")) THEN
    MP_TAC(SPECL [`q:num`; `c:num->bool->complex`; `z:int^2^2->complex`]
      (el 3 cs)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:int^2^2` THEN
    DISCH_THEN(fun th2 -> DISCH_TAC THEN MP_TAC th2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MLMU_ASM "exp" [`x:int^2^2`] SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
             ASSUME `FINITE {d | d divides L DIV M0}`] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L DIV M0`; `q:num`; `q divides M0`; `qcoefficient (&1) f0 q`;
      `\d:num. (c:num->bool->complex) d T`; `d:num`] MLMU_SHIFT_SCALAR) THEN
    MP_TAC(ISPECL
     [`L DIV M0`; `q:num`; `q divides M0`; `qcoefficient (&1) f0 q`;
      `\d:num. (c:num->bool->complex) d F`; `d:num`] MLMU_SHIFT_SCALAR) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC COMPLEX_RING)));;

let MLMU_C_QUAD =
  let sh = `\(c:num->complex) (d:num).
              ((if q divides d then Cx(&0) else qcoefficient (&1) f0 q * c d) +
               (if (d * q) divides L DIV M0 then c (d * q) else Cx(&0))) -
              (if q divides d /\ ~(q divides (d DIV q)) /\ ~(q divides M0)
               then Cx(&q) * c (d DIV q) else Cx(&0))` in
  let quad_tac c0 =
    MP_TAC(ISPECL
     [`L DIV M0`; `q:num`; `q divides M0`; `qcoefficient (&1) f0 q`;
      c0; mk_comb(sh,c0); mk_comb(sh,mk_comb(sh,c0))] MLMU_SHIFT_QUAD) THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[] in
  prove
 (`!L tp (sp:num->bool) M0 (f0:complex->complex) q.
     ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
     FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     prime q /\ q divides L /\ ~((q * q) divides L) /\ ~(q divides M0)
     ==> real(qcoefficient (&1) f0 q) /\
         norm(qcoefficient (&1) f0 q) < &q + &1 /\
         !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module complex_ring) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                      SND(cohcarrier_h1 L tp (ring_module complex_ring))
                       (qcoefficient (&1) f0 l) z)
             ==> !x. x IN cohcarrier_gamma_h L tp
                     ==> cohcarrier_hecke_t L tp q (ring_module complex_ring)
                          (cohcarrier_hecke_t L tp q
                            (ring_module complex_ring) z) x +
                         Cx(&q) * z x =
                         qcoefficient (&1) f0 q *
                         cohcarrier_hecke_t L tp q
                          (ring_module complex_ring) z x`,
  REPEAT GEN_TAC THEN MLMU_C_START_TAC [8;9;10;11] THEN
  SUBGOAL_THEN `q divides L DIV M0 /\ ~((q * q) divides L DIV M0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`L DIV M0`; `M0:num`; `L:num`; `q:num`] MLMU_Q_FACTS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->bool->int^2^2->complex` (fun th ->
    let cs = CONJUNCTS th in
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:int^2^2->complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `z:int^2^2->complex` (el 2 cs)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->bool->complex` (LABEL_TAC "exp")) THEN
    MP_TAC(SPECL [`q:num`; `c:num->bool->complex`; `z:int^2^2->complex`]
      (el 3 cs)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e1") THEN
    MP_TAC(SPECL
     [`q:num`;
      `\(d:num) (s:bool).
          ((if q divides d then Cx(&0)
            else qcoefficient (&1) f0 q * (c:num->bool->complex) d s) +
           (if (d * q) divides L DIV M0 then c (d * q) s else Cx(&0))) -
          (if q divides d /\ ~(q divides (d DIV q)) /\ ~(q divides M0)
           then Cx(&q) * c (d DIV q) s else Cx(&0))`;
      `cohcarrier_hecke_t L tp q (ring_module complex_ring)
        (z:int^2^2->complex)`] (el 3 cs)) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e2") THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MLMU_ASM "e2" [`x:int^2^2`] SUBST1_TAC THEN
    MLMU_ASM "e1" [`x:int^2^2`] SUBST1_TAC THEN
    MLMU_ASM "exp" [`x:int^2^2`] SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
             ASSUME `FINITE {d | d divides L DIV M0}`] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(x2:complex) + r * c = a * x1 /\ y2 + r * c' = a * y1
      ==> (x2 * wt + y2 * wf) + r * (c * wt + c' * wf) =
          a * (x1 * wt + y1 * wf)`) THEN
    CONJ_TAC THENL
     [quad_tac `\d:num. (c:num->bool->complex) d T`;
      quad_tac `\d:num. (c:num->bool->complex) d F`])));;

(* The part is not zero.                                                     *)

let MLMU_C_NONZERO = prove
 (`!L tp (sp:num->bool) M0 (f0:complex->complex).
     ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
     FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0
     ==> ?z x. (z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                           (ring_module complex_ring) /\
                (!l. prime l /\ ~(l IN sp)
                     ==> cohcarrier_hecke_t L tp l
                          (ring_module complex_ring) z =
                         SND(cohcarrier_h1 L tp (ring_module complex_ring))
                          (qcoefficient (&1) f0 l) z)) /\
               x IN cohcarrier_gamma_h L tp /\ ~(z x = Cx(&0))`,
  REPEAT GEN_TAC THEN MLMU_C_START_TAC [] THEN DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->bool->int^2^2->complex` (fun th ->
    let cs = CONJUNCTS th in
    EXISTS_TAC `(w:num->bool->int^2^2->complex) 1 T` THEN
    REWRITE_TAC[RIGHT_EXISTS_AND_THM] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`1`; `T`] (el 0 cs)) THEN REWRITE_TAC[DIVIDES_1];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM NOT_IMP; GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
    MP_TAC(SPEC `\(d:num) (s:bool). if d = 1 /\ s then Cx(&1) else Cx(&0)`
      (el 1 cs)) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!d. (if d = 1 then Cx(&1) else Cx(&0)) *
            (w:num->bool->int^2^2->complex) d T x +
            Cx(&0) * w d F x =
            if d = 1 then w 1 T x else vec 0`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM; DIVIDES_1; COMPLEX_VEC_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPECL [`1`; `T`]) THEN
      REWRITE_TAC[DIVIDES_1; CX_INJ; REAL_OF_NUM_EQ; ARITH]])));;

(* At a prime q that does not divide L the operator T_q is the scalar        *)
(* a_q(f0) on the part. (Through the forms: a class of the part is the       *)
(* period class of f plus the conjugate class of ga with f, ga in the span   *)
(* of the dilates of f0, on which T_q is a_q(f0).)                           *)

let MLMU_C_GOOD =
  let pu = `RESTRICTION (congruence_subgroup_0 L)
             (\x. RESTRICTION (congruence_subgroup_0 L)
                   (eperiod f) x)`
  and pv = `RESTRICTION (congruence_subgroup_0 L)
             (\x. cnj(RESTRICTION (congruence_subgroup_0 L)
                       (eperiod ga) x))` in
  let zeq = vsubst [pu,`pu:int^2^2->complex`; pv,`pv:int^2^2->complex`]
   `(z:int^2^2->complex) =
    RESTRICTION (congruence_subgroup_0 L) (\y. pu y + pv y)` in
  prove
 (`!L tp (sp:num->bool) M0 (f0:complex->complex) q.
     ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
     FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     prime q /\ ~(q divides L)
     ==> !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module complex_ring) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                      SND(cohcarrier_h1 L tp (ring_module complex_ring))
                       (qcoefficient (&1) f0 l) z)
             ==> !x. x IN cohcarrier_gamma_h L tp
                     ==> cohcarrier_hecke_t L tp q
                          (ring_module complex_ring) z x =
                         qcoefficient (&1) f0 q * z x`,
  REPEAT GEN_TAC THEN MLMU_C_START_TAC [2;3;5;6;8;9] THEN
  DISCH_THEN(LABEL_TAC "real" o CONJUNCT1) THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPEC `L:num` COHCARRIER_GAMMA_H_TOP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `normnew M0 2 (f0:complex->complex)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[normnew]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q divides M0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
      DISCH_TAC THEN UNDISCH_TAC `~(q divides L)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MLMU_ASM "real" [`q:num`] (ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp)
        ==> ~(l divides L) /\ real(qcoefficient (&1) f0 l)`
  (LABEL_TAC "out") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides L)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "real" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(l divides L)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:int^2^2->complex` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eig")) THEN
  SUBGOAL_THEN
   `!l x. prime l /\ ~(l IN sp) /\ x IN congruence_subgroup_0 L
          ==> cohcarrier_hecke_t L tp l (ring_module complex_ring)
               (z:int^2^2->complex) x = qcoefficient (&1) f0 l * z x`
  (LABEL_TAC "eigp") THENL
   [REPEAT STRIP_TAC THEN MLMU_ASM "eig" [`l:num`] MP_TAC THEN
    REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE; COMPLEX_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `z:int^2^2->complex`] MLEB_ES_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `ga:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "dec"))))) THEN
  SUBGOAL_THEN
   `(z:int^2^2->complex) IN EXTENSIONAL (congruence_subgroup_0 L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLPT_PARABOLIC_HOMS_EXTENSIONAL THEN
    EXISTS_TAC `complex_ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v. prime l /\ ~(l IN sp) /\ v IN upper_halfplane
          ==> hecke l 2 f v =
              qcoefficient (&1) f0 l * (f:complex->complex) v /\
              hecke l 2 ga v =
                  qcoefficient (&1) f0 l * (ga:complex->complex) v`
  (LABEL_TAC "feig") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MLMU_ASM "out" [`l:num`] STRIP_ASSUME_TAC THEN
    MP_TAC(SPECL
     [`L:num`; `l:num`; `qcoefficient (&1) f0 l`; `z:int^2^2->complex`;
      `f:complex->complex`; `ga:complex->complex`] MLEB_ES_EIGEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
      MLMU_ASM "eigp" [`l:num`; `x:int^2^2`] ACCEPT_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `sp:num->bool`; `M0:num`; `f0:complex->complex`;
    `f:complex->complex`] MLEB_EIGENSPACE_DILATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`l:num`; `v:complex`] THEN
    STRIP_TAC THEN
    MLMU_ASM "feig" [`l:num`; `v:complex`] (ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:num->complex` (LABEL_TAC "fexp")) THEN
  MP_TAC(SPECL
   [`L:num`; `sp:num->bool`; `M0:num`; `f0:complex->complex`;
    `ga:complex->complex`] MLEB_EIGENSPACE_DILATES) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`l:num`; `v:complex`] THEN
    STRIP_TAC THEN
    MLMU_ASM "feig" [`l:num`; `v:complex`] (ACCEPT_TAC o CONJUNCT2);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cg:num->complex` (LABEL_TAC "gexp")) THEN
  SUBGOAL_THEN
   `!(h:complex->complex) (cfn:num->complex).
        (!v. v IN upper_halfplane
             ==> h v = vsum {d | d divides L DIV M0}
                            (\d. cfn d * f0(Cx(&d) * v)))
        ==> !v. v IN upper_halfplane
            ==> hecke q 2 h v = qcoefficient (&1) f0 q * h v`
  (LABEL_TAC "hq") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "hexp") THEN
    X_GEN_TAC `v:complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `hecke q 2
       (\z. vsum {d | d divides L DIV M0}
                 (\d. (cfn:num->complex) d *
                      (\(d:num) (w:complex).
                          (f0:complex->complex)(Cx(&d) * w)) d z)) v` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_UHP_EQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`q:num`; `2`;
      `\(d:num) (w:complex). (f0:complex->complex)(Cx(&d) * w)`;
      `cfn:num->complex`; `{d | d divides L DIV M0}`] HECKE_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MLMU_ASM "hexp" [`v:complex`] SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL;
             ASSUME `FINITE {d | d divides L DIV M0}`] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MP_TAC(SPECL
     [`M0:num`; `f0:complex->complex`; `d:num`; `q:num`; `v:complex`]
     MLEB_HECKE_DILATE_NORMNEW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `d divides L DIV M0` THEN
        ASM_REWRITE_TAC[DIVIDES_ZERO];
        DISCH_TAC THEN UNDISCH_TAC `~(q divides L)` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(NUMBER_RULE
         `!q d n m l:num. q divides d /\ d divides n /\ n * m = l
                          ==> q divides l`) THEN
        MAP_EVERY EXISTS_TAC [`d:num`; `L DIV M0`; `M0:num`] THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  USE_THEN "hq" (MP_TAC o SPECL [`f:complex->complex`; `cf:num->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "fexp" ACCEPT_TAC; DISCH_TAC] THEN
  USE_THEN "hq" (MP_TAC o SPECL
   [`ga:complex->complex`; `cg:num->complex`]) THEN
  ANTS_TAC THENL [USE_THEN "gexp" ACCEPT_TAC; DISCH_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN zeq SUBST1_TAC THENL
   [MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `congruence_subgroup_0 L` THEN
    ASM_REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `q:num`; pu; pv; `x:int^2^2`]
    MLEB_HECKE_T_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `q:num`; `T`; `f:complex->complex`; `f:complex->complex`;
    `f:complex->complex`; `qcoefficient (&1) f0 q`; `Cx(&0)`; `x:int^2^2`]
   MLEB_CLASS_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_CX; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `q:num`; `F`; `ga:complex->complex`; `ga:complex->complex`;
    `ga:complex->complex`; `qcoefficient (&1) f0 q`; `Cx(&0)`; `x:int^2^2`]
   MLEB_CLASS_RELATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_CX; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  CONV_TAC COMPLEX_RING);;


(* ------------------------------------------------------------------------- *)
(* A prime q that divides L exactly twice: the relation U^3 + b U = a U^2    *)
(* on the part, in three cases by the power of q in M0. First for one slot   *)
(* of coefficients (c1, c2, c3 the coefficients of U z, U(U z), U(U(U z))),  *)
(* then for the classes.                                                     *)
(* ------------------------------------------------------------------------- *)

let MLMU_SHIFT_QUAD2 = prove
 (`!n0 q (m:bool) (a:complex) (c:num->complex) c1 c2.
        prime q /\ q divides n0 /\ ~((q * q) divides n0) /\ m /\
        (!e. e divides n0
             ==> c1 e =
                 ((if q divides e then Cx(&0) else a * c e) +
                  (if (e * q) divides n0 then c (e * q) else Cx(&0))) -
                 (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                  then Cx(&q) * c (e DIV q) else Cx(&0))) /\
        (!e. e divides n0
             ==> c2 e =
                 ((if q divides e then Cx(&0) else a * c1 e) +
                  (if (e * q) divides n0 then c1 (e * q) else Cx(&0))) -
                 (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                  then Cx(&q) * c1 (e DIV q) else Cx(&0)))
        ==> !e. e divides n0 ==> c2 e = a * c1 e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2")))))) THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `q divides e` THENL
   [SUBGOAL_THEN `~((e * q) divides n0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((q * q) divides n0)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(NUMBER_RULE
       `!q e n:num. q divides e /\ (e * q) divides n
                    ==> (q * q) divides n`) THEN
      EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MLMU_ASM "c2" [`e:num`] SUBST1_TAC THEN
    MLMU_ASM "c1" [`e:num`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    SUBGOAL_THEN
     `(e * q) divides n0 /\ q divides (e * q) /\
      ~(((e * q) * q) divides n0)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        CONV_TAC NUMBER_RULE;
        DISCH_TAC THEN UNDISCH_TAC `~((q * q) divides n0)` THEN
        REWRITE_TAC[] THEN MATCH_MP_TAC(NUMBER_RULE
         `!q e n:num. ((e * q) * q) divides n ==> (q * q) divides n`) THEN
        EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MLMU_ASM "c2" [`e:num`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MLMU_ASM "c1" [`e * q`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;


let MLMU_SHIFT_CUBIC = prove
 (`!n0 q (m:bool) (a:complex) (c:num->complex) c1 c2 c3 aq bq.
        prime q /\
        ((q * q) divides n0 /\ ~(((q * q) * q) divides n0) /\ ~m /\
         aq = a /\ bq = Cx(&q) \/
         q divides n0 /\ ~((q * q) divides n0) /\ m /\
         a * a = Cx(&1) /\ aq = Cx(&0) /\ bq = --Cx(&1) \/
         ~(q divides n0) /\ a = Cx(&0) /\ aq = Cx(&0) /\ bq = Cx(&1)) /\
        (!e. e divides n0
             ==> c1 e =
                 ((if q divides e then Cx(&0) else a * c e) +
                  (if (e * q) divides n0 then c (e * q) else Cx(&0))) -
                 (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                  then Cx(&q) * c (e DIV q) else Cx(&0))) /\
        (!e. e divides n0
             ==> c2 e =
                 ((if q divides e then Cx(&0) else a * c1 e) +
                  (if (e * q) divides n0 then c1 (e * q) else Cx(&0))) -
                 (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                  then Cx(&q) * c1 (e DIV q) else Cx(&0))) /\
        (!e. e divides n0
             ==> c3 e =
                 ((if q divides e then Cx(&0) else a * c2 e) +
                  (if (e * q) divides n0 then c2 (e * q) else Cx(&0))) -
                 (if q divides e /\ ~(q divides (e DIV q)) /\ ~m
                  then Cx(&q) * c2 (e DIV q) else Cx(&0)))
        ==> !e. e divides n0 ==> c3 e + bq * c1 e = aq * c2 e`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "c1") (CONJUNCTS_THEN2 (LABEL_TAC "c2")
     (LABEL_TAC "c3"))))) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e. (e * q) DIV q = e` ASSUME_TAC THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[MULT_SYM] THEN ASM_SIMP_TAC[DIV_MULT];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN
     `!e. e divides n0 /\ (q * q) divides e
          ==> c1 e = Cx(&0) /\ c2 e = Cx(&0) /\ c3 e = Cx(&0)`
    (LABEL_TAC "top") THENL
     [X_GEN_TAC `e:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `q divides e` ASSUME_TAC THENL
       [UNDISCH_TAC `(q * q) divides e` THEN CONV_TAC NUMBER_RULE;
        ALL_TAC] THEN
      SUBGOAL_THEN `(e DIV q) * q = e` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
      SUBGOAL_THEN `q divides (e DIV q) /\ ~((e * q) divides n0)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(SPECL [`q:num`; `e DIV q`; `q:num`] DIVIDES_RMUL2_EQ) THEN
          ASM_REWRITE_TAC[];
          DISCH_TAC THEN UNDISCH_TAC `~(((q * q) * q) divides n0)` THEN
          REWRITE_TAC[] THEN MATCH_MP_TAC(NUMBER_RULE
           `!q e n:num. (q * q) divides e /\ (e * q) divides n
                        ==> ((q * q) * q) divides n`) THEN
          EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MLMU_ASM "c1" [`e:num`] SUBST1_TAC THEN
      MLMU_ASM "c2" [`e:num`] SUBST1_TAC THEN
      MLMU_ASM "c3" [`e:num`] SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `q divides e` THENL
     [SUBGOAL_THEN `(e DIV q) * q = e` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
      SUBGOAL_THEN `(e DIV q) divides n0` ASSUME_TAC THENL
       [MATCH_MP_TAC(NUMBER_RULE
         `!a q e n:num. a * q = e /\ e divides n ==> a divides n`) THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `e:num`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_CASES_TAC `q divides (e DIV q)` THENL
       [SUBGOAL_THEN `(q * q) divides e` ASSUME_TAC THENL
         [MATCH_MP_TAC(NUMBER_RULE
           `!q a e:num. q divides a /\ a * q = e
                        ==> (q * q) divides e`) THEN
          EXISTS_TAC `e DIV q` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MLMU_ASM "top" [`e:num`] STRIP_ASSUME_TAC THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
        ALL_TAC] THEN
      SUBGOAL_THEN `(e * q) divides n0 /\ (q * q) divides (e * q)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [SUBGOAL_THEN `e * q = (e DIV q) * (q * q)` SUBST1_TAC THENL
           [UNDISCH_TAC `(e DIV q) * q = e` THEN CONV_TAC NUM_RING;
            ALL_TAC] THEN
          MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[COPRIME_RMUL] THEN
          ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
          UNDISCH_TAC `q divides e` THEN CONV_TAC NUMBER_RULE];
        ALL_TAC] THEN
      MLMU_ASM "top" [`e * q`] STRIP_ASSUME_TAC THEN
      MLMU_ASM "c3" [`e:num`] SUBST1_TAC THEN
      MLMU_ASM "c2" [`e:num`] SUBST1_TAC THEN
      MLMU_ASM "c2" [`e DIV q`] SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `q divides n0` ASSUME_TAC THENL
     [UNDISCH_TAC `(q * q) divides n0` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(e * q) divides n0 /\ q divides (e * q) /\
      ((e * q) * q) divides n0 /\ (q * q) divides ((e * q) * q)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[] THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        CONV_TAC NUMBER_RULE;
        REWRITE_TAC[GSYM MULT_ASSOC] THEN
        MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[COPRIME_RMUL] THEN
        ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
        CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    MLMU_ASM "top" [`(e * q) * q`] STRIP_ASSUME_TAC THEN
    MLMU_ASM "c3" [`e:num`] SUBST1_TAC THEN
    MLMU_ASM "c2" [`e * q`] SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    MP_TAC(ISPECL [`n0:num`; `q:num`; `m:bool`; `a:complex`;
                   `c:num->complex`; `c1:num->complex`; `c2:num->complex`]
      MLMU_SHIFT_QUAD2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "q2a")] THEN
    MP_TAC(ISPECL [`n0:num`; `q:num`; `m:bool`; `a:complex`;
                   `c1:num->complex`; `c2:num->complex`; `c3:num->complex`]
      MLMU_SHIFT_QUAD2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "q2b")] THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MLMU_ASM "q2b" [`e:num`] SUBST1_TAC THEN
    MLMU_ASM "q2a" [`e:num`] SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(a:complex) * a = Cx(&1)` THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    MLMU_ASM "c3" [`e:num`] SUBST1_TAC THEN
    MLMU_ASM "c1" [`e:num`] SUBST1_TAC THEN
    MP_TAC(SPECL [`n0:num`; `q:num`; `m:bool`; `a:complex`;
                  `c2:num->complex`; `e:num`] MLMU_SHIFT_SCALAR) THEN
    MP_TAC(SPECL [`n0:num`; `q:num`; `m:bool`; `a:complex`;
                  `c:num->complex`; `e:num`] MLMU_SHIFT_SCALAR) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    CONV_TAC COMPLEX_RING]);;

(* A prime q with q^2 || L against L = n0 * M0.                              *)

let MLMU_Q2_FACTS = prove
 (`!n0 M0 L q.
        n0 * M0 = L /\ prime q /\ (q * q) divides L /\
        ~(((q * q) * q) divides L)
        ==> (~(q divides M0)
             ==> (q * q) divides n0 /\ ~(((q * q) * q) divides n0)) /\
            (q divides M0 /\ ~((q * q) divides M0)
             ==> q divides n0 /\ ~((q * q) divides n0)) /\
            ((q * q) divides M0 ==> ~(q divides n0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n0:num`; `M0:num`; `L:num`; `q:num`] MLMU_Q_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    DISCH_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~(((q * q) * q) divides L)` THEN REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC
     [`q divides n0`; `(q * q) divides M0`; `n0 * M0 = L`] THEN
    CONV_TAC NUMBER_RULE]);;


(* The classes: U^3 z + bq (U z) = aq (U^2 z) on the part, pointwise, with   *)
(* aq = a_q(f0), bq = q if q does not divide M0; aq = 0, bq = -1 if q        *)
(* divides M0 once; aq = 0, bq = 1 if q^2 divides M0.                        *)

let MLMU_C_CUBIC =
  let sh = `\(c:num->complex) (d:num).
              ((if q divides d then Cx(&0) else qcoefficient (&1) f0 q * c d) +
               (if (d * q) divides L DIV M0 then c (d * q) else Cx(&0))) -
              (if q divides d /\ ~(q divides (d DIV q)) /\ ~(q divides M0)
               then Cx(&q) * c (d DIV q) else Cx(&0))`
  and sh2 = `\(c:num->bool->complex) (d:num) (s:bool).
              ((if q divides d then Cx(&0) else qcoefficient (&1) f0 q * c d s)
               +
               (if (d * q) divides L DIV M0 then c (d * q) s else Cx(&0))) -
              (if q divides d /\ ~(q divides (d DIV q)) /\ ~(q divides M0)
               then Cx(&q) * c (d DIV q) s else Cx(&0))`
  and aqt = `if q divides M0 then Cx(&0) else qcoefficient (&1) f0 q`
  and bqt = `if q divides M0
             then (if (q * q) divides M0 then Cx(&1) else --Cx(&1))
             else Cx(&q)` in
  let inst c0 =
    ISPECL
     [`L DIV M0`; `q:num`; `q divides M0`; `qcoefficient (&1) f0 q`;
      c0; mk_comb(sh,c0); mk_comb(sh,mk_comb(sh,c0));
      mk_comb(sh,mk_comb(sh,mk_comb(sh,c0))); aqt; bqt] MLMU_SHIFT_CUBIC in
  let disj = lhand(rand(lhand(concl(inst `c0:num->complex`)))) in
  let cubic_tac c0 =
    MP_TAC(inst c0) THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `d:num`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[] in
  let c1t = mk_comb(sh2,`c:num->bool->complex`) in
  let c2t = mk_comb(sh2,c1t) in
  prove
 (`!L tp (sp:num->bool) M0 (f0:complex->complex) q.
     ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
     FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     prime q /\ (q * q) divides L /\ ~(((q * q) * q) divides L)
     ==> ?aq bq.
           ((~(q divides M0) /\ aq = qcoefficient (&1) f0 q /\ bq = Cx(&q)) \/
            (q divides M0 /\ ~((q * q) divides M0) /\
             aq = Cx(&0) /\ bq = --Cx(&1)) \/
            ((q * q) divides M0 /\ aq = Cx(&0) /\ bq = Cx(&1))) /\
           !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                          (ring_module complex_ring) /\
               (!l. prime l /\ ~(l IN sp)
                    ==> cohcarrier_hecke_t L tp l
                         (ring_module complex_ring) z =
                        SND(cohcarrier_h1 L tp (ring_module complex_ring))
                         (qcoefficient (&1) f0 l) z)
               ==> !x. x IN cohcarrier_gamma_h L tp
                       ==> cohcarrier_hecke_t L tp q
                            (ring_module complex_ring)
                            (cohcarrier_hecke_t L tp q
                              (ring_module complex_ring)
                              (cohcarrier_hecke_t L tp q
                                (ring_module complex_ring) z)) x +
                           bq *
                           cohcarrier_hecke_t L tp q
                            (ring_module complex_ring) z x =
                           aq *
                           cohcarrier_hecke_t L tp q
                            (ring_module complex_ring)
                            (cohcarrier_hecke_t L tp q
                              (ring_module complex_ring) z) x`,
  REPEAT GEN_TAC THEN MLMU_C_START_TAC [8;9;10] THEN
  DISCH_THEN(LABEL_TAC "aq" o REWRITE_RULE[MLMU_EXP_FACTS] o
             SPEC `q:num` o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN `q divides L` ASSUME_TAC THENL
   [UNDISCH_TAC `(q * q) divides L` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`L DIV M0`; `M0:num`; `L:num`; `q:num`] MLMU_Q2_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "q2")] THEN
  SUBGOAL_THEN disj ASSUME_TAC THENL
   [ASM_CASES_TAC `q divides M0` THENL
     [ASM_CASES_TAC `(q * q) divides M0` THENL
       [USE_THEN "q2" (fun th -> ASSUME_TAC(MATCH_MP
          (CONJUNCT2(CONJUNCT2 th)) (ASSUME `(q * q) divides M0`))) THEN
        USE_THEN "aq" (fun th -> MP_TAC(MATCH_MP th
          (CONJ (ASSUME `prime q`) (ASSUME `q divides M0`)))) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "q2" (fun th -> STRIP_ASSUME_TAC(MATCH_MP
          (CONJUNCT1(CONJUNCT2 th))
          (CONJ (ASSUME `q divides M0`)
                (ASSUME `~((q * q) divides M0)`)))) THEN
        USE_THEN "aq" (fun th -> MP_TAC(MATCH_MP th
          (CONJ (ASSUME `prime q`) (ASSUME `q divides M0`)))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN CONV_TAC COMPLEX_RING];
      USE_THEN "q2" (fun th -> STRIP_ASSUME_TAC(MATCH_MP
        (CONJUNCT1 th) (ASSUME `~(q divides M0)`))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->bool->int^2^2->complex` (fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY EXISTS_TAC [aqt; bqt] THEN CONJ_TAC THENL
     [ASM_CASES_TAC `q divides M0` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `(q * q) divides M0` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `z:int^2^2->complex` THEN DISCH_TAC THEN
    MP_TAC(SPEC `z:int^2^2->complex` (el 2 cs)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->bool->complex` (LABEL_TAC "exp")) THEN
    MP_TAC(SPECL [`q:num`; `c:num->bool->complex`; `z:int^2^2->complex`]
      (el 3 cs)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e1") THEN
    MP_TAC(SPECL
     [`q:num`; c1t;
      `cohcarrier_hecke_t L tp q (ring_module complex_ring)
        (z:int^2^2->complex)`] (el 3 cs)) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e2") THEN
    MP_TAC(SPECL
     [`q:num`; c2t;
      `cohcarrier_hecke_t L tp q (ring_module complex_ring)
        (cohcarrier_hecke_t L tp q (ring_module complex_ring)
          (z:int^2^2->complex))`] (el 3 cs)) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(LABEL_TAC "e3") THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MLMU_ASM "e3" [`x:int^2^2`] SUBST1_TAC THEN
    MLMU_ASM "e2" [`x:int^2^2`] SUBST1_TAC THEN
    MLMU_ASM "e1" [`x:int^2^2`] SUBST1_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD;
             ASSUME `FINITE {d | d divides L DIV M0}`] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(COMPLEX_RING
     `(x3:complex) + r * x1 = a * x2 /\ y3 + r * y1 = a * y2
      ==> (x3 * wt + y3 * wf) + r * (x1 * wt + y1 * wf) =
          a * (x2 * wt + y2 * wf)`) THEN
    CONJ_TAC THENL
     [cubic_tac `\d:num. (c:num->bool->complex) d T`;
      cubic_tac `\d:num. (c:num->bool->complex) d F`])));;

(* ========================================================================= *)
(* 4. THE DESCENT DATA. The ring R0 generated by the eigenvalues outside sp  *)
(* is a domain; its field of fractions kf maps to the complex numbers        *)
(* (extending the inclusion) and to rk (extending e).                        *)
(* ========================================================================= *)

let MLMU_DESCENT_DATA = prove
 (`!(sp:num->bool) (rk:B ring) M0 (f0:complex->complex) (e:complex->B).
     field rk /\
     ring_monomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},rk)
            e
     ==> ?(kf:(complex#complex->bool)ring) uc ur hf.
           field kf /\ ring_char kf = 0 /\
           ring_monomorphism(kf,complex_ring) uc /\
           ring_monomorphism(kf,rk) ur /\
           (!r. r IN ring_carrier
                      (subring_generated complex_ring
                        {qcoefficient (&1) f0 l |
                         prime l /\ ~(l divides M0) /\ ~(l IN sp)})
                ==> hf r IN ring_carrier kf /\ uc(hf r) = r /\
                    ur(hf r) = e r) /\
           (!a. a IN ring_carrier kf
                ==> ?x y. x IN ring_carrier
                               (subring_generated complex_ring
                                 {qcoefficient (&1) f0 l |
                                  prime l /\ ~(l divides M0) /\
                                  ~(l IN sp)}) /\
                          y IN ring_carrier
                               (subring_generated complex_ring
                                 {qcoefficient (&1) f0 l |
                                  prime l /\ ~(l divides M0) /\
                                  ~(l IN sp)}) /\
                          ~(y = Cx(&0)) /\
                          ring_mul kf (hf y) a = hf x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `r0 = subring_generated complex_ring
          {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)}`
          THEN
  SUBGOAL_THEN
   `integral_domain (r0:complex ring) /\ ring_0 r0 = Cx(&0) /\
    ring_monomorphism(r0,complex_ring) (\x:complex. x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r0" THEN
    REWRITE_TAC[SUBRING_GENERATED; COMPLEX_RING_CLAUSES;
                RING_MONOMORPHISM_INCLUSION] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_SUBRING_GENERATED THEN
    REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPEC `r0:complex ring` FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r0:complex ring`; `fraction_ring (r0:complex ring)`;
    `ring_fractionate (r0:complex ring) {a | ring_regular r0 a}`;
    `complex_ring`; `\x:complex. x`] FRACTION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r0:complex ring`; `fraction_ring (r0:complex ring)`;
    `ring_fractionate (r0:complex ring) {a | ring_regular r0 a}`;
    `rk:B ring`; `e:complex->B`] FRACTION_FIELD_MAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_char (fraction_ring (r0:complex ring)) = 0`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`fraction_ring (r0:complex ring)`; `complex_ring`;
      `fraction_field_map
        (r0:complex ring,fraction_ring r0)
        (ring_fractionate r0 {a | ring_regular r0 a})
        complex_ring (\x:complex. x)`] RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_CHAR_COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!r. r IN ring_carrier r0
        ==> ring_fractionate (r0:complex ring) {a | ring_regular r0 a} r IN
            ring_carrier (fraction_ring r0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r0:complex ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`fraction_ring (r0:complex ring)`;
    `fraction_field_map
      (r0:complex ring,fraction_ring r0)
      (ring_fractionate r0 {a | ring_regular r0 a})
      complex_ring (\x:complex. x)`;
    `fraction_field_map
      (r0:complex ring,fraction_ring r0)
      (ring_fractionate r0 {a | ring_regular r0 a})
      (rk:B ring) (e:complex->B)`;
    `ring_fractionate (r0:complex ring) {a | ring_regular r0 a}`] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 5. THE DESCENT. In the coordinates x of a class z over a field fl that    *)
(* receives kf by u, "z is in the part of the system" is a linear system     *)
(* with rows in kf: one row for each prime l outside sp and each h of the    *)
(* group, with the entries T_l(b i) h - al l * b i h (al l the eigenvalue    *)
(* in kf).                                                                   *)
(* ========================================================================= *)

let mlmu_rows =
 `{(\i. ring_sub kf
         (cohcarrier_hecke_t L tp l (ring_module (kf:K ring))
           (\y. ring_of_int kf ((b:num->int^2^2->int) i y)) h)
         (ring_mul kf ((al:num->K) l) (ring_of_int kf (b i h)))) |
   l,h | prime l /\ ~(l IN (sp:num->bool)) /\
         h IN cohcarrier_gamma_h L tp}`;;

let MLMU_PART_ROWS_CARRIER = prove
 (`!(kf:K ring) L (tp:int->bool) (sp:num->bool) (b:num->int^2^2->int)
    (al:num->K).
        (!l. prime l /\ ~(l IN sp) ==> al l IN ring_carrier kf)
        ==> !r i. r IN {(\i. ring_sub kf
                              (cohcarrier_hecke_t L tp l (ring_module kf)
                                (\y. ring_of_int kf (b i y)) h)
                              (ring_mul kf (al l) (ring_of_int kf (b i h)))) |
                        l,h | prime l /\ ~(l IN sp) /\
                              h IN cohcarrier_gamma_h L tp}
                  ==> r i IN ring_carrier kf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB THEN
  ASM_SIMP_TAC[MLMU_HECKE_T_VALUES; RING_MUL; RING_OF_INT]);;

let MLMU_PART_ROWS = prove
 (`!(kf:K ring) (fl:C ring) (u:K->C) L (tp:int->bool) (sp:num->bool) n
    (b:num->int^2^2->int) (al:num->K) (x:num->C) (z:int^2^2->C).
        ring_homomorphism(kf,fl) u /\
        tp subgroup_of unit_group(integer_mod_ring L) /\
        (!l. prime l /\ ~(l IN sp) ==> al l IN ring_carrier kf) /\
        (!i. i IN 1..n ==> x i IN ring_carrier fl) /\
        (!h. h IN cohcarrier_gamma_h L tp
             ==> z h = ring_sum fl (1..n)
                        (\i. ring_mul fl (x i) (ring_of_int fl (b i h))))
        ==> ((!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module fl) z =
                      SND(cohcarrier_h1 L tp (ring_module fl))
                       (u(al l)) z) <=>
             (!r. r IN {(\i. ring_sub kf
                              (cohcarrier_hecke_t L tp l (ring_module kf)
                                (\y. ring_of_int kf (b i y)) h)
                              (ring_mul kf (al l) (ring_of_int kf (b i h)))) |
                        l,h | prime l /\ ~(l IN sp) /\
                              h IN cohcarrier_gamma_h L tp}
                  ==> ring_sum fl (1..n)
                        (\i. ring_mul fl (x i) (u(r i))) = ring_0 fl))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "zexp"))))) THEN
  SUBGOAL_THEN
   `!l h. prime l /\ ~(l IN sp) /\ h IN cohcarrier_gamma_h L tp
          ==> ring_sum fl (1..n)
               (\i. ring_mul fl ((x:num->C) i)
                 ((u:K->C)
                   (ring_sub kf
                     (cohcarrier_hecke_t L tp l (ring_module kf)
                       (\y. ring_of_int kf ((b:num->int^2^2->int) i y)) h)
                     (ring_mul kf (al l) (ring_of_int kf (b i h)))))) =
              ring_sub fl
               (cohcarrier_hecke_t L tp l (ring_module fl)
                 (z:int^2^2->C) h)
               (ring_mul fl (u(al l)) (z h)) /\
              cohcarrier_hecke_t L tp l (ring_module fl) z h IN
              ring_carrier fl /\
              ring_mul fl (u(al l)) (z h) IN ring_carrier fl`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `prime l` THEN ASM_REWRITE_TAC[PRIME_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `fl:C ring`; `u:K->C`; `L:num`; `tp:int->bool`;
      `l:num`; `n:num`; `b:num->int^2^2->int`; `x:num->C`;
      `z:int^2^2->C`] MLMU_CLASS_ROWS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(al:num->K) l` o CONJUNCT1 o CONJUNCT2 o
               CONJUNCT2) THEN
    ASM_SIMP_TAC[MLMU_HECKE_T_VALUES] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kf:K ring` THEN ASM_SIMP_TAC[];
      MLMU_ASM "zexp" [`h:int^2^2`] SUBST1_TAC THEN REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_GSPEC; MLPT_H1_EIGEN_POINTWISE] THEN EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "eig") THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `h:int^2^2`] THEN STRIP_TAC THEN
    MLMU_ASM "key" [`l:num`; `h:int^2^2`]
     (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
    MLMU_ASM "eig" [`l:num`] (MP_TAC o SPEC `h:int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "rw") THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    MLMU_ASM "key" [`l:num`; `h:int^2^2`] STRIP_ASSUME_TAC THEN
    MLMU_ASM "rw" [`l:num`; `h:int^2^2`] MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

(* ------------------------------------------------------------------------- *)
(* The data of the descent in one predicate: the level and the newform, a    *)
(* field kf with monomorphisms uc to the complex numbers and ur to rk, the   *)
(* eigenvalues al l in kf (their images are a_l(f0) and c l), and a Z-basis  *)
(* b 1, ..., b n of the integer parabolic homs.                              *)
(* ------------------------------------------------------------------------- *)

let mlmu_descent = new_definition
 `mlmu_descent L (tp:int->bool) (sp:num->bool) M0 (f0:complex->complex)
               (kf:K ring) (uc:K->complex) (rk:B ring) (ur:K->B)
               (al:num->K) (c:num->B) n (b:num->int^2^2->int) <=>
        ~(L = 0) /\ tp = group_carrier(unit_group(integer_mod_ring L)) /\
        FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
        M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
        gamma0_normalized_eigenform M0 2 f0 /\
        field kf /\ field rk /\ ring_char rk = 0 /\
        ring_monomorphism(kf,complex_ring) uc /\
        ring_monomorphism(kf,rk) ur /\
        (!l. prime l /\ ~(l IN sp)
             ==> al l IN ring_carrier kf /\
                 uc(al l) = qcoefficient (&1) f0 l /\ ur(al l) = c l) /\
        (!i j. i IN 1..n /\ j IN 1..n /\ b i = b j ==> i = j) /\
        module_basis integer_ring
         (subgroup_generated
           (FST(product_module (cohcarrier_gamma_h L tp)
                 (\x:int^2^2. ring_module integer_ring)))
           (period_parabolic_homs (cohcarrier_gamma_h L tp)
                                  (ring_module integer_ring)),
          SND(product_module (cohcarrier_gamma_h L tp)
               (\x:int^2^2. ring_module integer_ring)))
         (IMAGE b (1..n)) /\
        ring_char kf = 0`;;

(* A statement that the simplifier would use as a rewrite of every term x i  *)
(* is kept among the assumptions under a double negation.                    *)

let MLMU_HIDE lbl th = LABEL_TAC lbl (MATCH_MP (TAUT `p ==> ~ ~p`) th);;

let MLMU_SHOW lbl (ttac:thm_tactic) =
  USE_THEN lbl (fun th -> ttac (MATCH_MP (TAUT `~ ~p ==> p`) th));;

(* The start of the descent lemmas: from a hypothesis mlmu_descent .. /\ ..  *)
(* assume the pieces (top = tp reversed), the coordinates over the complex   *)
(* numbers (labels clC, spC, hidden inC) and over rk (clR, spR, inR), the    *)
(* independence over kf (hidden inK), and pass the other hypotheses on.      *)

let MLMU_DESCENT_TAC (k:thm list -> tactic) =
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let ds = CONJUNCTS(GEN_REWRITE_RULE I [mlmu_descent] (hd cs)) in
    let d i = el i ds in
    let co fth chth =
      CONJUNCTS(MATCH_MP MLMU_COORDINATES
       (end_itlist CONJ [d 0; d 1; d 14; d 15; fth; chth])) in
    let cc = co FIELD_COMPLEX_RING RING_CHAR_COMPLEX_RING
    and cr = co (d 9) (d 10)
    and ck = co (d 8) (d 16) in
    MAP_EVERY ASSUME_TAC
     [d 0; SYM(d 1); d 2; d 3; d 4; d 5; d 6; d 7; d 8; d 9; d 10;
      d 11; d 12;
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (d 11);
      MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (d 12)] THEN
    LABEL_TAC "al" (d 13) THEN
    LABEL_TAC "clC" (el 0 cc) THEN LABEL_TAC "spC" (el 1 cc) THEN
    MLMU_HIDE "inC" (el 2 cc) THEN
    LABEL_TAC "clR" (el 0 cr) THEN LABEL_TAC "spR" (el 1 cr) THEN
    MLMU_HIDE "inR" (el 2 cr) THEN MLMU_HIDE "inK" (el 2 ck) THEN
    MLMU_TP_TAC THEN k (tl cs));;

(* From z = RESTRICTION s (\h. t): the values of z on s.                     *)

let MLMU_POINTWISE th =
  REWRITE_RULE[] (CONJUNCT2(GEN_REWRITE_RULE I [RESTRICTION_UNIQUE_ALT] th));;

(* A class of the part over the complex numbers that is not zero and has     *)
(* coordinates in kf: the class of uc o v for an echelon solution v of the   *)
(* rows over kf.                                                             *)

let MLMU_RATIONAL_CLASS = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b
     ==> ?v z. (!i. i IN 1..n ==> v i IN ring_carrier kf) /\
               (!h. h IN cohcarrier_gamma_h L tp
                    ==> z h =
                        ring_sum complex_ring (1..n)
                         (\i. ring_mul complex_ring (uc(v i))
                               (ring_of_int complex_ring (b i h)))) /\
               z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                          (ring_module complex_ring) /\
               (!l. prime l /\ ~(l IN sp)
                    ==> cohcarrier_hecke_t L tp l
                         (ring_module complex_ring) z =
                        SND(cohcarrier_h1 L tp (ring_module complex_ring))
                         (qcoefficient (&1) f0 l) z) /\
               ?h. h IN cohcarrier_gamma_h L tp /\ ~(z h = Cx(&0))`,
  REPEAT GEN_TAC THEN MLMU_DESCENT_TAC (fun _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN sp) ==> (al:num->K) l IN ring_carrier kf`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MLMU_ASM "al" [`l:num`] (ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `L:num`; `tp:int->bool`; `sp:num->bool`;
    `b:num->int^2^2->int`; `al:num->K`] MLMU_PART_ROWS_CARRIER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "rwk") THEN
  MP_TAC(ISPECL [`kf:K ring`; `1..n`; mlmu_rows] MLMU_ECHELON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `pv:num->bool` (X_CHOOSE_THEN `w:num->num->K`
   (MLMU_SPLIT_LAST (fun good ->
  MP_TAC(SPECL [`L:num`; `tp:int->bool`; `sp:num->bool`; `M0:num`;
                `f0:complex->complex`] MLMU_C_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:int^2^2->complex`
   (X_CHOOSE_THEN `x0:int^2^2` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0")) STRIP_ASSUME_TAC))) THEN
  MLMU_ASM "spC" [`z0:int^2^2->complex`]
   (X_CHOOSE_THEN `y0:num->complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "z0exp" o MLMU_POINTWISE))) THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `complex_ring`; `uc:K->complex`; `L:num`; `tp:int->bool`;
    `sp:num->bool`; `n:num`; `b:num->int^2^2->int`; `al:num->K`;
    `y0:num->complex`; `z0:int^2^2->complex`] MLMU_PART_ROWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MLMU_ASM "al" [`l:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
    MLMU_ASM "e0" [`l:num`] ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "y0sol") THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `complex_ring`; `uc:K->complex`; `1..n`; mlmu_rows;
    `pv:num->bool`; `w:num->num->K`] MLMU_SOLUTIONS_MONOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; FIELD_COMPLEX_RING] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ACCEPT_TAC good];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y0:num->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun yexp ->
  ASM_CASES_TAC `pv:num->bool = {}` THENL
   [UNDISCH_TAC `~((z0:int^2^2->complex) x0 = Cx(&0))` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    MLMU_ASM "z0exp" [`x0:int^2^2`] SUBST1_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum complex_ring (1..n) (\i:num. ring_0 complex_ring)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MP_TAC(SPEC `i:num` yexp) THEN
      ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[RING_OF_INT];
      REWRITE_TAC[RING_SUM_0; COMPLEX_RING_CLAUSES]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `p:num`) THEN
  SUBGOAL_THEN `p IN 1..n` ASSUME_TAC THENL
   [UNDISCH_TAC `(pv:num->bool) SUBSET 1..n` THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(w:num->num->K) p`;
    `RESTRICTION (cohcarrier_gamma_h L tp)
      (\h. ring_sum complex_ring (1..n)
            (\i. ring_mul complex_ring ((uc:K->complex)((w:num->num->K) p i))
                  (ring_of_int complex_ring
                    ((b:num->int^2^2->int) i h))))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    SIMP_TAC[RESTRICTION];
    USE_THEN "clC" (MP_TAC o SPEC
     `\i:num. (uc:K->complex)((w:num->num->K) p i)`) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
    MP_TAC(ISPECL
     [`kf:K ring`; `complex_ring`; `uc:K->complex`; `L:num`;
      `tp:int->bool`; `sp:num->bool`; `n:num`; `b:num->int^2^2->int`;
      `al:num->K`; `\i:num. (uc:K->complex)((w:num->num->K) p i)`;
      `RESTRICTION (cohcarrier_gamma_h L tp)
        (\h. ring_sum complex_ring (1..n)
              (\i. ring_mul complex_ring
                    ((uc:K->complex)((w:num->num->K) p i))
                    (ring_of_int complex_ring
                      ((b:num->int^2^2->int) i h))))`]
     MLMU_PART_ROWS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [X_GEN_TAC `r:num->K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`kf:K ring`; `complex_ring`; `uc:K->complex`; `1..n`;
        `(w:num->num->K) p`; `r:num->K`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `l:num` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    MLMU_ASM "al" [`l:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_IMP; GSYM NOT_FORALL_THM] THEN
  DISCH_THEN(LABEL_TAC "zero") THEN
  MLMU_SHOW "inK" (MP_TAC o SPEC `(w:num->num->K) p`) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `complex_ring`; `uc:K->complex`;
      `ring_sum kf (1..n)
        (\i. ring_mul kf ((w:num->num->K) p i)
              (ring_of_int kf ((b:num->int^2^2->int) i h)))`]
     RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `complex_ring`; `uc:K->complex`; `1..n`;
      `(w:num->num->K) p`;
      `\i:num. ring_of_int (kf:K ring) ((b:num->int^2^2->int) i h)`]
     RING_HOMOMORPHISM_SUM_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`)] THEN
    USE_THEN "zero" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(h:int^2^2) IN cohcarrier_gamma_h L tp`))) THEN
    REWRITE_TAC[RESTRICTION] THEN ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL]]))))));;

(* The two bridges between the classes of the part and the solutions of the  *)
(* rows: a solution over the complex numbers is the coordinate vector of a   *)
(* class of the part, and a class of the part over rk has coordinates that   *)
(* solve the rows.                                                           *)

let MLMU_SOLUTION_IN_PART = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b
     ==> !y. (!i. i IN 1..n ==> y i IN ring_carrier complex_ring) /\
             (!r. r IN {(\i. ring_sub kf
                              (cohcarrier_hecke_t L tp l (ring_module kf)
                                (\y. ring_of_int kf (b i y)) h)
                              (ring_mul kf (al l) (ring_of_int kf (b i h)))) |
                        l,h | prime l /\ ~(l IN sp) /\
                              h IN cohcarrier_gamma_h L tp}
                  ==> ring_sum complex_ring (1..n)
                        (\i. ring_mul complex_ring (y i) (uc(r i))) =
                      ring_0 complex_ring)
             ==> ?z. (!h. h IN cohcarrier_gamma_h L tp
                          ==> z h =
                              ring_sum complex_ring (1..n)
                               (\i. ring_mul complex_ring (y i)
                                     (ring_of_int complex_ring (b i h)))) /\
                     z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                                (ring_module complex_ring) /\
                     (!l. prime l /\ ~(l IN sp)
                          ==> cohcarrier_hecke_t L tp l
                               (ring_module complex_ring) z =
                              SND(cohcarrier_h1 L tp
                                   (ring_module complex_ring))
                               (qcoefficient (&1) f0 l) z)`,
  REPEAT GEN_TAC THEN MLMU_DESCENT_TAC (fun _ -> ALL_TAC) THEN
  X_GEN_TAC `y:num->complex` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ysol")) THEN
  EXISTS_TAC
   `RESTRICTION (cohcarrier_gamma_h L tp)
     (\h. ring_sum complex_ring (1..n)
           (\i. ring_mul complex_ring ((y:num->complex) i)
                 (ring_of_int complex_ring ((b:num->int^2^2->int) i h))))` THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION];
    MLMU_ASM "clC" [`y:num->complex`] ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `complex_ring`; `uc:K->complex`; `L:num`; `tp:int->bool`;
    `sp:num->bool`; `n:num`; `b:num->int^2^2->int`; `al:num->K`;
    `y:num->complex`;
    `RESTRICTION (cohcarrier_gamma_h L tp)
      (\h. ring_sum complex_ring (1..n)
            (\i. ring_mul complex_ring ((y:num->complex) i)
                  (ring_of_int complex_ring
                    ((b:num->int^2^2->int) i h))))`] MLMU_PART_ROWS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MLMU_ASM "al" [`l:num`] (ACCEPT_TAC o CONJUNCT1);
      SIMP_TAC[RESTRICTION]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [USE_THEN "ysol" ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `l:num` THEN
  DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
  MLMU_ASM "al" [`l:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[]);;

let MLMU_PART_SOLUTION = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b
     ==> !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module rk) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module rk) z =
                      SND(cohcarrier_h1 L tp (ring_module rk)) (c l) z)
             ==> ?x. (!i. i IN 1..n ==> x i IN ring_carrier rk) /\
                     (!h. h IN cohcarrier_gamma_h L tp
                          ==> z h =
                              ring_sum rk (1..n)
                               (\i. ring_mul rk (x i)
                                     (ring_of_int rk (b i h)))) /\
                     (!r. r IN {(\i. ring_sub kf
                              (cohcarrier_hecke_t L tp l (ring_module kf)
                                (\y. ring_of_int kf (b i y)) h)
                              (ring_mul kf (al l) (ring_of_int kf (b i h)))) |
                        l,h | prime l /\ ~(l IN sp) /\
                              h IN cohcarrier_gamma_h L tp}
                          ==> ring_sum rk (1..n)
                                (\i. ring_mul rk (x i) (ur(r i))) =
                              ring_0 rk)`,
  REPEAT GEN_TAC THEN MLMU_DESCENT_TAC (fun _ -> ALL_TAC) THEN
  X_GEN_TAC `z:int^2^2->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zeig")) THEN
  MLMU_ASM "spR" [`z:int^2^2->B`]
   (X_CHOOSE_THEN `x:num->B` (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "zexp" o MLMU_POINTWISE))) THEN
  EXISTS_TAC `x:num->B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `rk:B ring`; `ur:K->B`; `L:num`; `tp:int->bool`;
    `sp:num->bool`; `n:num`; `b:num->int^2^2->int`; `al:num->K`;
    `x:num->B`; `z:int^2^2->B`] MLMU_PART_ROWS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    MLMU_ASM "al" [`l:num`] (ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `l:num` THEN DISCH_TAC THEN
  MLMU_ASM "al" [`l:num`] STRIP_ASSUME_TAC THEN ASM_REWRITE_TAC[] THEN
  MLMU_ASM "zeig" [`l:num`] ACCEPT_TAC);;

(* An operator T_t that is the scalar uc vk on the part over the complex     *)
(* numbers, vk in kf, is the scalar ur vk on the part over rk.               *)

let MLMU_SCALAR_TRANSFER = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b t vk.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b /\
     ~(t = 0) /\ vk IN ring_carrier kf /\
     (!z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                     (ring_module complex_ring) /\
          (!l. prime l /\ ~(l IN sp)
               ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                   SND(cohcarrier_h1 L tp (ring_module complex_ring))
                    (qcoefficient (&1) f0 l) z)
          ==> !x. x IN cohcarrier_gamma_h L tp
                  ==> cohcarrier_hecke_t L tp t
                       (ring_module complex_ring) z x = uc vk * z x)
     ==> !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module rk) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module rk) z =
                      SND(cohcarrier_h1 L tp (ring_module rk)) (c l) z)
             ==> cohcarrier_hecke_t L tp t (ring_module rk) z =
                 SND(cohcarrier_h1 L tp (ring_module rk)) (ur vk) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP MLMU_SOLUTION_IN_PART (CONJUNCT1 th)) THEN
    MP_TAC(MATCH_MP MLMU_PART_SOLUTION (CONJUNCT1 th)) THEN MP_TAC th) THEN
  MLMU_DESCENT_TAC (fun rest ->
    MAP_EVERY ASSUME_TAC [el 0 rest; el 1 rest] THEN
    LABEL_TAC "cfact" (el 2 rest)) THEN
  DISCH_THEN(LABEL_TAC "psol") THEN DISCH_THEN(LABEL_TAC "sinp") THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `L:num`; `tp:int->bool`; `sp:num->bool`;
    `b:num->int^2^2->int`; `al:num->K`] MLMU_PART_ROWS_CARRIER) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MLMU_ASM "al" [`l:num`] (ACCEPT_TAC o CONJUNCT1);
    DISCH_THEN(LABEL_TAC "rwk")] THEN
  X_GEN_TAC `z:int^2^2->B` THEN DISCH_TAC THEN
  MLMU_ASM "psol" [`z:int^2^2->B`]
   (X_CHOOSE_THEN `x:num->B` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[MLPT_H1_EIGEN_POINTWISE] THEN X_GEN_TAC `h:int^2^2` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `complex_ring`; `rk:B ring`; `uc:K->complex`; `ur:K->B`;
    `1..n`; mlmu_rows;
    `\i:num. ring_sub kf
       (cohcarrier_hecke_t L tp t (ring_module (kf:K ring))
         (\y. ring_of_int kf ((b:num->int^2^2->int) i y)) (h:int^2^2))
       (ring_mul kf vk (ring_of_int kf (b i h)))`]
   MLMU_RELATION_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; FIELD_COMPLEX_RING] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUB THEN
      ASM_SIMP_TAC[MLMU_HECKE_T_VALUES; RING_MUL; RING_OF_INT];
      ALL_TAC] THEN
    X_GEN_TAC `y:num->complex` THEN DISCH_TAC THEN
    MLMU_ASM "sinp" [`y:num->complex`]
     (X_CHOOSE_THEN `zc:int^2^2->complex` (CONJUNCTS_THEN2
       (LABEL_TAC "zcexp") ASSUME_TAC)) THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `complex_ring`; `uc:K->complex`; `L:num`;
      `tp:int->bool`; `t:num`; `n:num`; `b:num->int^2^2->int`;
      `y:num->complex`; `zc:int^2^2->complex`] MLMU_CLASS_ROWS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `vk:K` o CONJUNCT1 o CONJUNCT2 o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MLMU_ASM "cfact" [`zc:int^2^2->complex`] (MP_TAC o SPEC `h:int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
                COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:num->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `rk:B ring`; `ur:K->B`; `L:num`; `tp:int->bool`;
    `t:num`; `n:num`; `b:num->int^2^2->int`; `x:num->B`;
    `z:int^2^2->B`] MLMU_CLASS_ROWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `vk:K` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(MESON[RING_SUB_EQ_0]
   `!r (a:B) b. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_sub r a b = ring_0 r ==> a = b`) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MLMU_HECKE_T_VALUES];
    MATCH_MP_TAC RING_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(h:int^2^2) IN cohcarrier_gamma_h L tp`))) THEN
      REWRITE_TAC[RING_SUM]]]);;

(* The descent data exist under the hypotheses of the statements.            *)

let MLMU_DESCENT_EXISTS = prove
 (`!L (sp:num->bool) (rk:B ring) (c:num->B) M0 (f0:complex->complex)
    (e:complex->B) tp.
     ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     field rk /\ ring_char rk = 0 /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_monomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},rk)
            e /\
     (!l. prime l /\ ~(l IN sp) ==> e(qcoefficient (&1) f0 l) = c l) /\
     tp = group_carrier(unit_group(integer_mod_ring L))
     ==> ?(kf:(complex#complex->bool)ring) uc ur al n b hf.
           mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b /\
           (!r. r IN ring_carrier
                      (subring_generated complex_ring
                        {qcoefficient (&1) f0 l |
                         prime l /\ ~(l divides M0) /\ ~(l IN sp)})
                ==> hf r IN ring_carrier kf /\ uc(hf r) = r /\
                    ur(hf r) = e r) /\
           (!a. a IN ring_carrier kf
                ==> ?x y. x IN ring_carrier
                               (subring_generated complex_ring
                                 {qcoefficient (&1) f0 l |
                                  prime l /\ ~(l divides M0) /\
                                  ~(l IN sp)}) /\
                          y IN ring_carrier
                               (subring_generated complex_ring
                                 {qcoefficient (&1) f0 l |
                                  prime l /\ ~(l divides M0) /\
                                  ~(l IN sp)}) /\
                          ~(y = Cx(&0)) /\
                          ring_mul kf (hf y) a = hf x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL
   [`sp:num->bool`; `rk:B ring`; `M0:num`; `f0:complex->complex`;
    `e:complex->B`] MLMU_DESCENT_DATA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `kf:(complex#complex->bool)ring`
   (X_CHOOSE_THEN `uc:(complex#complex->bool)->complex`
    (X_CHOOSE_THEN `ur:(complex#complex->bool)->B`
     (X_CHOOSE_THEN `hf:complex->complex#complex->bool`
       STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`]
    MLMU_INT_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->int^2^2->int`
   (fun bth ->
  MAP_EVERY EXISTS_TAC
   [`kf:(complex#complex->bool)ring`; `uc:(complex#complex->bool)->complex`;
    `ur:(complex#complex->bool)->B`;
    `\l:num. (hf:complex->complex#complex->bool) (qcoefficient (&1) f0 l)`;
    `n:num`; `b:num->int^2^2->int`;
    `hf:complex->complex#complex->bool`] THEN
  REWRITE_TAC[mlmu_descent] THEN
  ASM_REWRITE_TAC[CONJUNCT1 bth; CONJUNCT2 bth] THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) f0 l IN
    ring_carrier
     (subring_generated complex_ring
       {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBRING_GENERATED_INC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_ELIM_THM] THEN
    EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((l:num) IN sp)` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M0:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `qcoefficient (&1) f0 l`) THEN
  ASM_SIMP_TAC[]))));;

(* A row r0 over kf that vanishes on the coordinates of every class of the   *)
(* part over the complex numbers vanishes on the coordinates of the classes  *)
(* of the part over rk.                                                      *)

let MLMU_ROW_TRANSFER = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b (r0:num->K).
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b /\
     (!i. i IN 1..n ==> r0 i IN ring_carrier kf) /\
     (!y z. (!i. i IN 1..n ==> y i IN ring_carrier complex_ring) /\
            (!h. h IN cohcarrier_gamma_h L tp
                 ==> z h =
                     ring_sum complex_ring (1..n)
                      (\i. ring_mul complex_ring (y i)
                            (ring_of_int complex_ring (b i h)))) /\
            z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                       (ring_module complex_ring) /\
            (!l. prime l /\ ~(l IN sp)
                 ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                     SND(cohcarrier_h1 L tp (ring_module complex_ring))
                      (qcoefficient (&1) f0 l) z)
            ==> ring_sum complex_ring (1..n)
                 (\i. ring_mul complex_ring (y i) (uc(r0 i))) =
                ring_0 complex_ring)
     ==> !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module rk) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module rk) z =
                      SND(cohcarrier_h1 L tp (ring_module rk)) (c l) z)
             ==> ?x. (!i. i IN 1..n ==> x i IN ring_carrier rk) /\
                     (!h. h IN cohcarrier_gamma_h L tp
                          ==> z h =
                              ring_sum rk (1..n)
                               (\i. ring_mul rk (x i)
                                     (ring_of_int rk (b i h)))) /\
                     ring_sum rk (1..n)
                      (\i. ring_mul rk (x i) (ur(r0 i))) = ring_0 rk`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP MLMU_SOLUTION_IN_PART (CONJUNCT1 th)) THEN
    MP_TAC(MATCH_MP MLMU_PART_SOLUTION (CONJUNCT1 th)) THEN MP_TAC th) THEN
  MLMU_DESCENT_TAC (fun rest ->
    ASSUME_TAC (el 0 rest) THEN LABEL_TAC "cfact" (el 1 rest)) THEN
  DISCH_THEN(LABEL_TAC "psol") THEN DISCH_THEN(LABEL_TAC "sinp") THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `L:num`; `tp:int->bool`; `sp:num->bool`;
    `b:num->int^2^2->int`; `al:num->K`] MLMU_PART_ROWS_CARRIER) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MLMU_ASM "al" [`l:num`] (ACCEPT_TAC o CONJUNCT1);
    DISCH_THEN(LABEL_TAC "rwk")] THEN
  X_GEN_TAC `z:int^2^2->B` THEN DISCH_TAC THEN
  MLMU_ASM "psol" [`z:int^2^2->B`]
   (X_CHOOSE_THEN `x:num->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x:num->B` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`kf:K ring`; `complex_ring`; `rk:B ring`; `uc:K->complex`; `ur:K->B`;
    `1..n`; mlmu_rows; `r0:num->K`] MLMU_RELATION_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG; FIELD_COMPLEX_RING] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:num->complex` THEN DISCH_TAC THEN
    MLMU_ASM "sinp" [`y:num->complex`]
     (X_CHOOSE_THEN `zc:int^2^2->complex` STRIP_ASSUME_TAC) THEN
    MLMU_ASM "cfact" [`y:num->complex`; `zc:int^2^2->complex`] ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:num->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;


(* A relation T(T z) + uc v0 z = uc v1 (T z) on the part over the complex    *)
(* numbers, v0 and v1 in kf, holds on the part over rk with ur v0, ur v1.    *)

let MLMU_QUAD_TRANSFER = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b t v0 v1.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b /\
     ~(t = 0) /\ v0 IN ring_carrier kf /\ v1 IN ring_carrier kf /\
     (!z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                     (ring_module complex_ring) /\
          (!l. prime l /\ ~(l IN sp)
               ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                   SND(cohcarrier_h1 L tp (ring_module complex_ring))
                    (qcoefficient (&1) f0 l) z)
          ==> !x. x IN cohcarrier_gamma_h L tp
                  ==> cohcarrier_hecke_t L tp t (ring_module complex_ring)
                       (cohcarrier_hecke_t L tp t
                         (ring_module complex_ring) z) x +
                      uc v0 * z x =
                      uc v1 *
                      cohcarrier_hecke_t L tp t
                       (ring_module complex_ring) z x)
     ==> !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module rk) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module rk) z =
                      SND(cohcarrier_h1 L tp (ring_module rk)) (c l) z)
             ==> !x. x IN cohcarrier_gamma_h L tp
                     ==> ring_add rk
                          (cohcarrier_hecke_t L tp t (ring_module rk)
                            (cohcarrier_hecke_t L tp t (ring_module rk) z) x)
                          (ring_mul rk (ur v0) (z x)) =
                         ring_mul rk (ur v1)
                          (cohcarrier_hecke_t L tp t (ring_module rk) z x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN MP_TAC th) THEN
  MLMU_DESCENT_TAC (fun rest ->
    MAP_EVERY ASSUME_TAC [el 0 rest; el 1 rest; el 2 rest] THEN
    LABEL_TAC "cfact" (el 3 rest)) THEN
  X_GEN_TAC `z:int^2^2->B` THEN DISCH_TAC THEN
  X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `tp:int->bool`; `sp:num->bool`; `M0:num`;
    `f0:complex->complex`; `kf:K ring`; `uc:K->complex`; `rk:B ring`;
    `ur:K->B`; `al:num->K`; `c:num->B`; `n:num`; `b:num->int^2^2->int`;
    `\i:num. ring_sub kf
       (ring_add kf
         (cohcarrier_hecke_t L tp t (ring_module (kf:K ring))
           (cohcarrier_hecke_t L tp t (ring_module kf)
             (\y. ring_of_int kf ((b:num->int^2^2->int) i y)))
           (h:int^2^2))
         (ring_mul kf v0 (ring_of_int kf (b i h))))
       (ring_mul kf v1
         (cohcarrier_hecke_t L tp t (ring_module kf)
           (\y. ring_of_int kf (b i y)) h))`] MLMU_ROW_TRANSFER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUB THEN
      ASM_SIMP_TAC[MLMU_HECKE_T_VALUES; RING_ADD; RING_MUL; RING_OF_INT];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:num->complex`; `zc:int^2^2->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `complex_ring`; `uc:K->complex`; `L:num`;
      `tp:int->bool`; `t:num`; `n:num`; `b:num->int^2^2->int`;
      `y:num->complex`; `zc:int^2^2->complex`] MLMU_CLASS_ROWS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`v0:K`; `v1:K`] o CONJUNCT2 o CONJUNCT2 o
               CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MLMU_ASM "cfact" [`zc:int^2^2->complex`] (MP_TAC o SPEC `h:int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->B` (MLMU_SPLIT_LAST (fun rel ->
  MP_TAC(ISPECL
   [`kf:K ring`; `rk:B ring`; `ur:K->B`; `L:num`; `tp:int->bool`;
    `t:num`; `n:num`; `b:num->int^2^2->int`; `x:num->B`;
    `z:int^2^2->B`] MLMU_CLASS_ROWS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v0:K`; `v1:K`] o CONJUNCT2 o CONJUNCT2 o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(TRANS (SYM th) rel)) THEN
  MATCH_MP_TAC(MESON[RING_SUB_EQ_0]
   `!r (a:B) b. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_sub r a b = ring_0 r ==> a = b`) THEN
  SUBGOAL_THEN
   `(ur:K->B) v0 IN ring_carrier rk /\ ur v1 IN ring_carrier rk /\
    (z:int^2^2->B) h IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(fun th -> SUBST1_TAC(MATCH_MP th
        (ASSUME `(h:int^2^2) IN cohcarrier_gamma_h L tp`))) THEN
      REWRITE_TAC[RING_SUM]];
    ASM_SIMP_TAC[MLMU_HECKE_T_VALUES; RING_ADD; RING_MUL]]))));;


(* A relation x2 + a0 x0 = a1 x1 between classes, read on the group.         *)

let MLMU_H1_QUAD_POINTWISE = prove
 (`!M (H:int->bool) (rk:B ring) a0 a1 (x0:int^2^2->B) x1 x2.
        (!h. h IN cohcarrier_gamma_h M H
             ==> ring_add rk (x2 h) (ring_mul rk a0 (x0 h)) =
                 ring_mul rk a1 (x1 h))
        ==> group_mul (FST(cohcarrier_h1 M H (ring_module rk))) x2
             (SND(cohcarrier_h1 M H (ring_module rk)) a0 x0) =
            SND(cohcarrier_h1 M H (ring_module rk)) a1 x1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ring_module; COHCARRIER_H1_OPS; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* A scalar by which T_t acts on the part over the complex numbers is the    *)
(* image of an element of kf: the quotient of the values of T_t z and z at   *)
(* a point, for a class z of the part with coordinates in kf.                *)

let MLMU_SCALAR_RATIONAL = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b t a.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b /\ ~(t = 0) /\
     (!z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                     (ring_module complex_ring) /\
          (!l. prime l /\ ~(l IN sp)
               ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                   SND(cohcarrier_h1 L tp (ring_module complex_ring))
                    (qcoefficient (&1) f0 l) z)
          ==> !x. x IN cohcarrier_gamma_h L tp
                  ==> cohcarrier_hecke_t L tp t
                       (ring_module complex_ring) z x = a * z x)
     ==> ?vk. vk IN ring_carrier kf /\ uc vk = a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP MLMU_RATIONAL_CLASS (CONJUNCT1 th)) THEN MP_TAC th) THEN
  MLMU_DESCENT_TAC (fun rest ->
    ASSUME_TAC (el 0 rest) THEN LABEL_TAC "cfact" (el 1 rest)) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->K` (X_CHOOSE_THEN `z:int^2^2->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zexp")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `h:int^2^2` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `?dk nk. dk IN ring_carrier kf /\ nk IN ring_carrier kf /\
            (uc:K->complex) dk = z (h:int^2^2) /\
            uc nk = cohcarrier_hecke_t L tp t (ring_module complex_ring) z h`
  (X_CHOOSE_THEN `dk:K` (X_CHOOSE_THEN `nk:K`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "ed") (LABEL_TAC "en")))))) THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_sum kf (1..n)
        (\i. ring_mul kf ((v:num->K) i)
              (ring_of_int kf ((b:num->int^2^2->int) i h)))`;
      `ring_sum kf (1..n)
        (\i. ring_mul kf ((v:num->K) i)
              (cohcarrier_hecke_t L tp t (ring_module (kf:K ring))
                (\y. ring_of_int kf ((b:num->int^2^2->int) i y))
                (h:int^2^2)))`] THEN
    REWRITE_TAC[RING_SUM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`kf:K ring`; `complex_ring`; `uc:K->complex`; `1..n`; `v:num->K`;
        `\i:num. ring_of_int (kf:K ring) ((b:num->int^2^2->int) i h)`]
       RING_HOMOMORPHISM_SUM_MUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`)] THEN
      CONV_TAC SYM_CONV THEN MLMU_ASM "zexp" [`h:int^2^2`] ACCEPT_TAC;
      MP_TAC(ISPECL
       [`kf:K ring`; `complex_ring`; `uc:K->complex`; `1..n`; `v:num->K`;
        `\i:num. cohcarrier_hecke_t L tp t (ring_module (kf:K ring))
                  (\y. ring_of_int kf ((b:num->int^2^2->int) i y))
                  (h:int^2^2)`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG; MLMU_HECKE_T_VALUES]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`kf:K ring`; `complex_ring`; `uc:K->complex`; `L:num`;
        `tp:int->bool`; `t:num`; `n:num`; `b:num->int^2^2->int`;
        `\i:num. (uc:K->complex)((v:num->K) i)`; `z:int^2^2->complex`]
       MLMU_CLASS_ROWS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
    ALL_TAC] THEN
  MLMU_ASM "cfact" [`z:int^2^2->complex`] (MP_TAC o SPEC `h:int^2^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(dk:K = ring_0 kf)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`kf:K ring`; `complex_ring`; `uc:K->complex`; `dk:K`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul kf nk (ring_inv kf (dk:K))` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  MP_TAC(ISPECL [`kf:K ring`; `dk:K`] FIELD_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `uc:K->complex`) THEN
  ASM_SIMP_TAC[RING_INV; COMPLEX_RING_CLAUSES;
    MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`);
    MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`)] THEN
  CONV_TAC COMPLEX_RING);;


(* The descent data at the level L give descent data at the level M0, with   *)
(* another integer basis; there T_q is a good operator for a prime q that    *)
(* does not divide M0, so a_q(f0) is the image of an element of kf.          *)

let MLMU_PRIME_NZ = prove
 (`!q. prime q ==> ~(q = 0)`,
  GEN_TAC THEN ASM_CASES_TAC `q = 0` THEN ASM_REWRITE_TAC[PRIME_0]);;

let MLMU_COEFF_RATIONAL = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b q.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b /\
     prime q /\ ~(q divides M0)
     ==> ?vk. vk IN ring_carrier kf /\ uc vk = qcoefficient (&1) f0 q`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let ds = CONJUNCTS(GEN_REWRITE_RULE I [mlmu_descent] (el 0 cs)) in
    let d i = el i ds in
    let m0nz = MATCH_MP (MESON[DIVIDES_ZERO]
                `!m l. ~(l = 0) /\ m divides l ==> ~(m = 0)`)
                (CONJ (d 0) (d 4))
    and prm = MATCH_MP (MESON[DIVIDES_TRANS]
                `!(sp:num->bool) m l.
                    (!q. prime q /\ q divides l ==> q IN sp) /\ m divides l
                    ==> !q. prime q /\ q divides m ==> q IN sp`)
                (CONJ (d 3) (d 4))
    and top0 = `group_carrier(unit_group(integer_mod_ring M0))` in
    let hc = [m0nz; REFL top0; d 2; prm; SPEC `M0:num` DIVIDES_REFL;
              d 5; d 6; d 7] in
    X_CHOOSE_THEN `n':num` (X_CHOOSE_THEN `b':num->int^2^2->int`
     (fun bth ->
        let dd0 = EQ_MP
         (SYM(REWR_CONV mlmu_descent
           `mlmu_descent M0 (group_carrier(unit_group(integer_mod_ring M0)))
             sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n' b'`))
         (end_itlist CONJ
           (hc @ [d 8; d 9; d 10; d 11; d 12; d 13; CONJUNCT1 bth;
                  CONJUNCT2 bth; d 16])) in
        let cg = MATCH_MP MLMU_C_GOOD
                  (end_itlist CONJ (hc @ [el 1 cs; el 2 cs])) in
        ACCEPT_TAC(MATCH_MP MLMU_SCALAR_RATIONAL
         (end_itlist CONJ [dd0; MATCH_MP MLMU_PRIME_NZ (el 1 cs); cg]))))
     (MATCH_MP MLMU_INT_BASIS (CONJ m0nz (REFL top0)))));;

(* The bound norm(a) < q + 1 over the complex numbers, read over rk.         *)

let MLMU_BOUND_TRANSFER = prove
 (`!(kf:K ring) uc (rk:B ring) ur vk q.
        ring_monomorphism(kf,complex_ring) uc /\
        ring_monomorphism(kf,rk) ur /\
        vk IN ring_carrier kf /\ norm(uc vk) < &q + &1
        ==> ~(ring_pow rk (ur vk) 2 =
              ring_pow rk (ring_of_num rk (q + 1)) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(kf,complex_ring) (uc:K->complex)`)) THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(kf,rk) (ur:K->B)`)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_pow kf (vk:K) 2 = ring_pow kf (ring_of_num kf (q + 1)) 2`
  MP_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(kf,rk) (ur:K->B)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM;
      MATCH_MP RING_HOMOMORPHISM_POW
       (ASSUME `ring_homomorphism(kf,rk) (ur:K->B)`);
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
       (ASSUME `ring_homomorphism(kf,rk) (ur:K->B)`)];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `uc:K->complex`) THEN
  ASM_SIMP_TAC[RING_OF_NUM;
    MATCH_MP RING_HOMOMORPHISM_POW
     (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`);
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`)] THEN
  REWRITE_TAC[COMPLEX_RING_POW; COMPLEX_RING_OF_NUM] THEN
  REWRITE_TAC[COMPLEX_RING
   `(x:complex) pow 2 = y pow 2 <=> x = y \/ x = --y`] THEN
  DISCH_THEN(DISJ_CASES_THEN (fun th ->
    UNDISCH_TAC `norm((uc:K->complex) vk) < &q + &1` THEN
    REWRITE_TAC[th])) THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_CX; GSYM REAL_OF_NUM_ADD] THEN
  REAL_ARITH_TAC);;


(* The image under ur of an element vk of kf is tied to uc vk through a      *)
(* ring r0 with a lift hf to kf of its two maps (to the complex numbers the  *)
(* inclusion, to rk the map e).                                              *)

let MLMU_TIE = prove
 (`!(kf:K ring) uc (rk:B ring) ur (r0:complex ring) (hf:complex->K)
    (e:complex->B) vk.
        ring_monomorphism(kf,complex_ring) uc /\
        ring_homomorphism(kf,rk) ur /\
        (!r. r IN ring_carrier r0
             ==> hf r IN ring_carrier kf /\ uc(hf r) = r /\
                 ur(hf r) = e r) /\
        vk IN ring_carrier kf
        ==> !x y. x IN ring_carrier r0 /\ y IN ring_carrier r0 /\
                  y * uc vk = x
                  ==> ring_mul rk (e y) (ur vk) = e x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hf") ASSUME_TAC))) THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(kf,complex_ring) (uc:K->complex)`)) THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `y:complex`] THEN STRIP_TAC THEN
  MLMU_ASM "hf" [`x:complex`] STRIP_ASSUME_TAC THEN
  MLMU_ASM "hf" [`y:complex`] STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `ring_mul kf ((hf:complex->K) y) vk = hf x` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(kf,complex_ring) (uc:K->complex)` THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[RING_MUL; COMPLEX_RING_CLAUSES;
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`)];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `ur:K->B`) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism(kf,rk) (ur:K->B)`)]);;


(* The same for a relation T(T(T z)) + uc v0 (T z) = uc v1 (T(T z)).         *)

let MLMU_CUBIC_TRANSFER = prove
 (`!L tp sp M0 f0 (kf:K ring) uc (rk:B ring) ur al c n b t v0 v1.
     mlmu_descent L tp sp M0 f0 kf uc rk ur al c n b /\
     ~(t = 0) /\ v0 IN ring_carrier kf /\ v1 IN ring_carrier kf /\
     (!z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                     (ring_module complex_ring) /\
          (!l. prime l /\ ~(l IN sp)
               ==> cohcarrier_hecke_t L tp l (ring_module complex_ring) z =
                   SND(cohcarrier_h1 L tp (ring_module complex_ring))
                    (qcoefficient (&1) f0 l) z)
          ==> !x. x IN cohcarrier_gamma_h L tp
                  ==> cohcarrier_hecke_t L tp t (ring_module complex_ring)
                       (cohcarrier_hecke_t L tp t (ring_module complex_ring)
                         (cohcarrier_hecke_t L tp t
                           (ring_module complex_ring) z)) x +
                      uc v0 *
                      cohcarrier_hecke_t L tp t
                       (ring_module complex_ring) z x =
                      uc v1 *
                      cohcarrier_hecke_t L tp t (ring_module complex_ring)
                       (cohcarrier_hecke_t L tp t
                         (ring_module complex_ring) z) x)
     ==> !z. z IN period_parabolic_homs (cohcarrier_gamma_h L tp)
                                        (ring_module rk) /\
             (!l. prime l /\ ~(l IN sp)
                  ==> cohcarrier_hecke_t L tp l (ring_module rk) z =
                      SND(cohcarrier_h1 L tp (ring_module rk)) (c l) z)
             ==> !x. x IN cohcarrier_gamma_h L tp
                     ==> ring_add rk
                          (cohcarrier_hecke_t L tp t (ring_module rk)
                            (cohcarrier_hecke_t L tp t (ring_module rk)
                              (cohcarrier_hecke_t L tp t (ring_module rk)
                                z)) x)
                          (ring_mul rk (ur v0)
                            (cohcarrier_hecke_t L tp t (ring_module rk)
                              z x)) =
                         ring_mul rk (ur v1)
                          (cohcarrier_hecke_t L tp t (ring_module rk)
                            (cohcarrier_hecke_t L tp t (ring_module rk) z)
                            x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th) THEN MP_TAC th) THEN
  MLMU_DESCENT_TAC (fun rest ->
    MAP_EVERY ASSUME_TAC [el 0 rest; el 1 rest; el 2 rest] THEN
    LABEL_TAC "cfact" (el 3 rest)) THEN
  X_GEN_TAC `z:int^2^2->B` THEN DISCH_TAC THEN
  X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `tp:int->bool`; `sp:num->bool`; `M0:num`;
    `f0:complex->complex`; `kf:K ring`; `uc:K->complex`; `rk:B ring`;
    `ur:K->B`; `al:num->K`; `c:num->B`; `n:num`; `b:num->int^2^2->int`;
    `\i:num. ring_sub kf
       (ring_add kf
         (cohcarrier_hecke_t L tp t (ring_module (kf:K ring))
           (cohcarrier_hecke_t L tp t (ring_module kf)
             (cohcarrier_hecke_t L tp t (ring_module kf)
               (\y. ring_of_int kf ((b:num->int^2^2->int) i y))))
           (h:int^2^2))
         (ring_mul kf v0
           (cohcarrier_hecke_t L tp t (ring_module kf)
             (\y. ring_of_int kf (b i y)) h)))
       (ring_mul kf v1
         (cohcarrier_hecke_t L tp t (ring_module kf)
           (cohcarrier_hecke_t L tp t (ring_module kf)
             (\y. ring_of_int kf (b i y))) h))`] MLMU_ROW_TRANSFER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_SUB THEN
      ASM_SIMP_TAC[MLMU_HECKE_T_VALUES; RING_ADD; RING_MUL];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:num->complex`; `zc:int^2^2->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`kf:K ring`; `complex_ring`; `uc:K->complex`; `L:num`;
      `tp:int->bool`; `t:num`; `n:num`; `b:num->int^2^2->int`;
      `y:num->complex`; `zc:int^2^2->complex`] MLMU_CLASS_ROWS3) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`v0:K`; `v1:K`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MLMU_ASM "cfact" [`zc:int^2^2->complex`] (MP_TAC o SPEC `h:int^2^2`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int^2^2->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:num->B` (MLMU_SPLIT_LAST (fun rel ->
  MP_TAC(ISPECL
   [`kf:K ring`; `rk:B ring`; `ur:K->B`; `L:num`; `tp:int->bool`;
    `t:num`; `n:num`; `b:num->int^2^2->int`; `x:num->B`;
    `z:int^2^2->B`] MLMU_CLASS_ROWS3) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `h:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v0:K`; `v1:K`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(TRANS (SYM th) rel)) THEN
  MATCH_MP_TAC(MESON[RING_SUB_EQ_0]
   `!r (a:B) b. a IN ring_carrier r /\ b IN ring_carrier r
                ==> ring_sub r a b = ring_0 r ==> a = b`) THEN
  SUBGOAL_THEN
   `(ur:K->B) v0 IN ring_carrier rk /\ ur v1 IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `kf:K ring` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[MLMU_HECKE_T_VALUES; RING_ADD; RING_MUL]]))));;


(* Integrality over the integers passes from uc vk to ur vk.                 *)

let MLMU_INTEGRAL_TRANSFER = prove
 (`!(kf:K ring) uc (rk:B ring) ur vk.
        ring_monomorphism(kf,complex_ring) uc /\
        ring_homomorphism(kf,rk) ur /\
        vk IN ring_carrier kf /\
        integral_element (integer_ring,complex_ring)
                         (ring_of_int complex_ring) (uc vk)
        ==> integral_element (integer_ring,rk) (ring_of_int rk) (ur vk)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
   (ASSUME `ring_monomorphism(kf,complex_ring) (uc:K->complex)`)) THEN
  SUBGOAL_THEN `ring_of_int (rk:B ring) = (ur:K->B) o ring_of_int kf`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(kf,rk) (ur:K->B)`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_int complex_ring = (uc:K->complex) o ring_of_int kf`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM;
      MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
       (ASSUME `ring_homomorphism(kf,complex_ring) (uc:K->complex)`)];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC INTEGRAL_ELEMENT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `kf:K ring` THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
  MATCH_MP_TAC(ISPECL
   [`integer_ring`; `kf:K ring`; `complex_ring`; `ring_of_int (kf:K ring)`;
    `uc:K->complex`; `vk:K`] INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

(* ========================================================================= *)
(* 6. THE THEOREMS. Their common start: the eleven common hypotheses give    *)
(* the descent data at tp = all units; the continuation gets the common      *)
(* hypotheses, those on the prime, and the three statements of the data.     *)
(* ========================================================================= *)

let MLMU_FINAL_TAC
    (k:thm list -> thm list -> thm -> thm -> thm -> tactic) =
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let hs = map (fun i -> el i cs) (0--10) in
    MP_TAC(MATCH_MP MLMU_DESCENT_EXISTS
     (end_itlist CONJ
       (hs @ [REFL `group_carrier(unit_group(integer_mod_ring L))`]))) THEN
    DISCH_THEN(X_CHOOSE_THEN `kf:(complex#complex->bool)ring`
     (X_CHOOSE_THEN `uc:(complex#complex->bool)->complex`
      (X_CHOOSE_THEN `ur:(complex#complex->bool)->B`
       (X_CHOOSE_THEN `al:num->complex#complex->bool`
        (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `b:num->int^2^2->int`
         (X_CHOOSE_THEN `hf:complex->complex#complex->bool`
          (fun dth ->
             k hs (funpow 11 tl cs) (CONJUNCT1 dth)
               (CONJUNCT1(CONJUNCT2 dth))
               (CONJUNCT2(CONJUNCT2 dth)))))))))));;

(* The eight hypotheses of the lemmas over the complex numbers.              *)

let MLMU_HC hs =
  [el 0 hs; REFL `group_carrier(unit_group(integer_mod_ring L))`;
   el 1 hs; el 2 hs; el 5 hs; el 6 hs; el 7 hs; el 8 hs];;

(* (DS) At a prime q that divides M0 and L exactly once, U_q is the scalar   *)
(* a_q(f0) = 1 or -1 on the part.                                            *)

let ML_DSCALAR = prove
 (`!L (sp:num->bool) (rk:B ring) (c:num->B) M0 (f0:complex->complex)
   (e:complex->B) q.
     ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     field rk /\ ring_char rk = 0 /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_monomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},rk)
            e /\
     (!l. prime l /\ ~(l IN sp) ==> e(qcoefficient (&1) f0 l) = c l) /\
     prime q /\ q divides M0 /\ ~(q EXP 2 divides L)
     ==> ?u. ((qcoefficient (&1) f0 q = Cx(&1) /\ u = ring_1 rk) \/
              (qcoefficient (&1) f0 q = --Cx(&1) /\
               u = ring_neg rk (ring_1 rk))) /\
             !z. z IN period_parabolic_homs
                       (cohcarrier_gamma_h L
                         (group_carrier(unit_group(integer_mod_ring L))))
                       (ring_module rk) /\
                 (!l. prime l /\ ~(l IN sp)
                      ==> cohcarrier_hecke_t L
                            (group_carrier(unit_group(integer_mod_ring L))) l
                            (ring_module rk) z =
                          SND(cohcarrier_h1 L
                               (group_carrier(unit_group(integer_mod_ring L)))
                               (ring_module rk)) (c l) z)
                 ==> cohcarrier_hecke_t L
                       (group_carrier(unit_group(integer_mod_ring L))) q
                       (ring_module rk) z =
                     SND(cohcarrier_h1 L
                          (group_carrier(unit_group(integer_mod_ring L)))
                          (ring_module rk)) u z`,
  REPEAT GEN_TAC THEN
  MLMU_FINAL_TAC (fun hs qs dd _ _ ->
    let ds = CONJUNCTS(GEN_REWRITE_RULE I [mlmu_descent] dd) in
    let huc = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 11 ds)
    and hur = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 12 ds) in
    let csc = MATCH_MP MLMU_C_SCALAR
     (end_itlist CONJ
       (MLMU_HC hs @
        [el 0 qs; el 1 qs; REWRITE_RULE[MLMU_EXP_FACTS] (el 2 qs)])) in
    let q0 = MATCH_MP MLMU_PRIME_NZ (el 0 qs) in
    let fin vk =
      MP_TAC(ISPECL
       [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`;
        `sp:num->bool`; `M0:num`; `f0:complex->complex`;
        `kf:(complex#complex->bool)ring`;
        `uc:(complex#complex->bool)->complex`; `rk:B ring`;
        `ur:(complex#complex->bool)->B`;
        `al:num->complex#complex->bool`; `c:num->B`; `n:num`;
        `b:num->int^2^2->int`; `q:num`; vk] MLMU_SCALAR_TRANSFER) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[dd; q0] THEN SIMP_TAC[RING_1; RING_NEG] THEN
        MP_TAC(CONJUNCT2 csc) THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 huc;
                     MATCH_MP RING_HOMOMORPHISM_NEG huc; RING_1;
                     COMPLEX_RING_CLAUSES];
        SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 hur;
                 MATCH_MP RING_HOMOMORPHISM_NEG hur; RING_1]] in
    DISJ_CASES_TAC (CONJUNCT1 csc) THENL
     [EXISTS_TAC `ring_1 (rk:B ring)` THEN ASM_REWRITE_TAC[] THEN
      fin `ring_1 (kf:(complex#complex->bool)ring)`;
      EXISTS_TAC `ring_neg (rk:B ring) (ring_1 rk)` THEN
      ASM_REWRITE_TAC[] THEN
      fin `ring_neg (kf:(complex#complex->bool)ring) (ring_1 kf)`]));;

(* (DG) At a prime q that does not divide L, T_q is a scalar a on the part;  *)
(* a is tied to a_q(f0), a quotient of elements of the ring of e.            *)

let ML_DGOOD = prove
 (`!L (sp:num->bool) (rk:B ring) (c:num->B) M0 (f0:complex->complex)
   (e:complex->B) q.
     ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     field rk /\ ring_char rk = 0 /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_monomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},rk)
            e /\
     (!l. prime l /\ ~(l IN sp) ==> e(qcoefficient (&1) f0 l) = c l) /\
     prime q /\ ~(q divides L)
     ==> (?x y. x IN ring_carrier
                     (subring_generated complex_ring
                       {qcoefficient (&1) f0 l |
                        prime l /\ ~(l divides M0) /\ ~(l IN sp)}) /\
                y IN ring_carrier
                     (subring_generated complex_ring
                       {qcoefficient (&1) f0 l |
                        prime l /\ ~(l divides M0) /\ ~(l IN sp)}) /\
                ~(y = Cx(&0)) /\ y * qcoefficient (&1) f0 q = x) /\
         ?a. a IN ring_carrier rk /\
             (!x y. x IN ring_carrier
                         (subring_generated complex_ring
                           {qcoefficient (&1) f0 l |
                            prime l /\ ~(l divides M0) /\ ~(l IN sp)}) /\
                    y IN ring_carrier
                         (subring_generated complex_ring
                           {qcoefficient (&1) f0 l |
                            prime l /\ ~(l divides M0) /\ ~(l IN sp)}) /\
                    y * qcoefficient (&1) f0 q = x
                    ==> ring_mul rk (e y) a = e x) /\
             !z. z IN period_parabolic_homs
                       (cohcarrier_gamma_h L
                         (group_carrier(unit_group(integer_mod_ring L))))
                       (ring_module rk) /\
                 (!l. prime l /\ ~(l IN sp)
                      ==> cohcarrier_hecke_t L
                            (group_carrier(unit_group(integer_mod_ring L))) l
                            (ring_module rk) z =
                          SND(cohcarrier_h1 L
                               (group_carrier(unit_group(integer_mod_ring L)))
                               (ring_module rk)) (c l) z)
                 ==> cohcarrier_hecke_t L
                       (group_carrier(unit_group(integer_mod_ring L))) q
                       (ring_module rk) z =
                     SND(cohcarrier_h1 L
                          (group_carrier(unit_group(integer_mod_ring L)))
                          (ring_module rk)) a z`,
  REPEAT GEN_TAC THEN
  MLMU_FINAL_TAC (fun hs qs dd hfth frac ->
    let ds = CONJUNCTS(GEN_REWRITE_RULE I [mlmu_descent] dd) in
    let huc = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 11 ds)
    and hur = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 12 ds) in
    let cg = MATCH_MP MLMU_C_GOOD
     (end_itlist CONJ (MLMU_HC hs @ [el 0 qs; el 1 qs])) in
    let q0 = MATCH_MP MLMU_PRIME_NZ (el 0 qs) in
    X_CHOOSE_THEN `vk:complex#complex->bool` STRIP_ASSUME_TAC
     (MATCH_MP MLMU_SCALAR_RATIONAL (end_itlist CONJ [dd; q0; cg])) THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `vk:complex#complex->bool` frac) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:complex` THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:complex` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o
        AP_TERM `uc:(complex#complex->bool)->complex`) THEN
      ASM_SIMP_TAC[hfth; COMPLEX_RING_CLAUSES;
                   MATCH_MP RING_HOMOMORPHISM_MUL huc];
      ALL_TAC] THEN
    EXISTS_TAC `(ur:(complex#complex->bool)->B) vk` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `kf:(complex#complex->bool)ring` THEN
      ASM_REWRITE_TAC[hur];
      MP_TAC(MATCH_MP MLMU_TIE
       (end_itlist CONJ
         [el 11 ds; hur; hfth;
          ASSUME `(vk:complex#complex->bool) IN ring_carrier kf`])) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`;
        `sp:num->bool`; `M0:num`; `f0:complex->complex`;
        `kf:(complex#complex->bool)ring`;
        `uc:(complex#complex->bool)->complex`; `rk:B ring`;
        `ur:(complex#complex->bool)->B`;
        `al:num->complex#complex->bool`; `c:num->B`; `n:num`;
        `b:num->int^2^2->int`; `q:num`; `vk:complex#complex->bool`]
       MLMU_SCALAR_TRANSFER) THEN
      ANTS_TAC THENL
       [MP_TAC cg THEN ASM_REWRITE_TAC[dd; q0]; REWRITE_TAC[]]]));;

(* (DC) At a prime q that divides L exactly twice: U^3 + b U = a U^2 on the  *)
(* part, a integral over the integers; b = q and a the image of a_q(f0) if   *)
(* q does not divide M0; a = 0, b = -1 if q divides M0 once; a = 0, b = 1    *)
(* if q^2 divides M0. In every case b is a unit, so the kernel of U^2 on     *)
(* the part is the kernel of U.                                              *)

let ML_DCUBIC = prove
 (`!L (sp:num->bool) (rk:B ring) (c:num->B) M0 (f0:complex->complex)
   (e:complex->B) q.
     ~(L = 0) /\ FINITE sp /\ (!q. prime q /\ q divides L ==> q IN sp) /\
     field rk /\ ring_char rk = 0 /\
     M0 divides L /\ newform M0 2 f0 /\ qcoefficient (&1) f0 1 = Cx(&1) /\
     gamma0_normalized_eigenform M0 2 f0 /\
     ring_monomorphism
      (subring_generated complex_ring
        {qcoefficient (&1) f0 l | prime l /\ ~(l divides M0) /\ ~(l IN sp)},rk)
            e /\
     (!l. prime l /\ ~(l IN sp) ==> e(qcoefficient (&1) f0 l) = c l) /\
     prime q /\ q EXP 2 divides L /\ ~(q EXP 3 divides L)
     ==> ?a b. a IN ring_carrier rk /\
               integral_element (integer_ring,rk) (ring_of_int rk) a /\
               ((~(q divides M0) /\ b = ring_of_num rk q /\
                 (!x y. x IN ring_carrier
                             (subring_generated complex_ring
                               {qcoefficient (&1) f0 l |
                                prime l /\ ~(l divides M0) /\ ~(l IN sp)}) /\
                        y IN ring_carrier
                             (subring_generated complex_ring
                               {qcoefficient (&1) f0 l |
                                prime l /\ ~(l divides M0) /\ ~(l IN sp)}) /\
                        y * qcoefficient (&1) f0 q = x
                        ==> ring_mul rk (e y) a = e x)) \/
                (q divides M0 /\ ~(q EXP 2 divides M0) /\
                 a = ring_0 rk /\ b = ring_neg rk (ring_1 rk)) \/
                (q EXP 2 divides M0 /\ a = ring_0 rk /\ b = ring_1 rk)) /\
               !z. z IN period_parabolic_homs
                         (cohcarrier_gamma_h L
                           (group_carrier(unit_group(integer_mod_ring L))))
                         (ring_module rk) /\
                   (!l. prime l /\ ~(l IN sp)
                        ==> cohcarrier_hecke_t L
                              (group_carrier(unit_group(integer_mod_ring L)))
                              l (ring_module rk) z =
                            SND(cohcarrier_h1 L
                                (group_carrier(unit_group(integer_mod_ring L)))
                                (ring_module rk)) (c l) z)
                   ==> group_mul
                        (FST(cohcarrier_h1 L
                              (group_carrier(unit_group(integer_mod_ring L)))
                              (ring_module rk)))
                        (cohcarrier_hecke_t L
                          (group_carrier(unit_group(integer_mod_ring L))) q
                          (ring_module rk)
                          (cohcarrier_hecke_t L
                            (group_carrier(unit_group(integer_mod_ring L))) q
                            (ring_module rk)
                            (cohcarrier_hecke_t L
                              (group_carrier(unit_group(integer_mod_ring L)))
                              q (ring_module rk) z)))
                        (SND(cohcarrier_h1 L
                              (group_carrier(unit_group(integer_mod_ring L)))
                              (ring_module rk)) b
                          (cohcarrier_hecke_t L
                            (group_carrier(unit_group(integer_mod_ring L))) q
                            (ring_module rk) z)) =
                       SND(cohcarrier_h1 L
                            (group_carrier(unit_group(integer_mod_ring L)))
                            (ring_module rk)) a
                         (cohcarrier_hecke_t L
                           (group_carrier(unit_group(integer_mod_ring L))) q
                           (ring_module rk)
                           (cohcarrier_hecke_t L
                             (group_carrier(unit_group(integer_mod_ring L)))
                             q (ring_module rk) z))`,
  REPEAT GEN_TAC THEN
  MLMU_FINAL_TAC (fun hs qs dd hfth _ ->
    let ds = CONJUNCTS(GEN_REWRITE_RULE I [mlmu_descent] dd) in
    let huc = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 11 ds)
    and hur = MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM (el 12 ds) in
    let q0 = MATCH_MP MLMU_PRIME_NZ (el 0 qs) in
    let cc = MATCH_MP MLMU_C_CUBIC
     (end_itlist CONJ
       (MLMU_HC hs @
        [el 0 qs; REWRITE_RULE[MLMU_EXP_FACTS] (el 1 qs);
         REWRITE_RULE[MLMU_EXP_FACTS] (el 2 qs)])) in
    let one = ISPEC `kf:(complex#complex->bool)ring` RING_1 in
    let negmem = MATCH_MP RING_NEG one in
    let ucneg = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG huc) one
    and urneg = MATCH_MP (MATCH_MP RING_HOMOMORPHISM_NEG hur) one in
    let int0 = MATCH_MP INTEGRAL_ELEMENT_0
                (ISPEC `rk:B ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) in
    let pci = MATCH_MP
     (REWRITE_RULE[prime_coeffs_integral]
       (MATCH_MP PRIME_COEFFS_INTEGRAL_NORMALIZED_EIGENFORM
         (CONJ (MATCH_MP (MESON[DIVIDES_ZERO]
                  `!m l. ~(l = 0) /\ m divides l ==> ~(m = 0)`)
                 (CONJ (el 0 hs) (el 5 hs))) (el 8 hs)))) (el 0 qs) in
    let rel_tac v0t v1t =
      X_GEN_TAC `z:int^2^2->B` THEN DISCH_TAC THEN
      MATCH_MP_TAC MLMU_H1_QUAD_POINTWISE THEN
      MP_TAC(ISPECL
       [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`;
        `sp:num->bool`; `M0:num`; `f0:complex->complex`;
        `kf:(complex#complex->bool)ring`;
        `uc:(complex#complex->bool)->complex`; `rk:B ring`;
        `ur:(complex#complex->bool)->B`;
        `al:num->complex#complex->bool`; `c:num->B`; `n:num`;
        `b:num->int^2^2->int`; `q:num`; v0t; v1t] MLMU_CUBIC_TRANSFER) THEN
      ANTS_TAC THENL
       [REMOVE_THEN "crel" MP_TAC THEN
        ASM_REWRITE_TAC[dd; q0; RING_0; RING_1; negmem; RING_OF_NUM; ucneg;
          COMPLEX_RING_OF_NUM; COMPLEX_RING_CLAUSES;
          MATCH_MP RING_HOMOMORPHISM_0 huc; MATCH_MP RING_HOMOMORPHISM_1 huc;
          MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM huc];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `z:int^2^2->B`) THEN
      ASM_REWRITE_TAC[urneg;
        MATCH_MP RING_HOMOMORPHISM_0 hur; MATCH_MP RING_HOMOMORPHISM_1 hur;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM hur] in
    let deg_tac bt v0t =
      MAP_EVERY EXISTS_TAC [`ring_0 (rk:B ring)`; bt] THEN
      ASM_REWRITE_TAC[RING_0; int0] THEN
      rel_tac v0t `ring_0 (kf:(complex#complex->bool)ring)` in
    X_CHOOSE_THEN `aq:complex` (X_CHOOSE_THEN `bq:complex`
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "crel"))) cc THEN
    REWRITE_TAC[MLMU_EXP_FACTS] THEN STRIP_TAC THENL
     [X_CHOOSE_THEN `vk:complex#complex->bool` STRIP_ASSUME_TAC
       (MATCH_MP MLMU_COEFF_RATIONAL
         (end_itlist CONJ [dd; el 0 qs; ASSUME `~(q divides M0)`])) THEN
      MAP_EVERY EXISTS_TAC
       [`(ur:(complex#complex->bool)->B) vk`;
        `ring_of_num (rk:B ring) q`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `kf:(complex#complex->bool)ring` THEN
        ASM_REWRITE_TAC[hur];
        MATCH_MP_TAC MLMU_INTEGRAL_TRANSFER THEN
        MAP_EVERY EXISTS_TAC
         [`kf:(complex#complex->bool)ring`;
          `uc:(complex#complex->bool)->complex`] THEN
        ASM_REWRITE_TAC[el 11 ds; hur; pci];
        DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(MATCH_MP MLMU_TIE
         (end_itlist CONJ
           [el 11 ds; hur; hfth;
            ASSUME `(vk:complex#complex->bool) IN ring_carrier kf`])) THEN
        ASM_REWRITE_TAC[];
        rel_tac `ring_of_num (kf:(complex#complex->bool)ring) q`
                `vk:complex#complex->bool`];
      deg_tac `ring_neg (rk:B ring) (ring_1 rk)`
              `ring_neg (kf:(complex#complex->bool)ring) (ring_1 kf)`;
      deg_tac `ring_1 (rk:B ring)`
              `ring_1 (kf:(complex#complex->bool)ring)`]));;

(* ========================================================================= *)
(* 7. FOR THE MULTIPLICITY STATEMENT ML_DMULT (not used above; kept for the  *)
(* file that proves it): one slot of coefficients killed by U_q for the      *)
(* primes q of a set Q2. MLMU_SHIFT_NIL: if U(U z) has zero coefficients     *)
(* then so has U z; MLMU_SHIFT_UNIQUE and MLMU_SHIFT_KERNEL: the functions   *)
(* killed by all q in Q2 are determined by their values at the divisors      *)
(* that no q of Q2 divides, and each such divisor carries one.               *)
(* ========================================================================= *)

(* A function killed by the formulas of all q in Q2 is determined by its     *)
(* values at the divisors that no q of Q2 divides.                           *)

let MLMU_SHIFT_UNIQUE = prove
 (`!n0 (Q2:num->bool) (a:num->complex) (md:num->bool) (c:num->complex).
        ~(n0 = 0) /\ (!q. q IN Q2 ==> prime q) /\
        (!q e. q IN Q2 /\ e divides n0
               ==> ((if q divides e then Cx(&0) else a q * c e) +
                    (if (e * q) divides n0 then c (e * q) else Cx(&0))) -
                   (if q divides e /\ ~(q divides (e DIV q)) /\ ~(md q)
                    then Cx(&q) * c (e DIV q) else Cx(&0)) = Cx(&0)) /\
        (!d. d divides n0 /\ (!q. q IN Q2 ==> ~(q divides d))
             ==> c d = Cx(&0))
        ==> !d. d divides n0 ==> c d = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pr")
    (CONJUNCTS_THEN2 (LABEL_TAC "sh") (LABEL_TAC "dq")))) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN DISCH_TAC THEN
  ASM_CASES_TAC `!q. q IN Q2 ==> ~(q divides d)` THENL
   [MLMU_ASM "dq" [`d:num`] ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  MLMU_ASM "pr" [`q:num`] ASSUME_TAC THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_GE_2]; ALL_TAC] THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `d divides n0` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d DIV q) * q = d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `(d DIV q) divides n0` ASSUME_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!a q e n:num. a * q = e /\ e divides n ==> a divides n`) THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `d:num`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `d DIV q < d` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x * 2 <= d /\ ~(d = 0) ==> x < d`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(d DIV q) * 2 <= (d DIV q) * q` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `c (d DIV q) = Cx(&0)` ASSUME_TAC THENL
   [MLMU_ASM "ih" [`d DIV q`] MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MLMU_ASM "sh" [`q:num`; `d DIV q`] MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `q divides (d DIV q)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `((d DIV q) DIV q) * q = d DIV q` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
    SUBGOAL_THEN `((d DIV q) DIV q) divides n0` ASSUME_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a q e n:num. a * q = e /\ e divides n ==> a divides n`) THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `d DIV q`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(d DIV q) DIV q < d` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `d DIV q` THEN ASM_REWRITE_TAC[DIV_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `c ((d DIV q) DIV q) = Cx(&0)` SUBST1_TAC THENL
     [MLMU_ASM "ih" [`(d DIV q) DIV q`] MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_MUL_RZERO; COND_ID] THEN CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

(* The functions killed by all q of Q2: [d0 | d] times the product over      *)
(* r in Q2 of r, - a r or 1 as r r | d, r | d only, or r does not divide d.  *)

let MLMU_PRIME_COPRIME_DIV = prove
 (`!r q d. prime r /\ prime q /\ ~(r = q)
           ==> (r divides d * q <=> r divides d) /\
               ((r * r) divides d * q <=> (r * r) divides d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(r,q) /\ coprime(r * r,q)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[COPRIME_LMUL] THEN ASM_SIMP_TAC[DISTINCT_PRIME_COPRIME];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC(NUMBER_RULE
   `!x q d:num. coprime(x,q) ==> (x divides d * q <=> x divides d)`) THEN
  ASM_REWRITE_TAC[]);;

let MLMU_KAPPA_SHIFT = prove
 (`!(Q2:num->bool) (a:num->complex) q e.
        FINITE Q2 /\ (!r. r IN Q2 ==> prime r) /\ q IN Q2 /\
        ~(q divides e)
        ==> cproduct Q2
             (\r. if (r * r) divides (e * q) then Cx(&r)
                  else if r divides (e * q) then --(a r) else Cx(&1)) =
            --(a q) *
            cproduct Q2
             (\r. if (r * r) divides e then Cx(&r)
                  else if r divides e then --(a r) else Cx(&1)) /\
            cproduct Q2
             (\r. if (r * r) divides ((e * q) * q) then Cx(&r)
                  else if r divides ((e * q) * q) then --(a r)
                  else Cx(&1)) =
            Cx(&q) *
            cproduct Q2
             (\r. if (r * r) divides e then Cx(&r)
                  else if r divides e then --(a r) else Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `prime q` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((q * q) divides (e * q)) /\ q divides (e * q) /\
    (q * q) divides ((e * q) * q) /\ ~((q * q) divides e)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[DIVIDES_RMUL2_EQ];
      CONV_TAC NUMBER_RULE;
      CONV_TAC NUMBER_RULE;
      DISCH_TAC THEN UNDISCH_TAC `~(q divides e)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `(q * q) divides e` THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cproduct (Q2 DELETE q)
     (\r. if (r * r) divides (e * q) then Cx(&r)
          else if r divides (e * q) then --((a:num->complex) r)
          else Cx(&1)) =
    cproduct (Q2 DELETE q)
     (\r. if (r * r) divides e then Cx(&r)
          else if r divides e then --(a r) else Cx(&1)) /\
    cproduct (Q2 DELETE q)
     (\r. if (r * r) divides ((e * q) * q) then Cx(&r)
          else if r divides ((e * q) * q) then --((a:num->complex) r)
          else Cx(&1)) =
    cproduct (Q2 DELETE q)
     (\r. if (r * r) divides e then Cx(&r)
          else if r divides e then --(a r) else Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `r:num` THEN
    REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MLMU_PRIME_COPRIME_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q2 = (q:num) INSERT (Q2 DELETE q)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[INSERT_DELETE]; ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE] THEN
  CONV_TAC COMPLEX_RING);;

let MLMU_SHIFT_KERNEL = prove
 (`!n0 (Q2:num->bool) (a:num->complex) (md:num->bool) d0 xf.
        ~(n0 = 0) /\ FINITE Q2 /\
        (!q. q IN Q2
             ==> prime q /\ ~(((q * q) * q) divides n0) /\
                 ((q * q) divides n0 ==> ~(md q)) /\
                 (q divides n0 /\ ~((q * q) divides n0) ==> md q) /\
                 (~(q divides n0) ==> a q = Cx(&0))) /\
        (!q. q IN Q2 ==> ~(q divides d0)) /\
        (!d. xf d =
             if d0 divides d
             then cproduct Q2
                   (\r. if (r * r) divides d then Cx(&r)
                        else if r divides d then --(a r) else Cx(&1))
             else Cx(&0))
        ==> !q e. q IN Q2 /\ e divides n0
                  ==> ((if q divides e then Cx(&0) else a q * xf e) +
                       (if (e * q) divides n0 then xf (e * q)
                        else Cx(&0))) -
                      (if q divides e /\ ~(q divides (e DIV q)) /\ ~(md q)
                       then Cx(&q) * xf (e DIV q) else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "q2") (CONJUNCTS_THEN2 (LABEL_TAC "d0")
     (LABEL_TAC "xf"))))) THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `e:num`] THEN STRIP_TAC THEN
  MLMU_ASM "q2" [`q:num`] STRIP_ASSUME_TAC THEN
  MLMU_ASM "d0" [`q:num`] ASSUME_TAC THEN
  SUBGOAL_THEN `!r. r IN Q2 ==> prime r` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MLMU_ASM "q2" [`r:num`] MP_TAC THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `prime q` THEN ASM_REWRITE_TAC[PRIME_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. ~(q divides e)
        ==> (xf:num->complex) (e * q) = --(a q) * xf e /\
            xf ((e * q) * q) = Cx(&q) * xf e`
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `e':num` THEN DISCH_TAC THEN
    USE_THEN "xf" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `!d. d0 divides d * q <=> d0 divides d`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC(NUMBER_RULE
       `!x q d:num. coprime(x,q)
                    ==> (x divides d * q <=> x divides d)`) THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      ALL_TAC] THEN
    ASM_CASES_TAC `(d0:num) divides e'` THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC MLMU_KAPPA_SHIFT THEN ASM_REWRITE_TAC[];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REMOVE_THEN "xf" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!e. e divides n0 /\ ~(q divides e) /\ q divides n0
        ==> (e * q) divides n0`
  (LABEL_TAC "up") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIVIDES_MUL THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `q divides e` THENL
   [ALL_TAC;
    MLMU_ASM "rel" [`e:num`] STRIP_ASSUME_TAC THEN
    ASM_CASES_TAC `(e * q) divides n0` THEN ASM_REWRITE_TAC[] THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    SUBGOAL_THEN `(a:num->complex) q = Cx(&0)` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `~((e * q) divides n0)` THEN REWRITE_TAC[] THEN
      MLMU_ASM "up" [`e:num`] ACCEPT_TAC;
      CONV_TAC COMPLEX_RING]] THEN
  SUBGOAL_THEN `(e DIV q) * q = e` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  SUBGOAL_THEN `(e DIV q) divides n0 /\ q divides n0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(NUMBER_RULE
       `!a q e n:num. a * q = e /\ e divides n ==> a divides n`) THEN
      MAP_EVERY EXISTS_TAC [`q:num`; `e:num`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(NUMBER_RULE
       `!q e n:num. q divides e /\ e divides n ==> q divides n`) THEN
      EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `q divides (e DIV q)` THENL
   [SUBGOAL_THEN `~((e * q) divides n0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(((q * q) * q) divides n0)` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC(NUMBER_RULE
       `!q a e n:num. q divides a /\ a * q = e /\ (e * q) divides n
                      ==> ((q * q) * q) divides n`) THEN
      MAP_EVERY EXISTS_TAC [`e DIV q`; `e:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MLMU_ASM "rel" [`e DIV q`] MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_CASES_TAC `(e * q) divides n0` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~((md:num->bool) q)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC(NUMBER_RULE
       `!q e n:num. q divides e /\ (e * q) divides n
                    ==> (q * q) divides n`) THEN
      EXISTS_TAC `e:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `(md:num->bool) q` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((e * q) divides n0)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `e * q = (e DIV q) * (q * q)` SUBST1_TAC THENL
     [UNDISCH_TAC `(e DIV q) * q = e` THEN CONV_TAC NUM_RING; ALL_TAC] THEN
    MATCH_MP_TAC DIVIDES_MUL THEN ASM_REWRITE_TAC[COPRIME_RMUL] THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

the_interface := ml_aut_mult_saved_interface;;
type_invention_error := ml_aut_mult_saved_tie;;
