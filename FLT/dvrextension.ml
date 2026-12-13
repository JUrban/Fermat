(* ========================================================================= *)
(* The integral closure B of a complete discrete valuation ring O in a       *)
(* finite separable extension L of its fraction field: traces of integral    *)
(* elements lie in O, B is a finite free O-module, and B is local and        *)
(* Dedekind, hence a complete DVR.                                           *)
(* ========================================================================= *)

needs "Algebra/integral.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/pidmodules.ml";;
needs "Algebra/completion.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/dedekind_kummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Traces (step 1). If the minimal polynomial of x has its coefficients in   *)
(* a subring r of k, the trace of x in a finite extension lies in r: in      *)
(* the tower basis w_t x^j, with w a basis of l over k(x), multiplication    *)
(* by x has entries in r (the companion blocks), so ALGEBRA_TRACE_SUBRING    *)
(* (Library/ring_det.ml) applies; the trace does not depend on the basis.    *)
(* Over an integrally closed r with fraction field k, the trace of an        *)
(* element integral over r lies in r (ALGEBRA_TRACE_INTEGRAL, via            *)
(* INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_COEFF).                              *)
(* ------------------------------------------------------------------------- *)

let ALGEBRA_TRACE_MINIMAL_POLYNOMIAL_SUBRING = prove
 (`!(k:A ring) (l:B ring) (h:A->B) n g x r.
        field_extension(k,l) h /\ free_basis (k,l) h n g /\
        algebraic_over (k,l) h x /\ r subring_of k /\
        (!i. coeff i (minimal_polynomial (k,l) h x) IN r)
        ==> algebra_trace (k,l) h x IN r`,
  let free_basis_eq = prove
   (`!(h:A->B) k l n g g'.
        (!i. i < n ==> g' i = g i)
        ==> (free_basis (k,l) h n g' <=> free_basis (k,l) h n g)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!c. ring_sum l {i | i < n} (\i. ring_mul l ((h:A->B)(c i)) (g' i)) =
          ring_sum l {i | i < n} (\i. ring_mul l (h(c i)) ((g:num->B) i))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[free_basis]]) in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_over]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN r ==> z IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(r:A->bool) subring_of k` THEN SIMP_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:B`]
    FREE_BASIS_SIMPLE_EXTENSION) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `x:B`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `f = minimal_polynomial (k,l) (h:A->B) x` THEN
  ABBREV_TAC `m = poly_deg k (f:(1->num)->A)` THEN
  ABBREV_TAC
   `E = subring_generated l ((x:B) INSERT IMAGE (h:A->B) (ring_carrier k))`
  THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. coeff i (f:(1->num)->A) IN ring_carrier k` ASSUME_TAC
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l (0..m)
      (\i. ring_mul l ((h:A->B)(coeff i f)) (ring_pow l x i)) = ring_0 l`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_0 l:B`) th)]) THEN
    EXPAND_TAC "m" THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC POLY_EXTEND_UNIVARIATE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `coeff m (f:(1->num)->A) = ring_1 k` ASSUME_TAC THENL
   [UNDISCH_TAC `monic k (f:(1->num)->A)` THEN ASM_REWRITE_TAC[monic];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = 0:num)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC
     `ring_sum l (0..m)
        (\i. ring_mul l ((h:A->B)(coeff i f)) (ring_pow l x i)) = ring_0 l` THEN
    UNDISCH_TAC `coeff m (f:(1->num)->A) = ring_1 k` THEN
    ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_RID; RING_1;
                 ISPECL [`k:A ring`; `l:B ring`] RING_HOMOMORPHISM_1] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow l x m =
    ring_sum l {q | q < m}
      (\q. ring_mul l ((h:A->B)(ring_neg k (coeff q f))) (ring_pow l x q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`l:B ring`; `\i. ring_mul l ((h:A->B)(coeff i f)) (ring_pow l x i)`;
      `0..m`; `m:num`] RING_SUM_DELETE) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; LE_REFL; RING_MUL; RING_POW;
                 ISPECL [`k:A ring`; `l:B ring`] RING_HOMOMORPHISM_1;
                 RING_MUL_LID; RING_SUB_LZERO] THEN
    SUBGOAL_THEN `(0..m) DELETE m = {q | q < m}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DELETE; IN_NUMSEG; IN_ELIM_THM] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_HOMOMORPHISM_NEG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LNEG; RING_POW] THEN
    ASM_SIMP_TAC[RING_SUM_NEG; FINITE_NUMSEG_LT; RING_MUL; RING_POW;
                 RING_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field E /\ ring_homomorphism(k,E) (h:A->B) /\
    ring_homomorphism(E,l) (\x:B. x)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[RING_HOMOMORPHISM_INCLUSION] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FIELD_SIMPLE_ALGEBRAIC_EXTENSION_GEN THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `free_basis (k,l) (h:A->B) n g` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  REWRITE_TAC[free_basis] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g1")
   (CONJUNCTS_THEN2 (LABEL_TAC "g2") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`E:B ring`; `l:B ring`; `\x:B. x`;
                 `IMAGE (g:num->B) {i | i < n}`] FREE_BASIS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; ring_spanning] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      USE_THEN "g1" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; RING_SPAN_SUBSET] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "g2" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_SUM THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!s t (z:B). s SUBSET t /\ z IN s ==> z IN t`) THEN
    EXISTS_TAC `ring_span (E,l) (\x:B. x) {(g:num->B) i}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_SPAN_MONO THEN
      REWRITE_TAC[SING_SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:B. x`; `E:B ring`; `l:B ring`; `(g:num->B) i`]
      RING_SPAN_SING) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "g1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `(h:A->B)((c:num->A) i)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `w:num->B`)] THEN
  ABBREV_TAC `d = extension_degree (E,l) (\x:B. x)` THEN
  SUBGOAL_THEN
   `free_basis (k,l) (h:A->B) (d * m)
      (\i. ring_mul l ((w:num->B)(i DIV m)) (ring_pow l (x:B) (i MOD m)))`
  MP_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `\x:B. x`; `k:A ring`; `E:B ring`; `l:B ring`;
                   `m:num`; `d:num`; `ring_pow l (x:B)`; `w:num->B`]
      FREE_BASIS_TRANS) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\x:B. x) o (h:A->B) = h` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    SUBST1_TAC(ARITH_RULE `m * d = d * m:num`) THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC free_basis_eq THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_SYM THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW];
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP FREE_BASIS_IN_CARRIER o
        check (fun th -> rand(concl th) = `w:num->B`)) THEN
      ASM_SIMP_TAC[RDIV_LT_EQ] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \i. ring_mul l ((w:num->B)(i DIV m)) (ring_pow l (x:B) (i MOD m))`
  THEN DISCH_TAC THEN
  SUBGOAL_THEN `n = d * m:num` SUBST_ALL_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `n:num`; `g:num->B`]
      FREE_BASIS_EXTENSION_DEGREE) THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `d * m:num`; `G:num->B`]
      FREE_BASIS_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `d * m:num`;
                       `G:num->B`; `r:A->bool`; `x:B`]
                         ALGEBRA_TRACE_SUBRING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i < d * m ==> (G:num->B) i IN ring_carrier l` ASSUME_TAC
  THENL
   [UNDISCH_TAC `free_basis (k,l) (h:A->B) (d * m) G` THEN
    SIMP_TAC[free_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. t < d ==> (w:num->B) t IN ring_carrier l` ASSUME_TAC
  THENL
   [UNDISCH_TAC `free_basis (E,l) (\x:B. x) d w` THEN SIMP_TAC[free_basis];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t q. q < m ==> (t * m + q) DIV m = t /\ (t * m + q) MOD m = q) /\
    (!t q. t < d /\ q < m ==> t * m + q < d * m:num)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD; DIV_LT; MOD_LT; ADD_CLAUSES];
      TRANS_TAC LTE_TRANS `t * m + m:num` THEN
      ASM_REWRITE_TAC[LT_ADD_LCANCEL] THEN
      REWRITE_TAC[ARITH_RULE `t * m + m = SUC t * m`; LE_MULT_RCANCEL] THEN
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t q. t < d /\ q < m
          ==> (G:num->B)(t * m + q) = ring_mul l (w t) (ring_pow l x q) /\
              G(t * m + q) IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "G" THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN r ==> ring_neg k z IN r` ASSUME_TAC THENL
   [UNDISCH_TAC `(r:A->bool) subring_of k` THEN SIMP_TAC[subring_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_0 k IN (r:A->bool) /\ ring_1 k IN r` STRIP_ASSUME_TAC
  THENL [UNDISCH_TAC `(r:A->bool) subring_of k` THEN SIMP_TAC[subring_of];
         ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`j:num`; `m:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `t = j DIV m` THEN ABBREV_TAC `q = j MOD m` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `t < d:num` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    UNDISCH_TAC `t * m + q < d * m:num` THEN REWRITE_TAC[NOT_LT] THEN
    TRANS_TAC LE_TRANS `t * m:num` THEN REWRITE_TAC[LE_ADD] THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l x ((G:num->B)(t * m + q)) =
    ring_mul l (w t) (ring_pow l x (SUC q))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul l x (ring_mul l u p) = ring_mul l u (ring_mul l x (p:B))`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  ASM_CASES_TAC `SUC q < m` THENL
   [EXISTS_TAC `\i. if i = SUC(t * m + q) then ring_1 k else ring_0 k:A` THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l {i | i < d * m}
        (\i. if i = SUC(t * m + q) then (G:num->B)(t * m + SUC q)
             else ring_0 l)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[ARITH_RULE `SUC(t * m + q) = t * m + SUC q`];
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[ISPECL [`k:A ring`; `l:B ring`] RING_HOMOMORPHISM_1;
                   ISPECL [`k:A ring`; `l:B ring`] RING_HOMOMORPHISM_0] THEN
      ASM_REWRITE_TAC[ARITH_RULE `SUC(t * m + q) = t * m + SUC q`] THEN
      TRY(EXPAND_TAC "E" THEN REWRITE_TAC[SUBRING_GENERATED]) THEN
      ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_MUL; RING_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN `SUC q = m` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC
   `\i. if i DIV m = t then ring_neg k (coeff (i MOD m) (f:(1->num)->A))
        else ring_0 k` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_SUM_DIV_MOD] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l {u | u < d}
     (\u. if u = t
          then ring_sum l {p | p < m}
                (\p. ring_mul l ((h:A->B)(ring_neg k (coeff p f)))
                                ((G:num->B)(t * m + p)))
          else ring_0 l)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; RING_SUM] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`;
      `\p. ring_mul l ((h:A->B)(ring_neg k (coeff p f))) (ring_pow l x p)`;
      `(w:num->B) t`; `{p:num | p < m}`] RING_SUM_LMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL; RING_POW;
                   RING_NEG];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul l u (ring_mul l c y) = ring_mul l c (ring_mul l u (y:B))`) THEN
    ASM_SIMP_TAC[RING_POW; RING_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `u:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ISPECL [`k:A ring`; `l:B ring`] RING_HOMOMORPHISM_0] THEN
    TRY(EXPAND_TAC "E" THEN REWRITE_TAC[SUBRING_GENERATED]) THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_POW]]);;

let ALGEBRA_TRACE_INTEGRAL = prove
 (`!r (l:B ring) h n g x.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        integral_element (r,l)
          (h o ring_fractionate r {a:A | ring_regular r a}) x
        ==> algebra_trace (fraction_ring r,l) h x IN
            IMAGE (ring_fractionate r {a | ring_regular r a})
                  (ring_carrier r)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ALGEBRA_TRACE_MINIMAL_POLYNOMIAL_SUBRING THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `g:num->B`] THEN
  ASM_SIMP_TAC[INTEGRALLY_CLOSED_MINIMAL_POLYNOMIAL_COEFF] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [integral_element]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:(1->num)->A` STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[algebraic_over; CONJUNCT1(CONJUNCT2 POLY_RING_CLAUSES)] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `ring_fractionate r {a:A | ring_regular r a} o (q:(1->num)->A)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`r:A ring`; `fraction_ring r:(A#A->bool)ring`;
                   `ring_fractionate r {a:A | ring_regular r a}`;
                   `q:(1->num)->A`] POLY_EQ_0_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; RING_POLYNOMIAL] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `monic r (q:(1->num)->A)` THEN
    ASM_SIMP_TAC[MONIC_POLY_0; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM(check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_0 l:B`) th)]) THEN
    MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                   `h:(A#A->bool)->B`; `\v:1. (x:B)`;
                   `ring_fractionate r {a:A | ring_regular r a} o
                    (q:(1->num)->A)`] POLY_EXTEND_EVALUATE) THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`;
                   `(h:(A#A->bool)->B) o
                    ring_fractionate r {a:A | ring_regular r a}`;
                   `\v:1. (x:B)`; `q:(1->num)->A`] POLY_EXTEND_EVALUATE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Integral bases (step 2; Atiyah-Macdonald 5.17). If x is algebraic over    *)
(* the fraction field K of r, then d x is integral over r for some regular d *)
(* in r (FRACTION_RING_INTEGRAL_MULTIPLE, integral.ml), so scaling a K-basis *)
(* of L gives a K-basis u of L inside the integral closure B of r. If r is   *)
(* integrally closed and n = [L:K] is nonzero in K, the discriminant of u is *)
(* the image of a nonzero element d of r (ALGEBRA_TRACE_INTEGRAL and         *)
(* BASIS_DISCRIMINANT_NONZERO), and BASIS_DISCRIMINANT_TIMES_COORD gives d B *)
(* SUBSET r u_1 + ... + r u_n.                                               *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_FRACTION_RING_INTEGRAL = prove
 (`!r (l:B ring) h n g.
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g
        ==> ?u. free_basis (fraction_ring r,l) h n u /\
                !i. i < n
                    ==> integral_element (r,l)
                          (h o ring_fractionate r {a:A | ring_regular r a})
                          (u i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  SUBGOAL_THEN `finite_extension (fraction_ring r,l) (h:(A#A->bool)->B)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[finite_extension] THEN
    EXISTS_TAC `IMAGE (g:num->B) {i | i < n}` THEN
    MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                   `l:B ring`; `n:num`; `g:num->B`]
      FREE_BASIS_FIELD) THEN
    ASM_SIMP_TAC[ring_basis; ring_spanning; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
  REWRITE_TAC[algebraic_extension] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?d. ring_regular r d /\
                integral_element (r,l)
                  ((h:(A#A->bool)->B) o
                   ring_fractionate r {a:A | ring_regular r a})
                  (ring_mul l (h(ring_fractionate r {a | ring_regular r a} d))
                              ((g:num->B) i))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRACTION_RING_INTEGRAL_MULTIPLE THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `d:num->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC
   `\i. ring_mul l ((h:(A#A->bool)->B)
          (ring_fractionate r {a:A | ring_regular r a} ((d:num->A) i)))
          ((g:num->B) i)` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                 `h:(A#A->bool)->B`; `n:num`; `g:num->B`;
                 `\i. ring_fractionate r {a:A | ring_regular r a}
                        ((d:num->A) i)`]
    FREE_BASIS_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `integral_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FRACTION_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:num->A) i IN ring_carrier r /\ ~(d i = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0] THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  ASM_SIMP_TAC[]);;

let INTEGRAL_CLOSURE_DISCRIMINANT_SANDWICH = prove
 (`!r (l:B ring) h n g.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?u d. free_basis (fraction_ring r,l) h n u /\
                  (!i. i < n
                       ==> integral_element (r,l)
                            (h o ring_fractionate r {a:A | ring_regular r a})
                            (u i)) /\
                  ring_regular r d /\
                  !x. integral_element (r,l)
                        (h o ring_fractionate r {a | ring_regular r a}) x
                      ==> ?c. (!i. i < n ==> c i IN ring_carrier r) /\
                              ring_mul l
                               (h(ring_fractionate r {a | ring_regular r a}
                                    d)) x =
                              ring_sum l {i | i < n}
                               (\i. ring_mul l
                                     (h(ring_fractionate r
                                         {a | ring_regular r a} (c i)))
                                     (u i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] FREE_BASIS_FRACTION_RING_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:num->B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    FREE_BASIS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(fraction_ring r)
        ==> (h:(A#A->bool)->B) y IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `R = IMAGE (ring_fractionate r {a:A | ring_regular r a})
              (ring_carrier r)` THEN
  SUBGOAL_THEN `(R:(A#A->bool)->bool) subring_of fraction_ring r`
  ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[CARRIER_SUBRING_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. integral_element (r,l)
          ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})
          y
        ==> !j. j < n:num
                ==> algebra_trace (fraction_ring r,l) h
                      (ring_mul l (u j) y) IN R`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "R" THEN
    MATCH_MP_TAC ALGEBRA_TRACE_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `u:num->B`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_MUL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `basis_discriminant (fraction_ring r,l) (h:(A#A->bool)->B) n u IN R`
  MP_TAC THENL
   [REWRITE_TAC[basis_discriminant] THEN MATCH_MP_TAC RING_DET_SUBRING THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    BASIS_DISCRIMINANT_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `e:A` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR] THEN
    ASM_SMT_TAC[RING_FRACTIONATE_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_fractionate r {a:A | ring_regular r a} e IN
    ring_carrier(fraction_ring r)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`;
                 `R:(A#A->bool)->bool`; `x:B`]
    BASIS_DISCRIMINANT_TIMES_COORD) THEN
  ASM_SIMP_TAC[] THEN EXPAND_TAC "R" THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` (LABEL_TAC "c") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  EXISTS_TAC `c:num->A` THEN
  CONJ_TAC THENL [USE_THEN "c" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i < n
         ==> basis_coordinates (fraction_ring r,l) (h:(A#A->bool)->B) n u x i
             IN ring_carrier(fraction_ring r)) /\
    x = ring_sum l {i | i < n}
          (\i. ring_mul l
                (h(basis_coordinates (fraction_ring r,l) h n u x i)) (u i))`
  MP_TAC THENL
   [ASM_SIMP_TAC[BASIS_COORDINATES_IN_CARRIER; BASIS_COORDINATES_EXPAND];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])) THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "c" (SUBST1_TAC o SYM o CONJUNCT1 o
    C MP (ASSUME `i:num < n`) o SPEC `i:num`) THEN
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
   `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`)] THEN
  MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Integral bases, continued (step 2). The integral closure B lies in the    *)
(* r-span of the K-basis u / d (INTEGRAL_CLOSURE_SUBSET_RING_SPAN), so over  *)
(* a Noetherian r it is a finitely generated r-module                        *)
(* (NOETHERIAN_MODULE_SUBMODULE_FG). Over a PID it is torsion-free, hence    *)
(* free with a finite basis (PID_TORSION_FREE_FREE). An enumeration of a     *)
(* finite module basis is an indexed free basis (FREE_BASIS_MODULE_BASIS;    *)
(* GROUP_SUM_RING_ADDITIVE_GROUP of modules.ml relates the two kinds of      *)
(* sum), and an r-basis of B is a K-basis of L by clearing denominators, so  *)
(* it has n = [L:K] elements (INTEGRAL_CLOSURE_FREE_BASIS).                  *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_SUBSET_RING_SPAN = prove
 (`!r (l:B ring) h n g.
        integrally_closed r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?v. free_basis (fraction_ring r,l) h n v /\
                {x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x} SUBSET
                ring_span (r,l)
                  (h o ring_fractionate r {a | ring_regular r a})
                  (IMAGE v {i | i < n})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_DISCRIMINANT_SANDWICH) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num->B`; `e:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "c")))) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [integrally_closed]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier r /\ ~(e = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_fractionate r {a:A | ring_regular r a} e =
      ring_0(fraction_ring r))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_FRACTIONATE_EQ_0]; ALL_TAC] THEN
  ABBREV_TAC `fmap = ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier(fraction_ring r)
         ==> (h:(A#A->bool)->B) y IN ring_carrier l) /\
    (!a. a IN ring_carrier r
         ==> (fmap:A->A#A->bool) a IN ring_carrier(fraction_ring r))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`;
      UNDISCH_TAC
       `ring_homomorphism(r,fraction_ring r) (fmap:A->A#A->bool)`] THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (h:(A#A->bool)->B)((fmap:A->A#A->bool) a) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (fraction_ring r) ((fmap:A->A#A->bool) e) IN
    ring_carrier(fraction_ring r) /\
    ~(ring_inv (fraction_ring r) (fmap e) = ring_0(fraction_ring r)) /\
    ring_mul l ((h:(A#A->bool)->B) (ring_inv (fraction_ring r) (fmap e)))
               (h(fmap e)) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
     `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`));
     RING_INV; FIELD_MUL_LINV] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_inv (fraction_ring r) ((fmap:A->A#A->bool) e)` THEN
  EXISTS_TAC `\i. ring_mul l ((h:(A#A->bool)->B) q) ((u:num->B) i)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                   `h:(A#A->bool)->B`; `n:num`; `u:num->B`;
                   `\i:num. (q:A#A->bool)`] FREE_BASIS_SCALE) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                 `l:B ring`; `n:num`; `u:num->B`]
    FREE_BASIS_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SUBSET; IN_INTEGRAL_CLOSURE] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `x = ring_mul l ((h:(A#A->bool)->B) q) (ring_mul l (h(fmap(e:A))) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]; ALL_TAC] THEN
  USE_THEN "c" (X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC o
    C MP (ASSUME `integral_element (r,l)
                   ((h:(A#A->bool)->B) o (fmap:A->A#A->bool)) x`) o
    SPEC `x:B`) THEN
  ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SPAN_SUM THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul l ((h:(A#A->bool)->B) q)
      (ring_mul l (h(fmap((c:num->A) i))) ((u:num->B) i)) =
    ring_mul l (((h:(A#A->bool)->B) o fmap) (c i))
      ((\i. ring_mul l (h q) (u i)) i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul (l:B ring) q (ring_mul l c u) =
      ring_mul l c (ring_mul l q u)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN
  ASM_SIMP_TAC[o_THM] THEN MATCH_MP_TAC RING_SPAN_INC THEN
  ASM_SIMP_TAC[RING_MUL] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]);;

let INTEGRAL_CLOSURE_FINITELY_GENERATED = prove
 (`!r (l:B ring) h n g.
        noetherian_ring r /\ integrally_closed r /\
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> finitely_generated_module r
             (algebra_module
               (r,subring_generated l
                   ({x | integral_element (r,l)
                     (h o ring_fractionate r {a:A | ring_regular r a}) x}))
               (h o ring_fractionate r {a | ring_regular r a}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_SUBSET_RING_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM] THEN
    MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    (!a. a IN ring_carrier r ==> (f:A->B) a IN ic)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:A->B) (ring_carrier r) SUBSET
    ring_carrier(subring_generated l ic)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`; `ic:B->bool`]
    FINITELY_GENERATED_SUBRING_RING_SPAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING
   (ASSUME `(ic:B->bool) subring_of l`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`;
                 `IMAGE (v:num->B) {i | i < n}`]
    NOETHERIAN_MODULE_SUBMODULE_FG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    ASM_SMT_TAC[FREE_BASIS_IN_CARRIER];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN MATCH_MP_TAC ring_span_INDUCT THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_ADD; IN_SUBRING_MUL];
    MATCH_MP_TAC RING_SPAN_SUPERSET THEN
    ASM_SMT_TAC[subring_of]]);;

let INTEGRAL_CLOSURE_MODULE_BASIS = prove
 (`!r (l:B ring) h n g.
        PID r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?b. FINITE b /\
                module_basis r
                 (algebra_module
                   (r,subring_generated l
                       ({x | integral_element (r,l)
                         (h o ring_fractionate r {a:A | ring_regular r a}) x}))
                   (h o ring_fractionate r {a | ring_regular r a})) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[PID_IMP_NOETHERIAN_RING; PID_IMP_INTEGRALLY_CLOSED] THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                 RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    (!a. a IN ring_carrier r ==> (f:A->B) a IN ic)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated l ic) (f:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  REWRITE_TAC[algebra_module] THEN DISCH_TAC THEN
  MATCH_MP_TAC PID_TORSION_FREE_FREE THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                   `f:A->B`] MODULE_ALGEBRA_MODULE) THEN
    ASM_REWRITE_TAC[algebra_module];
    ALL_TAC] THEN
  REWRITE_TAC[module_torsion; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               CONJUNCT2 SUBRING_GENERATED] THEN
  SUBGOAL_THEN `field(l:B ring) /\ integral_domain(r:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; FRACTION_FIELD]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN X_GEN_TAC `x:B` THEN
  EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (f:A->B) a IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`; `(f:A->B) a`; `x:B`]
      INTEGRAL_DOMAIN_MUL_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[IN_SUBRING_0] THEN
    EXISTS_TAC `ring_1 r:A` THEN
    ASM_SIMP_TAC[RING_1; RING_MUL_RZERO; MATCH_MP RING_HOMOMORPHISM_1
      (ASSUME `ring_homomorphism(r,l) (f:A->B)`)] THEN
    ASM_SMT_TAC[integral_domain]]);;

let INTEGRAL_CLOSURE_FREE_BASIS = prove
 (`!r (l:B ring) h n g.
        PID r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> ?w. free_basis
                 (r,subring_generated l
                      ({x | integral_element (r,l)
                        (h o ring_fractionate r {a:A | ring_regular r a}) x}))
                 (h o ring_fractionate r {a | ring_regular r a}) n w /\
                free_basis (fraction_ring r,l) h n w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPEC `r:A ring` RING_MONOMORPHISM_FRACTIONATE) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `fmap = ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `(!y. y IN ring_carrier(fraction_ring r)
         ==> (h:(A#A->bool)->B) y IN ring_carrier l) /\
    (!a. a IN ring_carrier r
         ==> (fmap:A->A#A->bool) a IN ring_carrier(fraction_ring r))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`;
      UNDISCH_TAC
       `ring_homomorphism(r,fraction_ring r) (fmap:A->A#A->bool)`] THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier r
        ==> (h:(A#A->bool)->B)((fmap:A->A#A->bool) a) IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `ic = {x | integral_element (r,l)
          ((h:(A#A->bool)->B) o (fmap:A->A#A->bool)) x}` THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    (!a. a IN ring_carrier r
         ==> (h:(A#A->bool)->B)((fmap:A->A#A->bool) a) IN ic)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`;
                   `(h:(A#A->bool)->B) o (fmap:A->A#A->bool)`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated l ic)
     ((h:(A#A->bool)->B) o (fmap:A->A#A->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN; o_THM;
                 SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`;
                 `(h:(A#A->bool)->B) o (fmap:A->A#A->bool)`; `b:B->bool`]
    FREE_BASIS_MODULE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `w:num->B`) THEN
  ABBREV_TAC `m = CARD(b:B->bool)` THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
               o_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "ind"))) THEN
  SUBGOAL_THEN `!i. i < m ==> (w:num->B) i IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. (!i. i < m ==> (c:num->A) i IN ring_carrier r)
        ==> ring_sum (subring_generated l ic) {i | i < m}
              (\i. ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool)(c i)))
                              ((w:num->B) i)) =
            ring_sum l {i | i < m} (\i. ring_mul l (h(fmap(c i))) (w i))`
  (LABEL_TAC "sub") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN
    EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (fraction_ring r,l) (h:(A#A->bool)->B) m (w:num->B)`
  ASSUME_TAC
  THENL
   [ALL_TAC;
    SUBGOAL_THEN `m:num = n` SUBST_ALL_TAC THENL
     [MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                     `l:B ring`; `m:num`; `w:num->B`]
        FREE_BASIS_EXTENSION_DEGREE) THEN
      MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring r:(A#A->bool)ring`;
                     `l:B ring`; `n:num`; `g:num->B`]
        FREE_BASIS_EXTENSION_DEGREE) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      EXISTS_TAC `w:num->B` THEN ASM_REWRITE_TAC[]]] THEN
  REWRITE_TAC[free_basis] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `y:B`]
      FRACTION_RING_INTEGRAL_MULTIPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FREE_BASIS_IMP_ALGEBRAIC THEN
      MAP_EVERY EXISTS_TAC [`n:num`; `g:num->B`] THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(d:A) IN ring_carrier r /\ ~(d = ring_0 r)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~((fmap:A->A#A->bool) d = ring_0(fraction_ring r)) /\
      (fmap:A->A#A->bool) d IN ring_carrier(fraction_ring r)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN EXPAND_TAC "fmap" THEN
      ASM_SMT_TAC[RING_FRACTIONATE_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:(A#A->bool)->B)
                   (ring_inv (fraction_ring r) ((fmap:A->A#A->bool) d)))
                 (h(fmap d)) = ring_1 l`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`));
       RING_INV; FIELD_MUL_LINV] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`)];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `y = ring_mul l ((h:(A#A->bool)->B)
                   (ring_inv (fraction_ring r) ((fmap:A->A#A->bool) d)))
                 (ring_mul l (h(fmap d)) y)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LID]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool) d)) y IN ic`
    MP_TAC THENL
     [EXPAND_TAC "ic" THEN REWRITE_TAC[IN_INTEGRAL_CLOSURE] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> USE_THEN "span" (MP_TAC o C MP th o SPEC
      `ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool) d)) y`)) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `\i. ring_mul (fraction_ring r)
            (ring_inv (fraction_ring r) ((fmap:A->A#A->bool) d))
            (fmap((c:num->A) i))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && is_comb(rand(concl th)) &&
      fst(strip_comb(rand(concl th))) =
      `ring_sum:(B)ring->(num->bool)->(num->B)->B`)) THEN
    USE_THEN "sub" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `!i. i < m ==> (c:num->A) i IN ring_carrier r`)]) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`);
       RING_INV] THEN
    MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  X_GEN_TAC `k:num->A#A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `{a:A | ring_regular r a}`;
                 `IMAGE (k:num->A#A->bool) {i | i < m}`]
    RING_LOCALIZATION_COMMON_DENOMINATOR) THEN
  ASM_SIMP_TAC[RING_MULTSYS_REGULAR; FINITE_IMAGE; FINITE_NUMSEG_LT;
               GSYM fraction_ring; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` (LABEL_TAC "a") o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN `!i. i < m ==> (a:num->A) i IN ring_carrier r` ASSUME_TAC
  THENL [USE_THEN "a" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier r /\ ~(d = ring_0 r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_REGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~((fmap:A->A#A->bool) d = ring_0(fraction_ring r)) /\
    (fmap:A->A#A->bool) d IN ring_carrier(fraction_ring r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN EXPAND_TAC "fmap" THEN
    ASM_SMT_TAC[RING_FRACTIONATE_EQ_0];
    ALL_TAC] THEN
  USE_THEN "ind" (MP_TAC o SPEC `a:num->A`) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul l ((h:(A#A->bool)->B)((fmap:A->A#A->bool) d))
        (ring_sum l {i | i < m}
          (\i. ring_mul l (h((k:num->A#A->bool) i)) ((w:num->B) i)))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_0 l:B`)) THEN
      MATCH_MP_TAC RING_MUL_RZERO THEN ASM_SIMP_TAC[]] THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "a" (SUBST1_TAC o SYM o CONJUNCT2 o
      C MP (ASSUME `i:num < m`) o SPEC `i:num`) THEN
    MP_TAC(ISPECL [`(fmap:A->A#A->bool) d`; `(k:num->A#A->bool) i`]
     (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
       `ring_homomorphism(fraction_ring r,l) (h:(A#A->bool)->B)`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[];
    DISCH_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `(fmap:A->A#A->bool) d`;
                 `(k:num->A#A->bool) i`] INTEGRAL_DOMAIN_MUL_EQ_0) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
   `ring_homomorphism(r,fraction_ring r) (fmap:A->A#A->bool)`)]);;

(* ------------------------------------------------------------------------- *)
(* Adic completeness. An extension s of r with a finite free basis is        *)
(* h(a)-adically complete when r is a-adically complete, coordinate by       *)
(* coordinate (ADICALLY_COMPLETE_FREE_BASIS). Lifting idempotents and        *)
(* completeness from a power of the ideal are in completion.ml               *)
(* (ADICALLY_COMPLETE_IDEMPOTENT_LIFT,                                       *)
(* ADICALLY_COMPLETE_FROM_IDEAL_POW).                                        *)
(* ------------------------------------------------------------------------- *)

let ADICALLY_COMPLETE_FREE_BASIS = prove
 (`!r (s:B ring) (h:A->B) n w a.
        ring_homomorphism(r,s) h /\ free_basis (r,s) h n w /\
        a IN ring_carrier r /\ adically_complete r (ideal_generated r {a})
        ==> adically_complete s (ideal_generated s {h a})`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (h:A->B) x IN ring_carrier s`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(r,s) (h:A->B)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FREE_BASIS_IN_CARRIER) THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ADICALLY_COMPLETE; RING_IDEAL_IDEAL_GENERATED;
               IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sepr") (LABEL_TAC "limr")) THEN
  SUBGOAL_THEN
   `!k c. (!i. i < n ==> c i IN ring_carrier r)
          ==> (ring_divides s (ring_pow s ((h:A->B) a) k)
                (ring_sum s {i | i < n}
                   (\i. ring_mul s (h(c i)) ((w:num->B) i))) <=>
               !i. i < n ==> ring_divides r (ring_pow r a k) (c i))`
  (LABEL_TAC "key") THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THENL
     [REWRITE_TAC[ring_divides] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
      FIRST_ASSUM(MP_TAC o SPEC `y:B` o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [free_basis]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      DISCH_THEN(fun th ->
       SUBGOAL_THEN
        `ring_sum s {i | i < n}
           (\i. ring_mul s ((h:A->B)(c i)) ((w:num->B) i)) =
         ring_sum s {i | i < n}
           (\i. ring_mul s (h(ring_mul r (ring_pow r a k) ((d:num->A) i)))
                           (w i))`
       ASSUME_TAC THENL
        [REWRITE_TAC[th] THEN
         W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
         ANTS_TAC THENL
          [ASM_SIMP_TAC[RING_POW; RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM];
           DISCH_THEN(SUBST1_TAC o SYM)] THEN
         MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
         X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
         ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(r,s) (h:A->B)`);
          MATCH_MP RING_HOMOMORPHISM_POW
          (ASSUME `ring_homomorphism(r,s) (h:A->B)`); RING_POW] THEN
         MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC[RING_POW];
         ALL_TAC]) THEN
      MP_TAC(ISPECL [`h:A->B`; `r:A ring`; `s:B ring`; `n:num`; `w:num->B`;
                     `c:num->A`;
                     `\i. ring_mul r (ring_pow r a k) ((d:num->A) i)`]
        FREE_BASIS_UNIQUE) THEN
      ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
      DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_POW] THEN EXISTS_TAC `(d:num->A) i` THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_TAC `d:num->A` o
        REWRITE_RULE[ring_divides; RIGHT_AND_EXISTS_THM;
                     RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      REWRITE_TAC[ring_divides; RING_SUM] THEN
      ASM_SIMP_TAC[RING_POW] THEN
      EXISTS_TAC
       `ring_sum s {i | i < n}
          (\i. ring_mul s ((h:A->B)((d:num->A) i)) ((w:num->B) i))` THEN
      REWRITE_TAC[RING_SUM] THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_POW; RING_MUL; FINITE_NUMSEG_LT; IN_ELIM_THM];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism(r,s) (h:A->B)`);
       MATCH_MP RING_HOMOMORPHISM_POW
       (ASSUME `ring_homomorphism(r,s) (h:A->B)`); RING_POW] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [free_basis]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN `!i. i < n ==> (c:num->A) i = ring_0 r` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "sepr" MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `k:num` THEN
      USE_THEN "key" (MP_TAC o C MP
       (ASSUME `!i. i < n ==> (c:num->A) i IN ring_carrier r`) o
       SPECL [`k:num`; `c:num->A`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism(r,s) (h:A->B)`)] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `u:num->B` THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = \k i. basis_coordinates (r,s) (h:A->B) n w ((u:num->B) k) i` THEN
  SUBGOAL_THEN
   `!k i. i < n ==> (c:num->num->A) k i IN ring_carrier r`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC BASIS_COORDINATES_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ring_sum s {i | i < n}
          (\i. ring_mul s ((h:A->B)((c:num->num->A) k i)) ((w:num->B) i)) =
        u k`
  (LABEL_TAC "sumu") THENL
   [GEN_TAC THEN EXPAND_TAC "c" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC BASIS_COORDINATES_EXPAND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:num (b:num->A).
        (!i. i < n ==> b i IN ring_carrier r)
        ==> ring_sum s {i | i < n}
              (\i. ring_mul s ((h:A->B)
                       (ring_sub r (b i) ((c:num->num->A) k i)))
                              ((w:num->B) i)) =
            ring_sub s (ring_sum s {i | i < n} (\i. ring_mul s (h(b i)) (w i)))
                       ((u:num->B) k)`
  (LABEL_TAC "diff") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "sumu" (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
     [GSYM(SPEC `k:num` th)]) THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB
     (ASSUME `ring_homomorphism(r,s) (h:A->B)`)] THEN
    MATCH_MP_TAC RING_SUB_RDISTRIB THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> ?l. l IN ring_carrier r /\
                !k. ring_divides r (ring_pow r a k)
                      (ring_sub r l ((c:num->num->A) k i))`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "limr" (MP_TAC o SPEC `\k. (c:num->num->A) k i`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `!i. i < n
          ==> ring_sub r ((c:num->num->A) (SUC k) i) (c k i) IN
              ring_carrier r`
    ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
    USE_THEN "key" (MP_TAC o C MP (ASSUME
     `!i. i < n
          ==> ring_sub r ((c:num->num->A) (SUC k) i) (c k i) IN
              ring_carrier r`) o BETA_RULE o SPECL
     [`k:num`; `\i. ring_sub r ((c:num->num->A) (SUC k) i) (c k i)`]) THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
     [USE_THEN "diff" (MP_TAC o C MP (SPEC `SUC k` (ASSUME
       `!k i. i < n ==> (c:num->num->A) k i IN ring_carrier r`)) o
       SPECL [`k:num`; `(c:num->num->A) (SUC k)`]) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `L:num->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  EXISTS_TAC
   `ring_sum s {i | i < n} (\i. ring_mul s ((h:A->B)((L:num->A) i))
                                          ((w:num->B) i))` THEN
  REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN
   `(!i. i < n ==> (L:num->A) i IN ring_carrier r) /\
    (!i. i < n ==> ring_sub r (L i) ((c:num->num->A) k i) IN ring_carrier r)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  USE_THEN "diff" (MP_TAC o C MP (ASSUME
   `!i. i < n ==> (L:num->A) i IN ring_carrier r`) o
   SPECL [`k:num`; `L:num->A`]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "key" (MP_TAC o C MP (ASSUME
   `!i. i < n ==> ring_sub r ((L:num->A) i) ((c:num->num->A) k i) IN
                  ring_carrier r`) o BETA_RULE o SPECL
   [`k:num`; `\i. ring_sub r ((L:num->A) i) ((c:num->num->A) k i)`]) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Steps 3 and 4. A Dedekind domain that is complete for a nonzero ideal j   *)
(* is local: two maximal ideals p and q would give, from the factorization   *)
(* of j and a comaximal splitting, an element e with e^2 - e in j, e in p    *)
(* and 1 - e in q, whose idempotent lift (ADICALLY_COMPLETE_IDEMPOTENT_LIFT, *)
(* completion.ml) is neither 0 nor 1.                                        *)
(* The integral closure B of a Dedekind domain in a finite extension L of    *)
(* its fraction field K, with [L:K] nonzero in K, is Dedekind                *)
(* (INTEGRAL_CLOSURE_DEDEKIND). Over a complete DVR, B is complete for the   *)
(* extended maximal ideal, hence local, hence a DVR, complete for its        *)
(* maximal ideal and free of rank [L:K] (COMPLETE_DVR_INTEGRAL_CLOSURE).     *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_ADICALLY_COMPLETE_LOCAL = prove
 (`!r (j:A->bool).
        dedekind_domain r /\ ring_ideal r j /\ ~(j = {ring_0 r}) /\
        adically_complete r j
        ==> local_ring r`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_IMP_INTEGRAL_DOMAIN) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`]
    ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
  ASM_REWRITE_TAC[SUBSET; jacobson_radical; IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!m. maximal_ideal r m ==> (j:A->bool) SUBSET m` ASSUME_TAC
  THENL [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IDEAL_EXISTS; INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:A->bool`; `q:A->bool`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `p:A->bool = q` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `prime_ideal r (p:A->bool) /\ prime_ideal r q /\
    ring_ideal r p /\ ring_ideal r q /\
    p SUBSET ring_carrier r /\ q SUBSET ring_carrier r /\
    ~(ring_1 r IN p) /\ ~(ring_1 r IN q) /\
    j SUBSET p /\ j SUBSET q`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL; RING_IDEAL_IMP_SUBSET;
                  MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = {ring_0 r:A})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(j = {ring_0 r:A})` THEN
    REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ] THEN
    ASM_MESON_TAC[SING_SUBSET; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  ABBREV_TAC `a = ideal_valuation r p (j:A->bool)` THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `j:A->bool`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `a:num` th) THEN MP_TAC(SPEC `SUC a` th)) THEN
  REWRITE_TAC[LE_REFL; ARITH_RULE `~(SUC a <= a)`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(a:num = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((j:A->bool) SUBSET ideal_pow r p (SUC 0))` THEN
    ASM_SIMP_TAC[GSYM ONE; IDEAL_POW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `ideal_pow r p a:A->bool`]
    DEDEKIND_IDEAL_SUBSET_IFF_DIVIDES) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_IDEAL_IMP_SUBSET) THEN
  SUBGOAL_THEN `ideal_pow r (p:A->bool) a SUBSET ring_carrier r`
  ASSUME_TAC THENL
   [MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW]; ALL_TAC] THEN
  SUBGOAL_THEN `~((i:A->bool) SUBSET p)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~((j:A->bool) SUBSET ideal_pow r p (SUC a))` THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `j:A->bool`)) THEN
    REWRITE_TAC[IDEAL_POW_SUC] THEN
    SUBGOAL_THEN
     `ideal_prod r (p:A->bool) (ideal_pow r p a) =
      ideal_prod r (ideal_pow r p a) p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC IDEAL_PROD_COMM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC IDEAL_PROD_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(i:A->bool) SUBSET q` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `q:A->bool`; `ideal_pow r p a:A->bool`;
                   `i:A->bool`] IDEAL_PROD_SUBSET_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A->bool`; `p:A->bool`; `a:num`]
      IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~((p:A->bool) SUBSET q)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `maximal_ideal r (p:A->bool)` THEN
      REWRITE_TAC[maximal_ideal] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[] THEN EXISTS_TAC `q:A->bool` THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL; PSUBSET];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `i:A->bool`; `a:num`; `1:num`]
    COMAXIMAL_IDEAL_POW) THEN
  ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IDEAL_COMAXIMAL] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_1 r:A` o MATCH_MP (SET_RULE
    `s = t ==> !x:A. x IN t ==> x IN s`)) THEN
  REWRITE_TAC[RING_1; ring_setadd; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `p:A->bool`; `p:A->bool`; `a:num`]
    IDEAL_POW_SUBSET_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r /\ x IN p /\ y IN q`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:A) IN ideal_pow r p a`; `(y:A) IN i`;
      `ideal_pow r (p:A->bool) a SUBSET p`; `(i:A->bool) SUBSET q`;
      `(p:A->bool) SUBSET ring_carrier r`;
      `(q:A->bool) SUBSET ring_carrier r`] THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `x:A`]
    ADICALLY_COMPLETE_IDEMPOTENT_LIFT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r x x) x = ring_neg r (ring_mul r x (y:A))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sub r (ring_mul r x x) (ring_mul r x (ring_add r x (y:A)))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          lhs(concl th) = `ring_1 r:A`)) THEN
        ASM_SIMP_TAC[RING_MUL_RID];
        MATCH_MP_TAC(RING_RULE
         `ring_sub (r:A ring) (ring_mul r x x)
                   (ring_mul r x (ring_add r x y)) =
          ring_neg r (ring_mul r x y)`) THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `j:A->bool`)) THEN
      MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `e = ring_0 r \/ e = ring_1 (r:A ring)` MP_TAC THENL
   [SUBGOAL_THEN `ring_mul r e (ring_sub r e (ring_1 r)) = ring_0 (r:A ring)`
    MP_TAC THENL
     [TRANS_TAC EQ_TRANS `ring_sub r (ring_mul r e e) (e:A)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_mul (r:A ring) e (ring_sub r e (ring_1 r)) =
          ring_sub r (ring_mul r e e) e`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_SUB_REFL]];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_SUB; RING_1; RING_SUB_EQ_0]];
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [UNDISCH_TAC `~(ring_1 r IN (q:A->bool))` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      lhs(concl th) = `ring_1 r:A`)) THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_neg r x IN (q:A->bool)` MP_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `x:A`] RING_SUB_LZERO) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ASSUME `(j:A->bool) SUBSET q`) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o MATCH_MP IN_RING_IDEAL_NEG o
        CONJ (ASSUME `ring_ideal r (q:A->bool)`)) THEN
      ASM_SIMP_TAC[RING_NEG_NEG]];
    UNDISCH_TAC `~(ring_1 r IN (p:A->bool))` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 r = ring_add r (ring_sub r (ring_1 r) x) (x:A)` SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_1 (r:A ring) = ring_add r (ring_sub r (ring_1 r) x) x`) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MP_TAC(ASSUME `(j:A->bool) SUBSET p`) THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]]);;

let INTEGRAL_CLOSURE_DEDEKIND = prove
 (`!r (l:B ring) h n g.
        dedekind_domain r /\ field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> dedekind_domain
             (subring_generated l
               ({x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_FINITELY_GENERATED) THEN
  ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN; DEDEKIND_IMP_INTEGRALLY_CLOSED] THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                 RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field(l:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    (!a. a IN ring_carrier r ==> (f:A->B) a IN ic)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated l ic) (f:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(subring_generated l (ic:B->bool))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[dedekind_domain] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NOETHERIAN_FINITE_TYPE_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `f:A->B`] THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN] THEN
    MATCH_MP_TAC FINITE_IMP_FINITE_TYPE_ALGEBRA THEN
    ASM_REWRITE_TAC[finite_algebra];
    EXPAND_TAC "ic" THEN MATCH_MP_TAC INTEGRALLY_CLOSED_INTEGRAL_CLOSURE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_extension (r,subring_generated l ic) (f:A->B)`
  ASSUME_TAC THENL
   [REWRITE_TAC[integral_extension] THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[INTEGRAL_ELEMENT_SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    EXPAND_TAC "ic" THEN REWRITE_TAC[IN_INTEGRAL_CLOSURE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`;
                 `p:B->bool`] MAXIMAL_IDEAL_INTEGRAL_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN
    EXISTS_TAC `subring_generated l (ic:B->bool)` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  UNDISCH_TAC `~(p = {ring_0(subring_generated l (ic:B->bool))})` THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC INTEGRAL_EXTENSION_INCOMPARABILITY THEN
  MAP_EVERY EXISTS_TAC
   [`r:A ring`; `subring_generated l (ic:B->bool)`; `f:A->B`] THEN
  ASM_REWRITE_TAC[PRIME_IDEAL_0] THEN CONJ_TAC THENL
   [REWRITE_TAC[SING_SUBSET] THEN MATCH_MP_TAC IN_RING_IDEAL_0 THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
    REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED; IN_SING] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_0]]);;

let COMPLETE_DVR_INTEGRAL_CLOSURE = prove
 (`!r (l:B ring) h n g m.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        field_extension(fraction_ring r,l) h /\
        free_basis (fraction_ring r,l) h n g /\
        ~(ring_of_num (fraction_ring r) n = ring_0 (fraction_ring r))
        ==> DVR(subring_generated l
                 ({x | integral_element (r,l)
                   (h o ring_fractionate r {a:A | ring_regular r a}) x})) /\
            (?w. free_basis
                  (r,subring_generated l
                       ({x | integral_element (r,l)
                         (h o ring_fractionate r {a | ring_regular r a}) x}))
                  (h o ring_fractionate r {a | ring_regular r a}) n w) /\
            ?M. maximal_ideal
                  (subring_generated l
                    ({x | integral_element (r,l)
                      (h o ring_fractionate r {a | ring_regular r a}) x})) M /\
                adically_complete
                  (subring_generated l
                    ({x | integral_element (r,l)
                      (h o ring_fractionate r {a | ring_regular r a}) x})) M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [DVR]) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->B` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `n:num`;
                 `g:num->B`] INTEGRAL_CLOSURE_DEDEKIND) THEN
  ASM_SIMP_TAC[DVR_IMP_DEDEKIND] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(r,l)
     ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})`
  MP_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
    EXISTS_TAC `fraction_ring r:(A#A->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM;
                 RING_MONOMORPHISM_FRACTIONATE];
    ALL_TAC] THEN
  ABBREV_TAC
   `f = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `ic = {x | integral_element (r,l) (f:A->B) x}` THEN
  SUBGOAL_THEN
   `(ic:B->bool) subring_of l /\
    (!a. a IN ring_carrier r ==> (f:A->B) a IN ic)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ic" THEN ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING] THEN
    MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `f:A->B`]
      INTEGRAL_CLOSURE_SUPSET_IMAGE) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,subring_generated l ic) (f:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN;
                 SUBSET; FORALL_IN_IMAGE; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `PID(r:A ring)` THEN REWRITE_TAC[PID; principal_ideal] THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `maximal_ideal r (m:A->bool)` THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `m:A->bool`)) THEN
    ASM_REWRITE_TAC[IDEAL_GENERATED_0; MAXIMAL_IDEAL_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->B) t IN ring_carrier(subring_generated l ic) /\
    ~(f t = ring_0(subring_generated l ic))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
                 RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ABBREV_TAC `S = subring_generated l (ic:B->bool)` THEN
  MP_TAC(ISPECL [`r:A ring`; `S:B ring`; `f:A->B`; `n:num`; `w:num->B`;
                 `t:A`] ADICALLY_COMPLETE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `J = ideal_generated S {(f:A->B) t}` THEN
  SUBGOAL_THEN `ring_ideal S (J:B->bool) /\ ~(J = {ring_0 S})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
      ALL_TAC] THEN
    DISCH_TAC THEN UNDISCH_TAC `~((f:A->B) t = ring_0 S)` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:A->B) t IN J` MP_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:B ring`; `J:B->bool`] DEDEKIND_ADICALLY_COMPLETE_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:B->bool` o CONJUNCT1 o
    REWRITE_RULE[local_ring; EXISTS_UNIQUE_THM]) THEN
  SUBGOAL_THEN `(J:B->bool) SUBSET M` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:B ring`; `J:B->bool`]
      ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
    ASM_REWRITE_TAC[SUBSET; jacobson_radical; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~field(S:B ring)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `M = {ring_0 S:B}` ASSUME_TAC THENL
     [UNDISCH_TAC `field(S:B ring)` THEN
      REWRITE_TAC[FIELD_EQ_NO_PROPER_IDEALS] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL];
      UNDISCH_TAC `~(J = {ring_0 S:B})` THEN REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM SUBSET_ANTISYM_EQ; SING_SUBSET] THEN
      ASM_SMT_TAC[IN_RING_IDEAL_0]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[DVR_IFF_LOCAL_DEDEKIND];
    EXISTS_TAC `w:num->B` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `M:B->bool` THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`S:B ring`; `M:B->bool`; `J:B->bool`]
    DEDEKIND_LOCAL_IDEAL_MAXIMAL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:num`) THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_FROM_IDEAL_POW THEN EXISTS_TAC `e:num` THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `(J:B->bool) SUBSET M` THEN ASM_REWRITE_TAC[IDEAL_POW_0] THEN
  ASM_SMT_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL; RING_1; SUBSET]);;
