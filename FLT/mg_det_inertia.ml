(* ========================================================================= *)
(* The determinant on the inertia group at a prime q that divides the level  *)
(* once: the general statement and the form for an eigenform.                *)
(*                                                                           *)
(* The statement (D) is proved in three forms: for an eigenform              *)
(* (MG_DET_INERTIA_F, in this file, after the general lemmas), at a point of *)
(* the rational Hecke algebra of J_1(M) (MG_DET_INERTIA_PT,                  *)
(* FLT/mg_det_inertia_hecke.ml) and in that algebra itself                   *)
(* (MG_DET_INERTIA_H, FLT/mg_det_inertia_tate.ml).                           *)
(*                                                                           *)
(* The statement. Let r be an adic Galois representation whose determinant   *)
(* at the Frobenius elements at the primes l outside a finite set is E(l) l, *)
(* where E(l) depends on l modulo M only and is multiplicative. Let sg lie   *)
(* in the inertia group at a place over q, q || M, q not the prime p of the  *)
(* coefficients, and let sg raise the q-th roots of unity to the power u, u  *)
(* = 1 modulo M DIV q. Then det r(sg) = E(u).                                *)
(*                                                                           *)
(* How the proof goes (GALOIS_REP_ADIC_DET_OF_FROBENIUS_CLASS). Fix n. The   *)
(* reduction of r modulo j^n is at finite level: it kills the elements that  *)
(* fix a finite set s. Frobenius's density theorem (FLT/frobdensity.ml,      *)
(* in the form of FLT/galrepfrob.ml), applied to a finite Galois             *)
(* subfield that contains s, a primitive M-th and a primitive p^n-th root of *)
(* unity, gives a prime l outside the finite set, a Frobenius element f at   *)
(* l, an element c and an exponent i such that sg agrees with c f^i c^-1 on  *)
(* these elements (FROBENIUS_POWER_CONJUGATE_ON_FINITE_SET). On the roots of *)
(* unity this reads l^i = u modulo M (sg raises the M-th roots of unity to   *)
(* the power u: MLRPC_INERTIA_POW_LEVEL of FLT/ml_aut_repchi_rel.ml)         *)
(* and l^i = 1 modulo p^n (the inertia group at q fixes the roots of unity   *)
(* of order prime to q). So det r(sg) = det r(f)^i = E(l)^i l^i = E(u)       *)
(* modulo j^n, for every n, and the intersection of the j^n is 0. No         *)
(* character E o c is built and Dirichlet's theorem is not used: the         *)
(* hypothesis on E is asked in the form "E(l)^i = d whenever l^i = u modulo  *)
(* M".                                                                       *)
(*                                                                           *)
(* For the eigenform (MG_DET_INERTIA_F): E(l) = i(ph(e l)); toC is injective *)
(* on s and toC(e l) = chi l for a Dirichlet character chi modulo M, so      *)
(* e(l)^i = e(u) when l^i = u modulo M.                                      *)
(*                                                                           *)
(* The first section has general lemmas.                                     *)
(* No new definitions.                                                       *)
(*                                                                           *)
(* Loading. The needs lines load the chains of FLT/jonehyp.ml,               *)
(* jzerohecke.ml, ribbon.ml, toricdichotomy.ml, galrepcond.ml,               *)
(* qbarclosure.ml, Elliptic/ecgalq.ml, FLT/mf_newformnotions.ml and          *)
(* ml_inputs.ml one after the other. FLT/galrepfrob.ml brings the            *)
(* density theorem in the form of the consumers of FLT/galrep.ml;            *)
(* FLT/ml_aut_repchi_rel.ml the lemmas MLRPC_QBAR_FACTS,                     *)
(* MLRPC_INERTIA_POW_LEVEL, MLRPC_CYCLOTOMIC_CHARACTER_POW,                  *)
(* MLRPC_GALOIS_BASE_EQ, MLRPC_CHARPOLY_QUADRATIC_TRACE_DET and, through     *)
(* FLT/valuationtr28.ml, VALUATION_INERTIA_GROUP_ROOT_OF_UNITY and           *)
(* IS_FROBENIUS_AT_ROOT_OF_UNITY_NOT_DIVIDES. The prioritize calls between   *)
(* the needs lines are such that in a fresh load every file of the closure   *)
(* is read under the numeral priorities of a fresh load of the needs line    *)
(* that brings it. type_invention_error is switched off before every needs   *)
(* line and put back after the last one. For its own text the file calls     *)
(* prioritize_int, _real, _complex, _num (num on top) with                   *)
(* type_invention_error on, and restores the interface and the flag at the   *)
(* end.                                                                      *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

let mg_det_inertia_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/jonehyp.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/jzerohecke.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/ribbon.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/toricdichotomy.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/galrepcond.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/qbarclosure.ml";;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "Elliptic/ecgalq.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/mf_newformnotions.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_inputs.ml";;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/galrepfrob.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/ml_aut_repchi_rel.ml";;
type_invention_error := mg_det_inertia_saved_tie;;

let mg_det_inertia_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Cancelling the cofactor N DIV d in a congruence modulo N.                 *)
(* ------------------------------------------------------------------------- *)

let CONG_MULT_CANCEL_QUOTIENT = prove
 (`!N d x y.
        ~(N = 0) /\ d divides N /\
        (x * (N DIV d) == (N DIV d) * y) (mod N)
        ==> (x == y) (mod d)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ; divides; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `e:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  MP_TAC(SPECL [`e:num`; `x:num`; `y:num`; `d:num`] CONG_MULT_LCANCEL_ALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* An algebraically closed field that is algebraic over the rational field   *)
(* through h is in the setting qbar_setting, and its Galois group over the   *)
(* rational field is the one over the prime subfield (the converse of        *)
(* MLRPC_RATIONAL_BASE of FLT/ml_aut_repchi_rel.ml).                         *)
(* ------------------------------------------------------------------------- *)

let QBAR_SETTING_OF_RATIONAL_ALGEBRAIC = prove
 (`!(k:A ring) (h:real->A).
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h
        ==> qbar_setting k /\
            galois_group (rational_field,k) h =
            galois_group (subfield_generated k {},k) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    RATIONAL_FIELD_HOMOMORPHISM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[QBAR_SETTING_ALGEBRAIC; algebraic_extension;
                    FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real->A`; `rational_field`; `k:A ring`; `x:A`]
      ALGEBRAIC_OVER_RANGE) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES;
                    SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC GALOIS_GROUP_RATIONAL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius's density theorem with the roots of unity. In the setting       *)
(* qbar_setting let sg be an element of the Galois group, s a finite set of  *)
(* elements, N a nonzero number and ps a finite set of primes. Then there    *)
(* are a prime l outside ps not dividing N, a Frobenius element f at a place *)
(* over l, an element c and an exponent i such that sg agrees on s with the  *)
(* conjugate by c of f^i; and if sg raises the d-th roots of unity to the    *)
(* power u, d a divisor of N, then l^i = u modulo d. (The finite Galois      *)
(* subfield of the density theorem is taken to contain s and a primitive     *)
(* N-th root of unity; f raises the N-th roots of unity to the power l.)     *)
(* ------------------------------------------------------------------------- *)

let FROBENIUS_POWER_CONJUGATE_ON_FINITE_SET = prove
 (`!(k:A ring) s sg N ps.
        qbar_setting k /\ FINITE s /\ s SUBSET ring_carrier k /\
        FINITE ps /\ ~(N = 0) /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I)
        ==> ?l v m f c i.
              prime l /\ ~(l IN ps) /\ ~(l divides N) /\
              valuation_lies_over k (v,m) l /\
              is_frobenius_at (subfield_generated k {},k) I (v,m) l f /\
              c IN group_carrier(galois_group(subfield_generated k {},k) I) /\
              (!x. x IN s
                   ==> sg x =
                       group_conjugation
                        (galois_group(subfield_generated k {},k) I) c
                        (group_pow
                          (galois_group(subfield_generated k {},k) I) f i)
                        x) /\
              (!d u. d divides N /\
                     (!z. z IN ring_carrier k /\ ring_pow k z d = ring_1 k
                          ==> sg z = ring_pow k z u)
                     ==> (l EXP i == u) (mod d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLRPC_QBAR_FACTS) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_pow k (zt:A) N = ring_1 k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_POW_RING_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (k,k) (sg:A->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MLRPC_GALOIS_RING_HOMOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`;
                 `(zt:A) INSERT s`] FINITE_GALOIS_SUBFIELDS_FINITE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; INSERT_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->bool`; `sg:A->A`;
                 `(ps:num->bool) UNION {d | d divides N}`]
    FROBENIUS_DENSITY_GALOIS_GROUP_UNCOND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_DIVISORS]; ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)))))) THEN
  MAP_EVERY EXISTS_TAC
   [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`; `c:A->A`; `i:num`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MLRPC_FROBENIUS_IN_GALOIS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`; `f:A->A`;
    `c:A->A`; `N:num`; `l:num`; `i:num`; `zt:A`]
   GALOIS_GROUP_CONJUGATION_POW_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC IS_FROBENIUS_AT_ROOT_OF_UNITY_NOT_DIVIDES THEN
    MAP_EVERY EXISTS_TAC
     [`subfield_generated (k:A ring) {}`; `I:A->A`; `v:A->bool`;
      `m:A->bool`; `N:num`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  SUBGOAL_THEN `(sg:A->A) zt = ring_pow k zt (l EXP i)` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:num`; `u:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(N DIV d) * d = N` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM DIVIDES_DIV_MULT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_pow k (zt:A) (N DIV d)` o
    check (fun th -> is_forall(concl th) && free_in `u:num` (concl th))) THEN
  ASM_SIMP_TAC[RING_POW; RING_POW_POW] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th; RING_POW_POW;
                 RING_POW]) THEN
  ASM_SIMP_TAC[RING_POW_EQ_GEN] THEN DISCH_TAC THEN
  MATCH_MP_TAC CONG_MULT_CANCEL_QUOTIENT THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of an adic representation at an element sg of the Galois  *)
(* group that fixes the roots of unity of p-power order and raises the L-th  *)
(* roots of unity to the power w, when the determinants at the Frobenius     *)
(* elements at the primes l outside a finite set are ev(l) l: if ev(l)^i = t *)
(* for all such l and all i with l^i = w modulo L, then det r(sg) = t.       *)
(* (For every n, sg agrees modulo j^n with a conjugate of f^i, f a Frobenius *)
(* element at l, and l^i = w modulo L, l^i = 1 modulo p^n; the proof follows *)
(* GALOIS_REP_ADIC_DET_CYCLOTOMIC_OF_FROBENIUS of FLT/galrep.ml.)            *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_ADIC_DET_OF_FROBENIUS_CLASS = prove
 (`!(k:A ring) (a:R ring) j (r:(A->A)->R^N^N) p ps L (ev:num->R) sg w t.
        qbar_setting k /\
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        galois_rep_adic (subfield_generated k {},k) I a j r /\
        prime p /\ ring_of_num a p IN j /\ FINITE ps /\ ~(L = 0) /\
        t IN ring_carrier a /\
        (!l v m f.
            prime l /\ ~(l IN ps) /\ ~(l divides L) /\ ~(l = p) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l f
            ==> ev l IN ring_carrier a /\
                ring_matrix_det a (r f) =
                ring_mul a (ev l) (ring_of_num a l)) /\
        sg IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!z. z IN ring_carrier k /\ ring_pow k z L = ring_1 k
             ==> sg z = ring_pow k z w) /\
        (!n z. z IN ring_carrier k /\ ring_pow k z (p EXP n) = ring_1 k
               ==> sg z = z) /\
        (!l i. prime l /\ ~(l IN ps) /\ ~(l divides L) /\ ~(l = p) /\
               (l EXP i == w) (mod L)
               ==> ring_pow a (ev l) i = t)
        ==> ring_matrix_det a (r sg) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `galois_rep_adic (subfield_generated k {},k) I a j
      (r:(A->A)->R^N^N)` THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal a (j:R->bool) /\ j SUBSET ring_carrier a`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[proper_ideal; RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!gg. gg IN group_carrier
              (galois_group(subfield_generated k {},k) I)
        ==> ring_matrix a ((r:(A->A)->R^N^N) gg)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) sg)) t IN
        ideal_pow a j n`
  ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`a:R ring`; `j:R->bool`] KRULL_INTERSECTION_RING_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_sub a (ring_matrix_det a ((r:(A->A)->R^N^N) sg)) t` o
     MATCH_MP (SET_RULE
      `!s (a:B). INTERS s = {a} ==> !x. (!u. u IN s ==> x IN u) ==> x = a`))
    THEN ASM_REWRITE_TAC[FORALL_IN_GSPEC; IN_UNIV] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MATRIX_DET]] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o
    check (fun th -> can (find_term (fun tm -> is_const tm &&
        fst(dest_const tm) = "galois_rep_finite_level")) (concl th))) THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->bool`; `sg:A->A`; `L * p EXP n`;
                 `(p:num) INSERT ps`]
    FROBENIUS_POWER_CONJUGATE_ON_FINITE_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_INSERT; MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[IN_INSERT; DE_MORGAN_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `v:A->bool`
   (X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f:A->A`
   (X_CHOOSE_THEN `c:A->A` (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `~(l divides L)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(l divides L * p EXP n)` THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN
    SPEC_TAC(`p EXP n`,`y:num`) THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(l EXP i == w) (mod L) /\ (l EXP i == 1) (mod (p EXP n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    (CONJ_TAC THENL
      [SPEC_TAC(`p EXP n`,`y:num`) THEN CONV_TAC NUMBER_RULE; ALL_TAC]) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow a ((ev:num->R) l) i = t` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`l:num`; `v:A->bool`; `m:A->bool`; `f:A->A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MLRPC_FROBENIUS_IN_GALOIS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(r:(A->A)->R^N^N) c IN group_carrier(general_linear_group a) /\
    r f IN group_carrier(general_linear_group a)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism
       (galois_group(subfield_generated k {},k) I,
        general_linear_group a) (r:(A->A)->R^N^N)` THEN
    REWRITE_TAC[group_homomorphism] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det a ((r:(A->A)->R^N^N)
      (group_conjugation
        (galois_group(subfield_generated k {},k) I) c
        (group_pow (galois_group(subfield_generated k {},k) I) f i))) =
    ring_mul a t (ring_of_num a (l EXP i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_conjugation] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
      MATCH_MP GROUP_HOMOMORPHISM_INV th; MATCH_MP GROUP_HOMOMORPHISM_POW th;
      GROUP_MUL; GROUP_INV; GROUP_POW]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_MATRIX_DET_CONJUGATE o
      lhand o snd) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`general_linear_group(a:R ring):(R^N^N)group`;
                     `(r:(A->A)->R^N^N) f`; `i:num`] GROUP_POW) THEN
      UNDISCH_TAC
       `(r:(A->A)->R^N^N) c IN group_carrier(general_linear_group a)` THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP_DET_POW; RING_MUL_POW; RING_OF_NUM;
                 RING_OF_NUM_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix a ((r:(A->A)->R^N^N)
      (group_conjugation
        (galois_group(subfield_generated k {},k) I) c
        (group_pow (galois_group(subfield_generated k {},k) I) f i)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:A ring) {}`; `k:A ring`; `I:A->A`;
    `general_linear_group(quotient_ring (a:R ring) (ideal_pow a j n))
       :((R->bool)^N^N)group`;
    `\gg. ring_matrix_map (ring_coset (a:R ring) (ideal_pow a j n))
                         ((r:(A->A)->R^N^N) gg)`;
    `s:A->bool`; `sg:A->A`;
    `group_conjugation (galois_group(subfield_generated k {},k) I)
       c (group_pow (galois_group(subfield_generated k {},k) I)
            (f:A->A) i)`]
   GALOIS_REP_FIXED_SET_AGREE) THEN
  ASM_SIMP_TAC[GROUP_CONJUGATION; GROUP_POW] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `a:R ring` THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `ring_matrix_det (quotient_ring (a:R ring) (ideal_pow a j n))
      :(R->bool)^N^N->(R->bool)`) THEN
  MP_TAC(ISPECL [`a:R ring`; `quotient_ring (a:R ring) (ideal_pow a j n)`;
                 `ring_coset (a:R ring) (ideal_pow a j n)`]
    RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW; RING_MATRIX_DET;
               RING_MUL; RING_OF_NUM] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC RING_IDEAL_SUB_TRANS THEN
  EXISTS_TAC `ring_mul a t (ring_of_num (a:R ring) (l EXP i))` THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_MATRIX_DET; RING_MUL;
               RING_OF_NUM] THEN
  SUBGOAL_THEN
   `ring_sub a t (ring_mul a t (ring_of_num (a:R ring) (l EXP i))) =
    ring_mul a t (ring_sub a (ring_of_num a 1) (ring_of_num a (l EXP i)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_OF_NUM; RING_OF_NUM_1; RING_RULE
     `ring_sub r x (ring_mul r x y) =
      ring_mul r x (ring_sub r (ring_1 r) y):A`];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
  MP_TAC(ISPECL [`a:R ring`; `1`; `l EXP i`; `p EXP n`]
    RING_OF_NUM_SUB_IN_IDEAL_CONG) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[CONG_SYM]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `(s:R->bool) SUBSET u ==> x IN s ==> x IN u`) THEN
  MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET; EMPTY_SUBSET;
               RING_OF_NUM_EXP] THEN
  MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The inertia group at q on the roots of unity, q || M.                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* In the setting qbar_setting: an element sg of the inertia group at a      *)
(* place over q that raises the q-th roots of unity to the power u, u = 1    *)
(* modulo M DIV q, q || M, lies in the Galois group, raises the M-th roots   *)
(* of unity to the power u (MLRPC_INERTIA_POW_LEVEL), fixes the roots of     *)
(* unity of p-power order for a prime p other than q                         *)
(* (VALUATION_INERTIA_GROUP_ROOT_OF_UNITY), and u is prime to M              *)
(* (MLRPC_CYCLOTOMIC_CHARACTER_POW).                                         *)
(* ------------------------------------------------------------------------- *)

let MG_DET_INERTIA_FACTS = prove
 (`!(k:A ring) M q p v m sg u.
        qbar_setting k /\ ~(M = 0) /\ prime q /\ prime p /\ ~(p = q) /\
        q divides M /\ ~(q EXP 2 divides M) /\
        valuation_lies_over k (v,m) q /\
        sg IN group_carrier
               (inertia_group (subfield_generated k {},k) I
                  (subring_generated k v) m) /\
        (u == 1) (mod (M DIV q)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z q = ring_1 k
             ==> sg z = ring_pow k z u)
        ==> sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
            (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
                 ==> sg z = ring_pow k z u) /\
            (!n z. z IN ring_carrier k /\ ring_pow k z (p EXP n) = ring_1 k
                   ==> sg z = z) /\
            coprime(u,M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MLRPC_QBAR_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MLRPC_INERTIA_IN_GALOIS) THEN
  SUBGOAL_THEN `~(q divides (M DIV q))` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(q EXP 2 divides M)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `M = (M DIV q) * q` SUBST1_TAC THENL
     [ASM_MESON_TAC[DIVIDES_DIV_MULT]; ALL_TAC] THEN
    UNDISCH_TAC `q divides (M DIV q)` THEN
    SPEC_TAC(`M DIV q`,`x:num`) THEN REWRITE_TAC[EXP_2] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
        ==> (sg:A->A) z = ring_pow k z u`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLRPC_INERTIA_POW_LEVEL THEN
    MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_INERTIA_GROUP_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC
     [`I:A->A`; `subfield_generated (k:A ring) {}`; `k:A ring`; `v:A->bool`;
      `m:A->bool`; `q:num`; `p EXP n`] THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[PRIME_DIVEXP; DIVIDES_PRIME_PRIME];
    MP_TAC(ISPECL [`k:A ring`; `M:num`; `sg:A->A`; `u:num`]
      MLRPC_CYCLOTOMIC_CHARACTER_POW) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same from the hypotheses over (rational_field,k) h, with the setting  *)
(* and the Galois group over the prime subfield.                             *)
(* ------------------------------------------------------------------------- *)

let MG_DET_INERTIA_RATIONAL_FACTS = prove
 (`!(k:A ring) (h:real->A) M q p v m sg u.
        algebraically_closed_field k /\
        algebraic_extension (rational_field,k) h /\
        ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
        ~(q EXP 2 divides M) /\ ~(p = q) /\
        valuation_lies_over k (v,m) q /\
        sg IN group_carrier(inertia_group (rational_field,k) h
                              (subring_generated k v) m) /\
        (u == 1) (mod (M DIV q)) /\
        (!z. z IN ring_carrier k /\ ring_pow k z q = ring_1 k
             ==> sg z = ring_pow k z u)
        ==> qbar_setting k /\
            galois_group (rational_field,k) h =
            galois_group (subfield_generated k {},k) I /\
            sg IN group_carrier(galois_group (subfield_generated k {},k) I) /\
            (!z. z IN ring_carrier k /\ ring_pow k z M = ring_1 k
                 ==> sg z = ring_pow k z u) /\
            (!n z. z IN ring_carrier k /\ ring_pow k z (p EXP n) = ring_1 k
                   ==> sg z = z) /\
            coprime(u,M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `h:real->A`]
    QBAR_SETTING_OF_RATIONAL_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MG_DET_INERTIA_FACTS THEN
  MAP_EVERY EXISTS_TAC [`q:num`; `v:A->bool`; `m:A->bool`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `sg IN group_carrier(inertia_group (rational_field,k) (h:real->A)
                          (subring_generated k v) m)` THEN
  ASM_REWRITE_TAC[inertia_group; decomposition_group]);;

(* ========================================================================= *)
(* (D) for an eigenform. In the setting of JONE_EIGENFORM_GALOIS_REP         *)
(* (FLT/mg_top_g1.ml), q || M, q not lp, for every o2, i, r with the         *)
(* clauses (C1), (C2) of its conclusion: an element sg of the inertia group  *)
(* at a place over q that raises the q-th roots of unity to the power u, u a *)
(* prime outside M and ps, u = 1 modulo M DIV q, has det r(sg) = i(ph(e u)). *)
(* ========================================================================= *)

let MG_DET_INERTIA_F = prove
 (`!(k:B ring) (h:real->B) (o1:R ring) (s:A ring)
   (M:num) (chi:num->complex) (f:complex->complex) (lp:num) (ps:num->bool)
   (toC:A->complex) (ph:A->R) (b:num->A) (e:num->A) (q:num)
   (o2:(num->R) ring) i (r:(B->B)->(num->R)^2^2).
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ dirichlet_character M chi /\
    gamma1_eigenform_with M 2 chi f /\
    prime lp /\ FINITE ps /\ lp IN ps /\
    DVR o1 /\ ring_char o1 = 0 /\
    (!j. maximal_ideal o1 j
         ==> adically_complete o1 j /\
             FINITE(ring_carrier(quotient_ring o1 j))) /\
    ~(ring_unit o1 (ring_of_num o1 lp)) /\
    ring_homomorphism(s,complex_ring) toC /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
           ==> x = y) /\
    ring_homomorphism(s,o1) ph /\
    (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
         ==> toC (b l) = qcoefficient (&1) f l /\ toC (e l) = chi l) /\
    prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ ~(lp = q) /\
    DVR o2 /\ ring_char o2 = 0 /\
    (!j. maximal_ideal o2 j
         ==> adically_complete o2 j /\
             FINITE(ring_carrier(quotient_ring o2 j))) /\
    finite_algebra (o1,o2) i /\
    (!x. x IN ring_carrier o1 /\ ring_unit o2 (i x) ==> ring_unit o1 x) /\
    (!x y. x IN ring_carrier o1 /\ y IN ring_carrier o1 /\ i x = i y
           ==> x = y) /\
    (!j. maximal_ideal o2 j
         ==> galois_rep_adic (rational_field,k) h o2 j r) /\
    (!l v m sg.
        prime l /\ ~(l divides M) /\ ~(l IN ps) /\
        valuation_lies_over k (v,m) l /\
        is_frobenius_at (rational_field,k) h (v,m) l sg
        ==> ring_matrix_charpoly o2 (r sg) =
            poly_add o2
             (poly_sub o2 (poly_pow o2 (poly_var o2 one) 2)
               (poly_mul o2 (poly_const o2 (i (ph (b l))))
                 (poly_var o2 one)))
             (poly_const o2
               (i (ring_mul o1 (ph (e l)) (ring_of_num o1 l)))))
    ==> !v m sg (u:num).
          valuation_lies_over k (v,m) q /\
          sg IN group_carrier(inertia_group (rational_field,k) h
                                (subring_generated k v) m) /\
          prime u /\ ~(u divides M) /\ ~(u IN ps) /\
          (u == 1) (mod (M DIV q)) /\
          (!z. z IN ring_carrier k /\ ring_pow k z q = ring_1 k
               ==> sg z = ring_pow k z u)
          ==> ring_matrix_det o2 (r sg) = i (ph (e u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `sg:B->B`; `u:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `M:num`; `q:num`; `lp:num`; `v:B->bool`;
    `m:B->bool`; `sg:B->B`; `u:num`] MG_DET_INERTIA_RATIONAL_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
    (INST_TYPE [`:num->R`,`:R`] MLRPC_GALOIS_BASE_EQ)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN `local_ring (o2:(num->R) ring) /\ noetherian_ring o2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (o2:(num->R) ring)` THEN REWRITE_TAC[DVR] THEN
    MESON_TAC[PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. maximal_ideal (o2:(num->R) ring) j` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `local_ring (o2:(num->R) ring)` THEN
    REWRITE_TAC[local_ring; EXISTS_UNIQUE_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (o1:R ring,o2:(num->R) ring) i`
  ASSUME_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num (o2:(num->R) ring) lp IN j` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`o2:(num->R) ring`; `j:(num->R)->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM] THEN
    SUBGOAL_THEN
     `ring_of_num (o2:(num->R) ring) lp = (i:R->num->R) (ring_of_num o1 lp)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group (subfield_generated k {},k) I,general_linear_group o2)
     (r:(B->B)->(num->R)^2^2)`
  ASSUME_TAC THENL [ASM_SMT_TAC[galois_rep_adic]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (i:R->num->R) ((ph:A->R) ((e:num->A) n)) IN ring_carrier o2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!l v1 m1 fb.
        prime l /\ ~(l IN ps) /\ ~(l divides M) /\ ~(l = lp) /\
        valuation_lies_over k (v1,m1) l /\
        is_frobenius_at (subfield_generated k {},k) I (v1,m1) l fb
        ==> (i:R->num->R) ((ph:A->R) ((e:num->A) l)) IN ring_carrier o2 /\
            ring_matrix_det o2 ((r:(B->B)->(num->R)^2^2) fb) =
            ring_mul o2 (i (ph (e l))) (ring_of_num o2 l)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `v1:B->bool`; `m1:B->bool`; `fb:B->B`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
      SPECL [`l:num`; `v1:B->bool`; `m1:B->bool`; `fb:B->B`] o
      check (fun th -> can (find_term (fun tm -> is_const tm &&
        fst(dest_const tm) = "ring_matrix_charpoly")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`o2:(num->R) ring`; `(r:(B->B)->(num->R)^2^2) fb`;
      `(i:R->num->R) ((ph:A->R) ((b:num->A) l))`;
      `(i:R->num->R)
         (ring_mul o1 ((ph:A->R) ((e:num->A) l)) (ring_of_num o1 l))`]
     MLRPC_CHARPOLY_QUADRATIC_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX;
                      MLRPC_FROBENIUS_IN_GALOIS];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MUL; RING_OF_NUM]];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`o1:R ring`; `o2:(num->R) ring`; `i:R->num->R`]
      RING_HOMOMORPHISM_MUL) THEN
    MP_TAC(ISPECL [`o1:R ring`; `o2:(num->R) ring`; `i:R->num->R`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l n. prime l /\ ~(l IN ps) /\ ~(l divides M) /\ ~(l = lp) /\
          (l EXP n == u) (mod M)
          ==> ring_pow o2 ((i:R->num->R) ((ph:A->R) ((e:num->A) l))) n =
              i (ph (e u))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_pow s ((e:num->A) l) n = e (u:num)`
     (SUBST1_TAC o SYM) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
      SUBGOAL_THEN
       `(toC:A->complex) (e (l:num)) = chi l /\ toC (e (u:num)) = chi u`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`s:A ring`; `complex_ring`; `toC:A->complex`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(e:num->A) l`; `n:num`]) THEN
      ASM_REWRITE_TAC[COMPLEX_RING_POW] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_POW th)]) THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(ph:A->R) ((e:num->A) l) IN ring_carrier o1`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:A ring`; `o1:R ring`; `ph:A->R`]
      RING_HOMOMORPHISM_POW) THEN
    MP_TAC(ISPECL [`o1:R ring`; `o2:(num->R) ring`; `i:R->num->R`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `o2:(num->R) ring`; `j:(num->R)->bool`;
    `r:(B->B)->(num->R)^2^2`; `lp:num`; `ps:num->bool`; `M:num`;
    `\l:num. (i:R->num->R) ((ph:A->R) ((e:num->A) l))`;
    `sg:B->B`; `u:num`; `(i:R->num->R) ((ph:A->R) ((e:num->A) u))`]
   GALOIS_REP_ADIC_DET_OF_FROBENIUS_CLASS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL]);;

the_interface := mg_det_inertia_saved_interface;;
type_invention_error := mg_det_inertia_saved_tie;;
