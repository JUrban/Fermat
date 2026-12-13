(* ========================================================================= *)
(* A point of the Hecke algebra of J_1(M) whose character of diamond         *)
(* operators is not trivial on the classes congruent to 1 modulo M / q kills *)
(* the sum of the diamond operators of these classes.                        *)
(*                                                                           *)
(* Let lam be a homomorphism of the rational Hecke algebra of J_1(M) at the  *)
(* prime p into a field om of characteristic 0, with lam <l> psi (e l) = 1   *)
(* at the primes l outside M and a finite set, where toC (e l) = chi l for a *)
(* Dirichlet character chi modulo M and an injective homomorphism toC of the *)
(* ring s of the e l into the complex numbers, and psi is a homomorphism of  *)
(* s into om. If q divides M and chi d is not 1 for some d prime to M and    *)
(* congruent to 1 modulo M / q, then (JONE_POINT_DIAMOND_SUM_ZERO)           *)
(*                                                                           *)
(*   lam (sum of the <d>, d < M prime to M, d = 1 modulo M / q) = 0.         *)
(*                                                                           *)
(* The proof: c |-> lam <c> is multiplicative and depends on c modulo M      *)
(* (MG_DIAMOND_POINT); a prime l in the class of d outside the finite set    *)
(* (Dirichlet) has lam <l> other than 1, because psi (e l) is not 1: e l is  *)
(* a root of unity other than 1 in the integral domain s, and a              *)
(* homomorphism into a ring of characteristic 0 does not send such an        *)
(* element to 1; multiplication by l permutes the classes and multiplies     *)
(* the sum by lam <l>.                                                       *)
(*                                                                           *)
(* General lemmas:                                                           *)
(*   RING_SUM_TRANSLATION_EQ_0             a sum over a finite set that an   *)
(*     injective self-map t multiplies termwise by a scalar other than 1 is  *)
(*     0, in an integral domain;                                             *)
(*   RING_HOMOMORPHISM_ROOT_OF_UNITY_NE_1  a homomorphism of an integral     *)
(*     domain into a ring of characteristic 0 sends no root of unity other   *)
(*     than 1 to 1.                                                          *)
(*                                                                           *)
(* No new definitions. The text is read under prioritize_num with            *)
(* type_invention_error on; the interface and the flag are restored at the   *)
(* end.                                                                      *)
(* ========================================================================= *)

let mg_jone_diamond_sum_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_det_inertia_hecke.ml";;

let mg_jone_diamond_sum_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A sum that a permutation of its index set multiplies by a scalar other    *)
(* than 1.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_TRANSLATION_EQ_0 = prove
 (`!(r:A ring) (s:K->bool) g t a.
        integral_domain r /\ FINITE s /\
        (!x. x IN s ==> g x IN ring_carrier r) /\
        a IN ring_carrier r /\ ~(a = ring_1 r) /\
        (!x. x IN s ==> t x IN s) /\
        (!x y. x IN s /\ y IN s /\ t x = t y ==> x = y) /\
        (!x. x IN s ==> g (t x) = ring_mul r a (g x))
        ==> ring_sum r s g = ring_0 r`,
  let lemma = GEN_ALL(INTEGRAL_DOMAIN_RULE
   `integral_domain (r:A ring) /\ a IN ring_carrier r /\
    y IN ring_carrier r /\ ~(a = ring_1 r) /\ y = ring_mul r a y
    ==> y = ring_0 r`) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN EXISTS_TAC `a:A` THEN
  ASM_REWRITE_TAC[RING_SUM] THEN
  SUBGOAL_THEN `IMAGE (t:K->K) s = s` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:K->bool`; `t:K->K`] SURJECTIVE_IFF_INJECTIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum r (IMAGE (t:K->K) s) (g:K->A)` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `t:K->K`; `g:K->A`; `s:K->bool`]
    RING_SUM_IMAGE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum r s (\x:K. ring_mul r a ((g:K->A) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[o_THM];
    MATCH_MP_TAC RING_SUM_LMUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A root of unity x other than 1 in an integral domain s is not sent to 1   *)
(* by a homomorphism psi into a ring of characteristic 0.                    *)
(* For x^m = 1 + (x - 1) y_m with psi (y_m) = m when psi x = 1 (induction),  *)
(* and x^n = 1 gives y_n = 0, so n = 0 in the target.                        *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_ROOT_OF_UNITY_NE_1 = prove
 (`!(s:A ring) (r:B ring) psi x n.
        integral_domain s /\ ring_homomorphism (s,r) psi /\
        ring_char r = 0 /\ x IN ring_carrier s /\ ~(n = 0) /\
        ring_pow s x n = ring_1 s /\ ~(x = ring_1 s)
        ==> ~(psi x = ring_1 r)`,
  let lemma1 = RING_RULE
   `x IN ring_carrier (s:A ring) /\ y IN ring_carrier s
    ==> ring_mul s x
         (ring_add s (ring_1 s) (ring_mul s (ring_sub s x (ring_1 s)) y)) =
        ring_add s (ring_1 s)
         (ring_mul s (ring_sub s x (ring_1 s))
                     (ring_add s (ring_mul s x y) (ring_1 s)))`
  and lemma2 = INTEGRAL_DOMAIN_RULE
   `integral_domain (s:A ring) /\ x IN ring_carrier s /\
    y IN ring_carrier s /\ ~(x = ring_1 s) /\
    ring_1 s =
    ring_add s (ring_1 s) (ring_mul s (ring_sub s x (ring_1 s)) y)
    ==> y = ring_0 s` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!m. ?y. y IN ring_carrier s /\
            ring_pow s (x:A) m =
            ring_add s (ring_1 s)
                       (ring_mul s (ring_sub s x (ring_1 s)) y) /\
            (psi:A->B) y = ring_of_num r m`
  (MP_TAC o SPEC `n:num`) THENL
   [INDUCT_TAC THENL
     [EXISTS_TAC `ring_0 (s:A ring)` THEN
      ASM_SIMP_TAC[ring_pow; ring_of_num; RING_0; RING_MUL_RZERO; RING_SUB;
                   RING_1; RING_ADD_RZERO] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
      FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add s (ring_mul s x y) (ring_1 s):A` THEN
      ASM_SIMP_TAC[ring_pow; ring_of_num; RING_ADD; RING_MUL; RING_1] THEN
      CONJ_TAC THENL
       [MP_TAC lemma1 THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`s:A ring`; `r:B ring`; `psi:A->B`]
          RING_HOMOMORPHISM_ADD) THEN
        MP_TAC(ISPECL [`s:A ring`; `r:B ring`; `psi:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        MP_TAC(ISPECL [`s:A ring`; `r:B ring`; `psi:A->B`]
          RING_HOMOMORPHISM_1) THEN
        ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_1; RING_MUL_LID; RING_OF_NUM]]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  MP_TAC lemma2 THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN SUBST_ALL_TAC] THEN
  UNDISCH_TAC `(psi:A->B) (ring_0 s) = ring_of_num r n` THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  UNDISCH_TAC `ring_char (r:B ring) = 0` THEN
  REWRITE_TAC[RING_CHAR_EQ_0] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The sum of a character g of the classes prime to M, over the classes      *)
(* congruent to 1 modulo M / q, when g l psi (e l) = 1 at almost all primes  *)
(* l and the values e l of the Dirichlet character chi are not all 1 on      *)
(* these classes.                                                            *)
(* ------------------------------------------------------------------------- *)

let DIAMOND_CHARACTER_SUM_ZERO = prove
 (`!(om:C ring) (s:A ring) (M:num) (chi:num->complex) (ps:num->bool)
    (q:num) (toC:A->complex) (psi:A->C) (e:num->A) (g:num->C).
        ~(M = 0) /\ dirichlet_character M chi /\ FINITE ps /\
        field om /\ ring_char om = 0 /\
        ring_homomorphism (s,complex_ring) toC /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
               ==> x = y) /\
        ring_homomorphism (s,om) psi /\ (!n. e n IN ring_carrier s) /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN ps) ==> toC (e l) = chi l) /\
        q divides M /\
        (?d. coprime(d,M) /\ (d == 1) (mod (M DIV q)) /\
             ~(chi d = Cx(&1))) /\
        (!c. g c IN ring_carrier om) /\
        (!c c'. (c == c') (mod M) ==> g c = g c') /\
        (!c c'. coprime(c,M) /\ coprime(c',M)
                ==> ring_mul om (g c) (g c') = g (c * c')) /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
             ==> ring_mul om (g l) (psi (e l)) = ring_1 om)
        ==> ring_sum om
              {d | d < M /\ coprime(d,M) /\ (d == 1) (mod (M DIV q))} g =
            ring_0 om`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:num`; `d:num`; `ps:num->bool`] MLRPC_PRIME_IN_CLASS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `coprime(l0:num,M)` ASSUME_TAC THENL
   [UNDISCH_TAC `(l0 == d) (mod M)` THEN UNDISCH_TAC `coprime(d:num,M)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l0 divides M)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `(M DIV q) divides M` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN EXISTS_TAC `q:num` THEN
    UNDISCH_TAC `q divides M` THEN REWRITE_TAC[DIVIDES_DIV_MULT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(toC:A->complex) (e (l0:num)) = chi (d:num)`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `(chi:num->complex) l0` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain (s:A ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A ring`; `complex_ring`; `toC:A->complex`]
      INTEGRAL_DOMAIN_MONOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[ring_monomorphism; INTEGRAL_DOMAIN_COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A ring`; `complex_ring`; `toC:A->complex`]
    RING_HOMOMORPHISM_POW) THEN
  MP_TAC(ISPECL [`s:A ring`; `complex_ring`; `toC:A->complex`]
    RING_HOMOMORPHISM_1) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW] THEN
  DISCH_TAC THEN DISCH_THEN(LABEL_TAC "tpow") THEN
  SUBGOAL_THEN `~((psi:A->C) (e (l0:num)) = ring_1 om)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_ROOT_OF_UNITY_NE_1 THEN
    MAP_EVERY EXISTS_TAC [`s:A ring`; `phi M`] THEN
    ASM_REWRITE_TAC[PHI_EQ_0] THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_POW; RING_1] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_ROOT THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(l0 == d) (mod M)` THEN UNDISCH_TAC `coprime(d:num,M)` THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN(MP_TAC o AP_TERM `toC:A->complex`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((g:num->C) l0 = ring_1 om)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(psi:A->C) (e (l0:num)) IN ring_carrier om`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `s:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l0:num` o check (fun th ->
      can (find_term ((=) `psi:A->C`)) (concl th) &&
      can (find_term ((=) `g:num->C`)) (concl th))) THEN
    ASM_SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC RING_SUM_TRANSLATION_EQ_0 THEN
  MAP_EVERY EXISTS_TAC [`\d:num. (l0 * d) MOD M`; `(g:num->C) l0`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d < M}` THEN
    REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
    X_GEN_TAC `x:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[MOD_LT_EQ; COPRIME_LMOD; COPRIME_LMUL] THEN
    MP_TAC(SPECL [`l0 * x:num`; `M:num`] CONG_MOD) THEN
    UNDISCH_TAC `(x == 1) (mod (M DIV q))` THEN
    UNDISCH_TAC `(d == 1) (mod (M DIV q))` THEN
    UNDISCH_TAC `(l0 == d) (mod M)` THEN
    UNDISCH_TAC `(M DIV q) divides M` THEN
    SPEC_TAC(`(l0 * x) MOD M`,`y:num`) THEN
    SPEC_TAC(`M DIV q`,`m:num`) THEN
    CONV_TAC NUMBER_RULE;
    MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN
    REWRITE_TAC[GSYM CONG] THEN STRIP_TAC THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `M:num` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONG_MULT_LCANCEL THEN EXISTS_TAC `l0:num` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:num` THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `(g:num->C) (l0 * x)` THEN CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[CONG_MOD];
      CONV_TAC SYM_CONV THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The point: g = lam o <.> (MG_DIAMOND_POINT).                              *)
(* ------------------------------------------------------------------------- *)

let JONE_POINT_DIAMOND_SUM_ZERO = prove
 (`!(k:B ring) (h:real->B) (om:C ring) (s:A ring) (M:num)
    (chi:num->complex) (lp:num) (ps:num->bool) (q:num) (toC:A->complex)
    (psi:A->C) (e:num->A) lam.
        field k /\ ring_homomorphism (rational_field,k) h /\ ~(M = 0) /\
        dirichlet_character M chi /\ prime lp /\ FINITE ps /\
        field om /\ ring_char om = 0 /\
        ring_homomorphism (s,complex_ring) toC /\
        (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
               ==> x = y) /\
        ring_homomorphism (s,om) psi /\ (!n. e n IN ring_carrier s) /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN ps) ==> toC (e l) = chi l) /\
        q divides M /\
        (?d. coprime(d,M) /\ (d == 1) (mod (M DIV q)) /\
             ~(chi d = Cx(&1))) /\
        ring_homomorphism
         (rational_hecke_algebra_one (jone k h M) lp
           (hecke_module_one_bar k h M),om) lam /\
        (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
             ==> ring_mul om
                  (lam (rational_diamond_one (jone k h M) lp
                         (hecke_module_one_bar k h M) l))
                  (psi (e l)) = ring_1 om)
        ==> lam (ring_sum
                  (rational_hecke_algebra_one (jone k h M) lp
                    (hecke_module_one_bar k h M))
                  {d | d < M /\ coprime(d,M) /\ (d == 1) (mod (M DIV q))}
                  (rational_diamond_one (jone k h M) lp
                    (hecke_module_one_bar k h M))) =
            ring_0 om`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "ex" (el 14 (CONJUNCTS th))) THEN
  FIRST_ASSUM(fun th ->
    let sth = MATCH_MP RING_HOMOMORPHISM_SUM (check (fun th ->
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "rational_hecke_algebra_one")) (concl th))
      th) in
    W(MP_TAC o PART_MATCH (lhand o rand) sth o lhand o snd)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d:num | d < M}` THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN SET_TAC[];
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA THEN
      ASM_SIMP_TAC[MODULE_HECKE_MODULE_ONE_BAR]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC DIAMOND_CHARACTER_SUM_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`s:A ring`; `chi:num->complex`; `ps:num->bool`; `toC:A->complex`;
    `psi:A->C`; `e:num->A`] THEN
  ASM_REWRITE_TAC[o_THM] THEN
  MP_TAC(INST [`lp:num`,`p:num`; `om:C ring`,`fK:C ring`]
    (SPEC_ALL MG_DIAMOND_POINT)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface is restored.                                                *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_jone_diamond_sum_saved_interface;;
type_invention_error := mg_jone_diamond_sum_saved_tie;;
