(* ========================================================================= *)
(* Adelic additive characters.                                               *)
(*                                                                           *)
(* adelic_additive_character k psi: psi is a continuous function from the    *)
(* adele ring of the number field k to the complex numbers that turns        *)
(* addition into multiplication, sends 0 to 1 and is trivial on the          *)
(* principal adeles (without its conjunct psi <> 1; nontriviality is an      *)
(* explicit hypothesis where it is used).                                    *)
(*                                                                           *)
(* ADELIC_ADDITIVE_CHARACTER_NORM (here without psi <> 1): psi has values of *)
(* norm 1 on the adele ring. On the way ADELIC_ADDITIVE_CHARACTER_BOUNDED:   *)
(* psi is bounded, by the compact cover ADELE_RING_COMPACT_COVER of          *)
(* FLT/adele_ring.ml and continuity.                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 14 theorems of this file are kept.   *)

needs "FLT/adele_ring.ml";;
needs "Library/rational_field.ml";;
needs "FLT/adelictrace.ml";;

(* ------------------------------------------------------------------------- *)
(* Adelic additive characters.                                               *)
(* ------------------------------------------------------------------------- *)

let adelic_additive_character = new_definition
 `adelic_additive_character (k:A ring) psi <=>
        (!x y. x IN ring_carrier(adele_ring k) /\
               y IN ring_carrier(adele_ring k)
               ==> psi(ring_add (adele_ring k) x y) = psi x * psi y) /\
        psi(ring_0(adele_ring k)) = Cx(&1) /\
        (!a. a IN ring_carrier k ==> psi(adele_map k a) = Cx(&1)) /\
        continuous_map (adele_topology k,euclidean) psi`;;

(* ------------------------------------------------------------------------- *)
(* An adelic additive character is bounded and has values of norm 1.         *)
(* ------------------------------------------------------------------------- *)

let ADELIC_ADDITIVE_CHARACTER_BOUNDED = prove
 (`!(k:A ring) psi.
        number_field k /\ adelic_additive_character k psi
        ==> ?M:real. !x. x IN ring_carrier(adele_ring k) ==> norm(psi x) <= M`,
  let lemma = prove
   (`!(R:B ring) (tp:B topology) (D:A->bool) (h:A->B) (f:B->complex).
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_add R x y) = f x * f y) /\
          (!a. a IN D ==> h a IN ring_carrier R /\ f(h a) = Cx(&1)) /\
          continuous_map (tp,euclidean) f /\
          (?c. compact_in tp c /\
               !x. x IN ring_carrier R
                   ==> ?a. a IN D /\ ring_sub R x (h a) IN c)
          ==> ?M. !x. x IN ring_carrier R ==> norm(f x) <= M`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`tp:B topology`; `euclidean:complex topology`;
                   `f:B->complex`; `c:B->bool`] IMAGE_COMPACT_IN) THEN
    ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEAN] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `b:real` THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?a:A. a IN D /\ ring_sub R x ((h:A->B) a) IN c`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`(h:A->B) a`; `ring_sub R x ((h:A->B) a)`]) THEN
    ASM_SIMP_TAC[RING_SUB; COMPLEX_MUL_LID;
                 RING_RULE `ring_add (r:B ring) y (ring_sub r x y) = x`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_additive_character] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier k ==> adele_map k a IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 RING_MONOMORPHISM_ADELE_MAP];
    ALL_TAC] THEN
  MATCH_MP_TAC lemma THEN
  MAP_EVERY EXISTS_TAC
   [`adele_topology(k:A ring)`; `ring_carrier(k:A ring)`;
    `adele_map(k:A ring)`] THEN
  ASM_SIMP_TAC[ADELE_RING_COMPACT_COVER]);;

let ADELIC_ADDITIVE_CHARACTER_NORM = prove
 (`!(k:A ring) psi x.
        number_field k /\ adelic_additive_character k psi /\
        x IN ring_carrier(adele_ring k)
        ==> norm(psi x) = &1`,
  let lemma_pow = prove
   (`!(R:B ring) (f:B->complex) x.
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_add R x y) = f x * f y) /\
          f(ring_0 R) = Cx(&1) /\ x IN ring_carrier R
          ==> !n. f(ring_mul R (ring_of_num R n) x) = f x pow n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ring_of_num; RING_MUL_LZERO; complex_pow; RING_ADD_RDISTRIB;
                 RING_OF_NUM; RING_1; RING_MUL_LID; RING_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_SYM]) in
  let lemma_le1 = prove
   (`!(R:B ring) (f:B->complex) M.
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_add R x y) = f x * f y) /\
          f(ring_0 R) = Cx(&1) /\
          (!x. x IN ring_carrier R ==> norm(f x) <= M)
          ==> !x. x IN ring_carrier R ==> norm(f x) <= &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`norm((f:B->complex) x)`; `M:real`] REAL_ARCH_POW) THEN
    ASM_REWRITE_TAC[NOT_EXISTS_THM; REAL_NOT_LT] THEN X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`R:B ring`; `f:B->complex`; `x:B`] lemma_pow) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul R (ring_of_num R n) (x:B)`) THEN
    ASM_SIMP_TAC[RING_MUL; RING_OF_NUM; COMPLEX_NORM_POW]) in
  let lemma_real = prove
   (`!(a:real) (b:real).
          &0 <= a /\ a <= &1 /\ b <= &1 /\ a * b = &1 ==> a = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`a:real`; `b:real`; `&1:real`] REAL_LE_LMUL) THEN
    ASM_REAL_ARITH_TAC) in
  let lemma_norm = prove
   (`!(R:B ring) (f:B->complex) M x.
          (!x y. x IN ring_carrier R /\ y IN ring_carrier R
                 ==> f(ring_add R x y) = f x * f y) /\
          f(ring_0 R) = Cx(&1) /\
          (!x. x IN ring_carrier R ==> norm(f x) <= M) /\
          x IN ring_carrier R
          ==> norm(f x) = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `f:B->complex`; `M:real`] lemma_le1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC lemma_real THEN
    EXISTS_TAC `norm((f:B->complex)(ring_neg R x))` THEN
    ASM_SIMP_TAC[NORM_POS_LE; RING_NEG; GSYM COMPLEX_NORM_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:B`; `ring_neg R (x:B)`]) THEN
    ASM_SIMP_TAC[RING_NEG; RING_ADD_RNEG] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_BOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  MATCH_MP_TAC lemma_norm THEN
  MAP_EVERY EXISTS_TAC [`adele_ring(k:A ring)`; `M:real`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[adelic_additive_character]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ADIC_COMPLETION_LEVEL_ZERO_ANNIHILATOR (any Dedekind domain r and nonzero *)
(* prime P, psi any map into the complex numbers, no additive-character      *)
(* hypothesis): if psi                                                       *)
(* is 1 on the completed integers O of the P-adic completion and psi x <> 1  *)
(* for some x with x = 0 or valuation >= -1, then the set of y in the        *)
(* completed fraction field with psi(z * y) = 1 for all z in O is O.         *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_LEVEL_ZERO_ANNIHILATOR = prove
 (`!r (P:A->bool) (psi:((num->A->bool)#(num->A->bool)->bool)->complex).
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     (!z. z IN IMAGE (ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a})
                     (ring_carrier(adic_completion_ring r P))
          ==> psi z = Cx(&1)) /\
     (?x. x IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
          (x = ring_0(fraction_ring(adic_completion_ring r P)) \/
           --(&1) <=
           dedekind_valuation
            (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
            (ring_fractionate (adic_completion_ring r P)
              {a | ring_regular (adic_completion_ring r P) a})
            (ideal_generated (adic_completion_ring r P)
              (IMAGE (adic_completion_ring_map r P) P)) x) /\
          ~(psi x = Cx(&1)))
     ==> {y | y IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
              !z. z IN IMAGE (ring_fractionate (adic_completion_ring r P)
                               {a | ring_regular (adic_completion_ring r P) a})
                             (ring_carrier(adic_completion_ring r P))
                  ==> psi(ring_mul (fraction_ring(adic_completion_ring r P))
                                   z y) = Cx(&1)} =
         IMAGE (ring_fractionate (adic_completion_ring r P)
                 {a | ring_regular (adic_completion_ring r P) a})
               (ring_carrier(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_MAXIMAL_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_of_fractions
     (adic_completion_ring r P,fraction_ring(adic_completion_ring r P))
     (ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a})`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_OF_FRACTIONS_FRACTION_RING; DVR_IMP_DEDEKIND;
                 DEDEKIND_IMP_INTEGRAL_DOMAIN]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring r (P:A->bool)`;
    `fraction_ring(adic_completion_ring r (P:A->bool))`;
    `ring_fractionate (adic_completion_ring r P)
      {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring r P)
      (IMAGE (adic_completion_ring_map r P) (P:A->bool))`]
   DVR_DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring r (P:A->bool)))`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  ABBREV_TAC `K = fraction_ring(adic_completion_ring r (P:A->bool))` THEN
  ABBREV_TAC `v = dedekind_valuation (adic_completion_ring r P,K)
     (ring_fractionate (adic_completion_ring r P)
       {a | ring_regular (adic_completion_ring r (P:A->bool)) a})
     (ideal_generated (adic_completion_ring r P)
       (IMAGE (adic_completion_ring_map r P) P))` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_ELIM_THM]) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `y:(num->A->bool)#(num->A->bool)->bool` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `y = ring_0 K:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `x:(num->A->bool)#(num->A->bool)->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
        (ASSUME_TAC o REWRITE_RULE[TAUT `p \/ q <=> ~p ==> q`]) ASSUME_TAC)))
            THEN
    SUBGOAL_THEN `~(x = ring_0 K:(num->A->bool)#(num->A->bool)->bool)`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `ring_div K x y:(num->A->bool)#(num->A->bool)->bool`) THEN
    SUBGOAL_THEN `ring_mul K (ring_div K x y) y =
                  x:(num->A->bool)#(num->A->bool)->bool` SUBST1_TAC THENL
     [ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                   FIELD_UNIT; RING_MUL_RID]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_DIV] THEN
    SUBGOAL_THEN `~(ring_div K x y = ring_0
        K:(num->A->bool)#(num->A->bool)->bool)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[ring_div; FIELD_MUL_EQ_0; RING_INV; FIELD_INV_EQ_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`adic_completion_ring r (P:A->bool)`;
         `K:((num->A->bool)#(num->A->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
      `ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
      `x:(num->A->bool)#(num->A->bool)->bool`;
      `y:(num->A->bool)#(num->A->bool)->bool`] DEDEKIND_VALUATION_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(--(&1):int) <= v(x:(num->A->bool)#(num->A->bool)->bool)` THEN
    INT_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC[]
        THEN
    X_GEN_TAC `z:(num->A->bool)#(num->A->bool)->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL] THEN
    ASM_CASES_TAC `z = ring_0 K:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO] THEN
    ASM_CASES_TAC `y = ring_0 K:(num->A->bool)#(num->A->bool)->bool` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL
     [`adic_completion_ring r (P:A->bool)`;
         `K:((num->A->bool)#(num->A->bool)->bool)ring`;
      `ring_fractionate (adic_completion_ring r P)
        {a | ring_regular (adic_completion_ring r (P:A->bool)) a}`;
      `ideal_generated (adic_completion_ring r P)
        (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
      `z:(num->A->bool)#(num->A->bool)->bool`;
      `y:(num->A->bool)#(num->A->bool)->bool`] DEDEKIND_VALUATION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_disj o concl))) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let padic_standard_character = new_definition
 `padic_standard_character (q:A ring) p x =
    let l = @l. prime l /\ ring_of_num q l IN p in
    let r0 = adic_completion_ring (ring_of_integers q) p in
    let s = ring_fractionate r0 {b | ring_regular r0 b} in
    @c. ?a n. c = cexp(--(Cx(&2 * pi) * ii) *
                        Cx(real_of_int a / &l pow n)) /\
              ring_sub (fraction_ring r0) x
               (finite_adele_map (ring_of_integers q,q) I
                 (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n))
                 p) IN IMAGE s (ring_carrier r0)`;;

let rational_adelic_character = new_definition
 `rational_adelic_character (q:A ring) (z,a) =
    cproduct (complex_embeddings q)
             (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(z g)))) *
    cproduct {p | prime_ideal (ring_of_integers q) p /\
                  ~(p = {ring_0(ring_of_integers q)})}
             (\p. padic_standard_character q p (a p))`;;

let standard_adelic_character = new_definition
 `standard_adelic_character (k:A ring) x =
    rational_adelic_character (subfield_generated k {})
     (adelic_trace (subfield_generated k {},k) I x)`;;

let standard_local_character = new_definition
 `standard_local_character (k:A ring) p y =
    standard_adelic_character k
     (ring_0(infinite_adele_ring k),
      RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0(ring_of_integers k)})}
       (\P. if P = p then y
            else ring_0(fraction_ring
                    (adic_completion_ring (ring_of_integers k) P))))`;;


let RATIONAL_ADELIC_CHARACTER_PRINCIPAL =
  let ARCH = prove
   (`!(q:A ring) (g:A->complex) m d.
    number_field q /\ ring_homomorphism(q,complex_ring) g /\ ~(d = 0)
    ==> g(ring_div q (ring_of_int q m) (ring_of_num q d)) =
        Cx(real_of_int m / &d)`,
    (REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC
        THEN
      SUBGOAL_THEN `~(ring_of_num q d = ring_0 (q:A ring))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_of_int q m =
                    ring_mul q (ring_div q (ring_of_int q m) (ring_of_num q d))
                             (ring_of_num (q:A ring) d)` ASSUME_TAC THENL
       [MATCH_MP_TAC(prove
         (`!q:A ring a b. field q /\ a IN ring_carrier q /\ b IN ring_carrier q
           /\
                          ~(b = ring_0 q) ==> a = ring_mul q (ring_div q a b)
                            b`,
          REPEAT STRIP_TAC THEN FIELD_TAC)) THEN
        ASM_REWRITE_TAC[RING_OF_INT; RING_OF_NUM]; ALL_TAC]) THEN
    (SUBGOAL_THEN `(g:A->complex)(ring_of_int q m) =
                    g(ring_div q (ring_of_int q m) (ring_of_num q d)) * Cx(&d)`
       MP_TAC THENL
       [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
         THEN
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
          RING_DIV; RING_OF_INT; RING_OF_NUM]) THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
          th]) THEN
        REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM]; ALL_TAC]) THEN
    (FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
      th]) THEN
      REWRITE_TAC[COMPLEX_RING_OF_INT; CX_DIV] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC(COMPLEX_FIELD `~(b = Cx(&0)) ==> a = (a * b) / b`) THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ])) in
  let COMPLEX_EMBEDDINGS_SING = prove
   (`!(q:A ring).
    number_field q /\ subfield_generated q {} = q
    ==> ?g0. complex_embeddings q = {g0}`,
    (REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
      EXISTS_TAC `g0:A->complex`) THEN
    (REWRITE_TAC[EXTENSION; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `g:A->complex` THEN
      EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
      DISCH_TAC) THEN
    (UNDISCH_TAC `(g0:A->complex) IN complex_embeddings q` THEN
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings q` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      REPEAT STRIP_TAC) THEN
    (REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN ring_carrier q` THENL [ALL_TAC; ASM_MESON_TAC[]])
        THEN
    (MP_TAC(ISPECL [`g:A->complex`; `g0:A->complex`; `q:A ring`; `complex_ring`;
                     `{}:A->bool`]
                       RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY]) THEN
    (ANTS_TAC THENL
       [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]])) in
  let COPRIME_IN = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\ ~(l1 = 0) /\ coprime(l1,l2) /\
    ring_of_num q l1 IN p /\ ring_of_num q l2 IN p
    ==> F`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let VAL_DIVIDES = prove
   (`!(q:A ring) p l n m.
    number_field q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ ~(m = 0) /\
    &n * dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l) <=
    dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
    ==> l EXP n divides m`,
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
      [REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC]) THEN
    (X_GEN_TAC `m:num` THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
      ASSUME_TAC THENL
      [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC])
        THEN
    (SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0(q:A ring)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
      [ASM_REWRITE_TAC[GSYM RING_OF_NUM_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ring_of_num q k IN ring_carrier(ring_of_integers q:A
      ring)`
      ASSUME_TAC THENL
      [GEN_TAC THEN MP_TAC(ISPECL [`ring_of_integers q:A ring`; `k:num`]
         RING_OF_NUM) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> ~(ring_of_num q k = ring_0(q:A ring))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
      `!k. ~(k = 0)
           ==> (ring_of_num q k IN p <=>
                &0 < dedekind_valuation (ring_of_integers q,q) I p
                       (ring_of_num q k:A))` ASSUME_TAC THENL
      [REPEAT STRIP_TAC THEN
       MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
         `p:A->bool`; `ring_of_num q k:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
       ASM_SIMP_TAC[I_THM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l:A)`
      ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m:A)`
      ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LTE_TRANS THEN
       EXISTS_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                     (ring_of_num q l:A)` THEN
       ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_MUL THEN
       ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_of_num q m IN (p:A->bool)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `l divides m` MP_TAC THENL
      [ASM_MESON_TAC[COPRIME_IN; PRIME_COPRIME_EQ; PRIME_IMP_NZ];
       ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    (REWRITE_TAC[EXP] THEN
     MATCH_MP_TAC(NUMBER_RULE `d divides x ==> (l:num) * d divides l * x`)) THEN
    (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q l:A) <=
                  dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q (l * m1))` THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
       `p:A->bool`; `ring_of_num q l:A`; `ring_of_num q m1:A`]
       DEDEKIND_VALUATION_MUL) THEN
     ASM_SIMP_TAC[RING_OF_NUM; GSYM RING_OF_NUM_MUL] THEN
     REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC)) in
  let PADIC_INTEGRAL_RATIONAL = prove
   (`!(q:A ring) p l c n.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    finite_adele_map (ring_of_integers q,q) I
     (ring_div q (ring_of_int q c) (ring_pow q (ring_of_num q l) n)) p
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> integer(real_of_int c / &l pow n)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPLICATE_TAC 6 DISCH_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ~(m = 0) /\
          &n * dedekind_valuation (ring_of_integers q,q) I p
                 (ring_of_num q l:A) <=
          dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
          ==> integer(&m / &l pow n)` ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `l EXP n divides m` MP_TAC THENL
       [ASM_MESON_TAC[VAL_DIVIDES]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `&(l EXP n * k) / &l pow n = &k`
       (fun th -> REWRITE_TAC[th; INTEGER_CLOSED]) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) ==> (a * k) / a = k`) THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV; RING_POW;
                 RING_OF_INT; RING_OF_NUM] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `c:int` INT_IMAGE)
      THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; int_of_num_th; int_neg_th]
      THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG; INTEGER_NEG] THEN
    REWRITE_TAC[GSYM real_div] THEN
    (ASM_CASES_TAC `m = 0` THENL
      [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; INTEGER_CLOSED]; ALL_TAC]) THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_POW;
                 DEDEKIND_VALUATION_NEG] THEN
    INT_ARITH_TAC) in
  let PRIME_UNIQUE = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\
    prime l1 /\ ring_of_num q l1 IN p /\
    prime l2 /\ ring_of_num q l2 IN p
    ==> l1 = l2`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(l1:num,l2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DISTINCT_PRIME_COPRIME]; ALL_TAC] THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let SC_LEMMA1 = prove
   (`!(q:A ring) x x' y y'.
    field q /\ x IN ring_carrier q /\ x' IN ring_carrier q /\
    y IN ring_carrier q /\ y' IN ring_carrier q /\
    ~(y = ring_0 q) /\ ~(y' = ring_0 q)
    ==> ring_sub q (ring_div q x y) (ring_div q x' y') =
        ring_div q (ring_sub q (ring_mul q x y') (ring_mul q x' y))
                   (ring_mul q y y')`,
    FIELD_TAC) in
  let SC_LEMMA2 = prove
   (`!(r:C ring) x y z.
    x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
    ==> ring_sub r y z = ring_sub r (ring_sub r x z) (ring_sub r x y)`,
    RING_TAC) in
  let SC_LEMMA3 = prove
   (`!(r:B ring) (s:C ring) t y z.
    ring_homomorphism(r,s) t /\ y IN ring_carrier s /\
    z IN ring_carrier s /\
    (?x. x IN ring_carrier s /\
         ring_sub s x y IN IMAGE t (ring_carrier r) /\
         ring_sub s x z IN IMAGE t (ring_carrier r))
    ==> ring_sub s y z IN IMAGE t (ring_carrier r)`,
    (REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)
          (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)))))))) THEN
    EXISTS_TAC `ring_sub r w u:B` THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
      th]) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    (MATCH_MP_TAC SC_LEMMA2 THEN ASM_REWRITE_TAC[])) in
  let PADIC_STANDARD_CHARACTER_EQ = prove
   (`!(q:A ring) p l a n x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    x IN ring_carrier(fraction_ring
            (adic_completion_ring (ring_of_integers q) p)) /\
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
     (finite_adele_map (ring_of_integers q,q) I
       (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x =
        cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int a / &l pow n))`,
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(ring_pow q (ring_of_num q l) k = ring_0 (q:A ring))`
       ASSUME_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC])
                       THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB)) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!X:A. finite_adele_map (ring_of_integers q,q) I X p =
              fraction_field_map (ring_of_integers q,q) I
               (fraction_ring(adic_completion_ring (ring_of_integers q) p))
               (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {a | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   a} o
                adic_completion_ring_map (ring_of_integers q) p) X`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
       [GEN_TAC THEN REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]
         THEN
        ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (REWRITE_TAC[padic_standard_character; LET_DEF; LET_END_DEF] THEN
      ASM_REWRITE_TAC[]) THEN
    SUBGOAL_THEN `(@l'. prime l' /\ ring_of_num q l' IN (p:A->bool)) = l`
       (fun th -> REWRITE_TAC[th]) THENL
    [MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `l':num` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ASM_SMT_TAC[PRIME_UNIQUE];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);
    MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `c:complex` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ALL_TAC;
        DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`a:int`; `n:num`] THEN
        ASM_REWRITE_TAC[]]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `n':num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    (REWRITE_TAC[CEXP_EQ] THEN
      EXISTS_TAC `real_of_int a / &l pow n - real_of_int a' / &l pow n'`) THEN
    (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CX_MUL; CX_SUB] THEN CONV_TAC
      COMPLEX_RING]) THEN
    MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`;
                     `a * &(l EXP n') - a' * &(l EXP n):int`; `n + n':num`]
             PADIC_INTEGRAL_RATIONAL) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
       `ring_div q (ring_of_int q (a * &(l EXP n') - a' * &(l EXP n)))
          (ring_pow q (ring_of_num q l) (n + n')) =
        ring_sub q (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l)
          n))
         (ring_div q (ring_of_int q a') (ring_pow q (ring_of_num q l) n')):A`
       SUBST1_TAC THENL
    [(ASM_SIMP_TAC[SC_LEMMA1; RING_OF_INT; RING_POW; RING_OF_NUM] THEN
      ASM_SIMP_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
                   RING_OF_NUM_EXP; RING_POW_ADD; RING_OF_NUM]);
    ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_POW;
                   RING_OF_NUM] THEN
    MATCH_MP_TAC SC_LEMMA3 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_DIV; RING_OF_INT;
                    RING_POW; RING_OF_NUM]];
    (MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_POW_ADD;
                  GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD
       `~((u:real) = &0) /\ ~(w = &0) ==> (a * w - b * u) / (u * w) = a / u - b
         / w`) THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]]]) in
  let W_POW = prove
   (`!(q:A ring) l n. ring_pow q (ring_of_num q l) n = ring_of_num q (l EXP n)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ring_pow; EXP; RING_OF_NUM_MUL; RING_OF_NUM_1; RING_MUL_SYM;
      RING_OF_NUM]) in
  let LOCAL_AT_L = prove
   (`!(q:A ring) p l b v.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p
    ==> padic_standard_character q p
         (finite_adele_map (ring_of_integers q,q) I
           (ring_div q (ring_of_int q b) (ring_of_num q (l EXP v))) p) =
        cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int b / &l pow v))`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC
        THEN
      SUBGOAL_THEN `ring_homomorphism(q,fraction_ring(adic_completion_ring
        (ring_of_integers q) p))
                      (\c. finite_adele_map (ring_of_integers q,q) I c (p:A->
                        bool))` ASSUME_TAC THENL
       [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`]
          DEDEKIND_ADIC_COMPLETION_FIELD) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `finite_adele_map (ring_of_integers q,q) I
          (ring_div q (ring_of_int q b) (ring_of_num q (l EXP v))) p IN
        ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
          (p:A->bool)))`
       ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN DISCH_THEN
          MATCH_MP_TAC THEN
        SIMP_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (MATCH_MP_TAC PADIC_STANDARD_CHARACTER_EQ THEN
      ASM_REWRITE_TAC[W_POW]) THEN
    (ASM_SIMP_TAC[RING_SUB_REFL] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_0(adic_completion_ring (ring_of_integers q) (p:A->bool))`
        THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0])) in
  let PADIC_INTEGRAL_COPRIME = prove
   (`!(q:A ring) p l m d.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ coprime(l,d)
    ==> finite_adele_map (ring_of_integers q,q) I
         (ring_div q (ring_of_int q m) (ring_of_num q d)) p
        IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                  {b | ring_regular (adic_completion_ring (ring_of_integers q)
                    p)
                         b})
                 (ring_carrier(adic_completion_ring (ring_of_integers q) p))`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `~(l = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ; COPRIME_0; PRIME_1]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_monomorphism(ring_of_integers q,q) (I:A->A)`
       ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> ring_of_num q k IN
      ring_carrier(ring_of_integers q) /\
                      ~(ring_of_num q k = ring_0(ring_of_integers (q:A ring)))`
       ASSUME_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`ring_of_integers q:A ring`; `k:num`] RING_OF_NUM) THEN
          REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED];
          ASM_REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> &0 <= dedekind_valuation (ring_of_integers
      q,q) I p
                                         (ring_of_num q k:A)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`;
                       `ring_of_num q k:A`] DEDEKIND_VALUATION_IMAGE) THEN
        ASM_SIMP_TAC[I_THM; INT_POS]; ALL_TAC]) THEN
    (SUBGOAL_THEN `~(&0 < dedekind_valuation (ring_of_integers q,q) I p
                            (ring_of_num q d:A))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
         bool`;
                       `ring_of_num q d:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
        ASM_SIMP_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_MESON_TAC[COPRIME_IN]; ALL_TAC]) THEN
    (REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV;
        RING_OF_INT;
                   RING_OF_NUM]) THEN
    (DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `m:int` INT_IMAGE)
      THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG]) THENL
    [ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_OF_NUM;
                   DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_NEG] THEN
    (ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[DEDEKIND_VALUATION_DIV; RING_OF_NUM] THEN
      SUBGOAL_THEN `&0 <= dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q k:A)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(&0 < dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q d:A))` THEN
      INT_ARITH_TAC);
    (SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)` ASSUME_TAC
      THENL
       [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC]) THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_OF_NUM] THEN
    (ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_NEG; RING_NEG_EQ_0;
      RING_NEG;
                   RING_OF_NUM] THEN
    (SUBGOAL_THEN `&0 <= dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q k:A)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(&0 < dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q d:A))` THEN
      INT_ARITH_TAC)]) in
  let HOM_IMAGE = prove
   (`!r s (f:A->B) x.
    ring_homomorphism(r,s) f /\ x IN IMAGE f (ring_carrier r)
    ==> x IN ring_carrier s`,
    REWRITE_TAC[ring_homomorphism; SUBSET] THEN MESON_TAC[]) in
  let PRIME_EXISTS = prove
   (`!(q:A ring) p.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)})
    ==> ?l. prime l /\ ring_of_num q l IN p`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
        ALL_TAC]) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[ring_of_integers; SUBRING_GENERATED]) THEN
      ASM_REWRITE_TAC[ring_of_integers]) THEN
    (DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]) THEN
    (MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET] THEN
      MESON_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED])) in
  let PADIC_STANDARD_CHARACTER_INTEGRAL = prove
   (`!(q:A ring) p x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    x IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC))
        THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `&0:int`;
         `0`; rand(lhs w)] PADIC_STANDARD_CHARACTER_EQ)) THEN
    (REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1; COMPLEX_MUL_RZERO; CEXP_0]
      THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; ring_pow; ring_div;
                   RING_INV_1; RING_MUL_LZERO; RING_1; RING_0] THEN
    ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0)
      ths)) THEN
    (FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP HOM_IMAGE (CONJ
        (find (can (MATCH_MP RING_HOMOMORPHISM_FRACTIONATE o K th) o concl)
          [th]) th)))
       ORELSE ALL_TAC) THEN
    ASM_SMT_TAC[HOM_IMAGE; RING_SUB_RZERO]) in
  let PRIME_OVER = prove
   (`!(q:A ring) l.
    number_field q /\ subfield_generated q {} = q /\ prime l
    ==> ?p0. prime_ideal (ring_of_integers q) p0 /\
             ~(p0 = {ring_0(ring_of_integers q)}) /\ ring_of_num q l IN p0 /\
             !p. prime_ideal (ring_of_integers q) p /\
                 ~(p = {ring_0(ring_of_integers q)}) /\ ring_of_num q l IN p
                 ==> p = p0`,
    (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `!P. prime_ideal (ring_of_integers q) P /\ ~(P = {ring_0(ring_of_integers
         (q:A ring))}) <=>
            ?p. prime p /\ P = ideal_generated (ring_of_integers q) {ring_of_num
              q p}`
       ASSUME_TAC THENL
       [X_GEN_TAC `P:A->bool` THEN
        MP_TAC(ISPECL [`q:A ring`; `P:A->bool`]
          RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
        ANTS_TAC THENL [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]
          THEN MESON_TAC[];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!p. ring_of_num (q:A ring) p IN ideal_generated (ring_of_integers q)
         {ring_of_num q p}`
       ASSUME_TAC THENL
       [GEN_TAC THEN REWRITE_TAC[ring_of_integers] THEN MATCH_MP_TAC
         IDEAL_GENERATED_INC THEN
        REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET] THEN
        W(fun (_,w) -> MP_TAC(ISPECL [rand(rand w); `p:num`] RING_OF_NUM)) THEN
        REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED];
        ALL_TAC]) THEN
    (EXISTS_TAC `ideal_generated (ring_of_integers q) {ring_of_num (q:A ring)
      l}` THEN
      REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[];
        ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `?l'. prime l' /\ P = ideal_generated (ring_of_integers q) {ring_of_num
         (q:A ring) l'}`
       STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`q:A ring`; `P:A->bool`; `l':num`; `l:num`] PRIME_UNIQUE)
        THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST_ALL_TAC THEN
        ASM_REWRITE_TAC[]])) in
  let PRIME_POWER = prove
   (`!(q:A ring) b l v.
    number_field q /\ subfield_generated q {} = q /\ prime l
    ==> rational_adelic_character q
         (adele_map q (ring_div q (ring_of_int q b) (ring_of_num q (l EXP v))))
           =
        Cx(&1)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `q:A ring` COMPLEX_EMBEDDINGS_SING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
      SUBGOAL_THEN `ring_homomorphism(q,complex_ring) (g0:A->complex)`
       ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `g0:A->complex` o REWRITE_RULE[EXTENSION])
         THEN
        REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_SING;
                    NOT_IN_EMPTY] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(l EXP v = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[EXP_EQ_0; PRIME_0]; ALL_TAC]) THEN
    (REWRITE_TAC[adele_map; rational_adelic_character; infinite_adele_map] THEN
      ASM_REWRITE_TAC[CPRODUCT_SING; RESTRICTION; IN_SING; NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[ARCH; RE_CX]) THEN
    (MP_TAC(ISPECL [`q:A ring`; `l:num`] PRIME_OVER) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `p0:A->bool` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
       `cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character q p
                (finite_adele_map (ring_of_integers q,q) I
                  (ring_div (q:A ring) (ring_of_int q b) (ring_of_num q (l EXP
                    v))) p)) =
        cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int b / &l pow v))`
       SUBST1_TAC THENL
    [(MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `cproduct {p0:A->bool}
          (\p. padic_standard_character q p
                (finite_adele_map (ring_of_integers q,q) I
                  (ring_div (q:A ring) (ring_of_int q b) (ring_of_num q (l EXP
                    v))) p))` THEN
      CONJ_TAC) THENL
    [(REWRITE_TAC[cproduct] THEN
      MATCH_MP_TAC(MATCH_MP ITERATE_SUPERSET MONOIDAL_COMPLEX_MUL) THEN
      REWRITE_TAC[NEUTRAL_COMPLEX_MUL; SING_SUBSET; EMPTY_SUBSET; IN_ELIM_THM;
                  IN_SING; NOT_IN_EMPTY] THEN
        BETA_TAC THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      MATCH_MP_TAC PADIC_STANDARD_CHARACTER_INTEGRAL THEN ASM_REWRITE_TAC[])
        THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l':num` STRIP_ASSUME_TAC)
        THEN
      MATCH_MP_TAC PADIC_INTEGRAL_COPRIME THEN
      EXISTS_TAC `l':num` THEN ASM_REWRITE_TAC[]) THEN
    (SUBGOAL_THEN `~(l':num = l)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
    ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME; COPRIME_REXP];
    (REWRITE_TAC[CPRODUCT_SING] THEN BETA_TAC THEN
      MATCH_MP_TAC LOCAL_AT_L THEN ASM_REWRITE_TAC[])];
    (REWRITE_TAC[GSYM REAL_OF_NUM_POW; GSYM CEXP_ADD] THEN
      MATCH_MP_TAC(MESON[CEXP_0] `!z. z = Cx(&0) ==> cexp z = Cx(&1)`) THEN
      CONV_TAC COMPLEX_RING)]) in
  let M_FIELD = prove
   (`!q:A ring a b u v. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
    u IN ring_carrier q /\ v IN ring_carrier q /\ ~(u = ring_0 q) /\ ~(v =
      ring_0 q)
    ==> ring_div q (ring_add q (ring_mul q a v) (ring_mul q b u)) (ring_mul q u
      v) =
        ring_add q (ring_div q a u) (ring_div q b v)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let M_IMADD = prove
   (`!r s (f:A->B) u v. ring_homomorphism(r,s) f /\ u IN IMAGE f (ring_carrier
     r) /\
    v IN IMAGE f (ring_carrier r) ==> ring_add s u v IN IMAGE f (ring_carrier
      r)`,
    REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_add r (x:A) x'` THEN ASM_SIMP_TAC[RING_ADD] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th])) in
  let M_REAL = prove
   (`!a b u v. ~(u = &0) /\ ~(v = &0) ==> (a * v + b * u) / (u * v) = a / u + b
     / v`,
    CONV_TAC REAL_FIELD) in
  let M_SUB4 = prove
   (`!r:A ring a b c d. a IN ring_carrier r /\ b IN ring_carrier r /\
    c IN ring_carrier r /\ d IN ring_carrier r
    ==> ring_sub r (ring_add r a b) (ring_add r c d) =
        ring_add r (ring_sub r a c) (ring_sub r b d)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let F1_L1 = prove
   (`!(q:A ring) a b x. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
    x IN ring_carrier q /\ ~(b = ring_0 q) /\ ring_mul q b x = a
    ==> x = ring_div q a b`,
    FIELD_TAC) in
  let F1_L2 = prove
   (`!(q:A ring) a b x. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
    x IN ring_carrier q /\ ~(b = ring_0 q) /\ ring_mul q (ring_neg q b) x = a
    ==> x = ring_div q (ring_neg q a) b`,
    FIELD_TAC) in
  let RATIONAL_FRACTION = prove
   (`!(q:A ring) x.
    number_field q /\ subfield_generated q {} = q /\ x IN ring_carrier q
    ==> ?m d. ~(d = 0) /\ x = ring_div q (ring_of_int q m) (ring_of_num q d)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!m n. ~(ring_of_int q n = ring_0 q) /\
                          ring_mul q (ring_of_int q n) x = ring_of_int q m
                          ==> ?m' d. ~(d = 0) /\
                                     (x:A) = ring_div q (ring_of_int q m')
                                       (ring_of_num q d)`
       ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN
        DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `n:int`
          INT_IMAGE) THEN
        REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
        ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM] THEN STRIP_TAC THENL
        [MAP_EVERY EXISTS_TAC [`m:int`; `k:num`] THEN ASM_REWRITE_TAC[] THEN
         MATCH_MP_TAC F1_L1 THEN ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM];
         MAP_EVERY EXISTS_TAC [`--m:int`; `k:num`] THEN
           ASM_REWRITE_TAC[RING_OF_INT_NEG] THEN
         MATCH_MP_TAC F1_L2 THEN ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM]];
        ALL_TAC]) THEN
    (FIRST_ASSUM(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [field_of_fractions]) THEN
                    ASM_REWRITE_TAC[]) THEN
    (MP_TAC(ISPEC `q:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
    (REWRITE_TAC[IN_ELIM_THM; IN_UNIV; I_THM] THEN
      SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0 (q:A ring)` SUBST1_TAC
        THENL
       [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `n1:int` SUBST_ALL_TAC o check (is_exists o
        concl)) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `n2:int` SUBST_ALL_TAC o check (is_exists o
        concl)) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      MAP_EVERY EXISTS_TAC [`n2:int`; `n1:int`] THEN ASM_REWRITE_TAC[])) in
  let W_FAC = prove
   (`!l d. 2 <= l /\ ~(d = 0) ==> ?v e. d = l EXP v * e /\ ~(l divides e)`,
    GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      STRIP_TAC THEN
    ASM_CASES_TAC `l divides d` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
       THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC
        THENL
       [ONCE_REWRITE_TAC[ARITH_RULE `c < l * c <=> 1 * c < l * c`] THEN
        ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `e:num`
          STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`SUC v`; `e:num`] THEN ASM_REWRITE_TAC[EXP;
          MULT_ASSOC]];
      MAP_EVERY EXISTS_TAC [`0`; `d:num`] THEN ASM_REWRITE_TAC[EXP;
        MULT_CLAUSES]]) in
  let W_FIELD = prove
   (`!(q:A ring) mm ll ee ss tt.
    field q /\ mm IN ring_carrier q /\ ll IN ring_carrier q /\ ee IN
      ring_carrier q /\
    ss IN ring_carrier q /\ tt IN ring_carrier q /\ ~(ll = ring_0 q) /\ ~(ee =
      ring_0 q) /\
    ring_mul q ee ss = ring_add q (ring_mul q ll tt) (ring_1 q)
    ==> ring_sub q (ring_div q mm (ring_mul q ll ee)) (ring_div q (ring_mul q mm
      ss) ll) =
        ring_div q (ring_neg q (ring_mul q mm tt)) ee`,
    FIELD_TAC) in
  let WITNESS = prove
   (`!(q:A ring) p l x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ x IN ring_carrier q
    ==> ?a n. ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q)
      p))
               (finite_adele_map (ring_of_integers q,q) I x p)
               (finite_adele_map (ring_of_integers q,q) I
                 (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n))
                   p)
              IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
                q) p)
                   {b | ring_regular (adic_completion_ring (ring_of_integers q)
                     p) b})
                  (ring_carrier(adic_completion_ring (ring_of_integers q) p))`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_homomorphism(q,fraction_ring(adic_completion_ring
      (ring_of_integers q) p))
                      (\c. finite_adele_map (ring_of_integers q,q) I c (p:A->
                        bool))` ASSUME_TAC THENL
       [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`]
          DEDEKIND_ADIC_COMPLETION_FIELD) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`q:A ring`; `x:A`] RATIONAL_FRACTION) THEN ASM_REWRITE_TAC[]
      THEN
      DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
        ASSUME_TAC SUBST_ALL_TAC)))) THEN
    (MP_TAC(SPECL [`l:num`; `d:num`] W_FAC) THEN ASM_SIMP_TAC[PRIME_GE_2] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2
        SUBST_ALL_TAC ASSUME_TAC)))) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      SUBGOAL_THEN `coprime(l,e) /\ coprime(e,l EXP v)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_REXP; COPRIME_SYM]; ALL_TAC])
         THEN
    (MP_TAC(SPECL [`e:num`; `l EXP v`] BEZOUT_ADD_STRONG) THEN ASM_REWRITE_TAC[]
      THEN
      DISCH_THEN(X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN
        `t:num`
        STRIP_ASSUME_TAC)))) THEN
    (SUBGOAL_THEN `g = 1` SUBST_ALL_TAC THENL [ASM_MESON_TAC[coprime]; ALL_TAC])
      THEN
    (MAP_EVERY EXISTS_TAC [`m * &s:int`; `v:num`] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(BETA_RULE(MATCH_MP
        RING_HOMOMORPHISM_SUB th));
                                         RING_DIV; RING_OF_INT; RING_OF_NUM;
                                           RING_POW])) THEN
    (SUBGOAL_THEN `ring_sub q (ring_div q (ring_of_int q m) (ring_of_num q (l
      EXP v * e)))
                      (ring_div q (ring_of_int q (m * &s)) (ring_pow q
                        (ring_of_num q l) v)) =
                    ring_div q (ring_of_int q (--(m * &t))) (ring_of_num (q:A
                      ring) e)` SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_NUM_MUL; W_POW; RING_OF_INT_MUL; RING_OF_INT_NEG;
                    RING_OF_INT_OF_NUM] THEN
        MATCH_MP_TAC W_FIELD THEN ASM_SIMP_TAC[RING_OF_NUM; RING_OF_INT] THEN
        UNDISCH_TAC `e * s = l EXP v * t + 1` THEN
        DISCH_THEN(MP_TAC o AP_TERM `ring_of_num (q:A ring)`) THEN
        REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_ADD; RING_OF_NUM_1];
        MATCH_MP_TAC PADIC_INTEGRAL_COPRIME THEN EXISTS_TAC `l:num` THEN
        ASM_REWRITE_TAC[]])) in
  let ispec_named l th =
  let vs = fst(strip_forall(concl th)) in
  ISPECL (map (fun v -> try assoc (fst(dest_var v)) l with Failure _ -> v) vs)
    th in
  let LOCAL_MUL = prove
   (`!(q:A ring) p x y. number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
    x IN ring_carrier q /\ y IN ring_carrier q
    ==> padic_standard_character q p (finite_adele_map (ring_of_integers q,q) I
      (ring_add q x y) p) =
        padic_standard_character q p (finite_adele_map (ring_of_integers q,q) I
          x p) *
        padic_standard_character q p (finite_adele_map (ring_of_integers q,q) I
          y p)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_homomorphism(q,fraction_ring(adic_completion_ring
      (ring_of_integers q) p))
                      (\c. finite_adele_map (ring_of_integers q,q) I c (p:A->
                        bool))` ASSUME_TAC THENL
       [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`]
          DEDEKIND_ADIC_COMPLETION_FIELD) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!c. c IN ring_carrier q ==> finite_adele_map
      (ring_of_integers q,q) I c (p:A->bool) IN
                      ring_carrier(fraction_ring(adic_completion_ring
                        (ring_of_integers q) p))` ASSUME_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o BETA_RULE o MATCH_MP(REWRITE_RULE[IMP_CONJ]
         RING_HOMOMORPHISM_IN_CARRIER));
        ALL_TAC]) THEN
    (MP_TAC(ispec_named ["q",`q:A ring`; "p",`p:A->bool`; "l",`l:num`; "x",
      `x:A`] WITNESS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_TAC
        `n1:num`)) THEN
      MP_TAC(ispec_named ["q",`q:A ring`; "p",`p:A->bool`; "l",`l:num`; "x",
        `y:A`] WITNESS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a2:int` (X_CHOOSE_TAC
        `n2:num`))) THEN
    (SUBGOAL_THEN `!z a n. z IN ring_carrier q /\
         ring_sub (fraction_ring (adic_completion_ring (ring_of_integers q) p))
          (finite_adele_map (ring_of_integers q,q) I z p)
          (finite_adele_map (ring_of_integers q,q) I
            (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
              IN
         IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   b})
               (ring_carrier (adic_completion_ring (ring_of_integers (q:A ring))
                 p))
         ==> padic_standard_character q p (finite_adele_map (ring_of_integers q,
           q) I z p) =
             cexp (--(Cx (&2 * pi) * ii) * Cx (real_of_int a / &l pow n))`
               (LABEL_TAC "loc") THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_STANDARD_CHARACTER_EQ THEN
         ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    (USE_THEN "loc" (fun th -> MP_TAC(SPECL [`x:A`; `a1:int`; `n1:num`] th))
      THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "loc" (fun th -> MP_TAC(SPECL [`y:A`; `a2:int`; `n2:num`] th))
        THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    (USE_THEN "loc" (fun th -> MP_TAC(SPECL [`ring_add q x (y:A)`; `(a1:int) *
      &l pow n2 + a2 * &l pow n1`;
                                              `n1 + n2:num`] th)) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC]) THENL
    [(CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_div q (ring_of_int q ((a1:int) * &l pow n2 + a2 * &l pow
      n1))
                      (ring_pow q (ring_of_num q l) (n1 + n2)) =
                    ring_add q (ring_div q (ring_of_int q a1) (ring_pow q
                      (ring_of_num q l) n1))
                      (ring_div q (ring_of_int q a2) (ring_pow q (ring_of_num
                        (q:A ring) l) n2))`
       SUBST1_TAC THENL
       [REWRITE_TAC[W_POW; INT_OF_NUM_POW; RING_OF_INT_ADD; RING_OF_INT_MUL;
                    RING_OF_INT_OF_NUM; EXP_ADD; RING_OF_NUM_MUL] THEN
        MATCH_MP_TAC M_FIELD THEN ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM;
          EXP_EQ_0; PRIME_IMP_NZ];
        ALL_TAC]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD
      th);
                                         RING_DIV; RING_OF_INT; RING_OF_NUM;
                                           RING_POW]) THEN
    (SUBGOAL_THEN `!a n. finite_adele_map (ring_of_integers q,q) I
          (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) (p:A->
            bool) IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers q)
            p))` ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM; RING_POW]; ALL_TAC]
          THEN
      SUBGOAL_THEN `finite_adele_map (ring_of_integers q,q) I x (p:A->bool) IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers q)
            p)) /\
          finite_adele_map (ring_of_integers q,q) I y p IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers q)
            p))` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[M_SUB4] THEN
    (MATCH_MP_TAC M_IMADD THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
        RING_MULTSYS_REGULAR]);
    (REWRITE_TAC[GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th;
        REAL_POW_ADD] THEN MATCH_MP_TAC M_REAL THEN
      ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; PRIME_IMP_NZ])]) in
  let SUPPORT_LEMMA = prove
   (`!(q:A ring) x.
    number_field q /\ subfield_generated q {} = q /\
    x IN ring_carrier q
    ==> FINITE {p | prime_ideal (ring_of_integers q) p /\
                    ~(p = {ring_0(ring_of_integers q)}) /\
                    ~(padic_standard_character q p
                       (finite_adele_map (ring_of_integers q,q) I x p) =
                      Cx(&1))}`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN
       `!P. prime_ideal (ring_of_integers q) P /\
            ~(P = {ring_0(ring_of_integers q)}) /\
            (x = ring_0 q \/
             &0 <= dedekind_valuation (ring_of_integers q,q) (I:A->A) P x)
            ==> padic_standard_character q P
                  (finite_adele_map (ring_of_integers q,q) I x P) = Cx(&1)`
       ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MATCH_MP_TAC PADIC_STANDARD_CHARACTER_INTEGRAL THEN
        ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_0];
        ALL_TAC]) THEN
    (MATCH_MP_TAC FINITE_SUBSET THEN ASM_CASES_TAC `x = ring_0 q:A` THENL
       [EXISTS_TAC `{}:(A->bool)->bool`;
        EXISTS_TAC
         `{P | prime_ideal (ring_of_integers q) P /\
               ~(P = {ring_0(ring_of_integers q)}) /\
               ~(dedekind_valuation (ring_of_integers q,q) (I:A->A) P x = &0)}`]
                 THEN
      ASM_SIMP_TAC[FINITE_EMPTY; DEDEKIND_VALUATION_FINITE] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[INT_LE_REFL])) in
  let CHAR_ADD = prove
   (`!(q:A ring) x y.
    number_field q /\ subfield_generated q {} = q /\
    x IN ring_carrier q /\ y IN ring_carrier q
    ==> rational_adelic_character q (adele_map q (ring_add q x y)) =
        rational_adelic_character q (adele_map q x) *
        rational_adelic_character q (adele_map q y)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `q:A ring` COMPLEX_EMBEDDINGS_SING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
      SUBGOAL_THEN `ring_homomorphism(q,complex_ring) (g0:A->complex)`
       ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `g0:A->complex` o REWRITE_RULE[EXTENSION])
         THEN
        REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_SING;
                    NOT_IN_EMPTY] THEN MESON_TAC[];
        ALL_TAC]) THEN
    (REWRITE_TAC[adele_map; rational_adelic_character; infinite_adele_map] THEN
      ASM_REWRITE_TAC[CPRODUCT_SING; RESTRICTION; IN_SING; NOT_IN_EMPTY]) THEN
    (SUBGOAL_THEN
       `cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character q p
                (finite_adele_map (ring_of_integers q,q) I (ring_add q x y) p))
                  =
        cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character q p
                (finite_adele_map (ring_of_integers q,q) I x p)) *
        cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character q p
                (finite_adele_map (ring_of_integers q,q) I (y:A) p))`
       SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `cproduct {p | prime_ideal (ring_of_integers q) p /\
                        ~(p = {ring_0(ring_of_integers q)})}
            (\p. padic_standard_character q p
                  (finite_adele_map (ring_of_integers q,q) I x p) *
                 padic_standard_character q p
                  (finite_adele_map (ring_of_integers q,q) I (y:A) p))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          REPEAT STRIP_TAC THEN MATCH_MP_TAC LOCAL_MUL THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[cproduct] THEN
          MATCH_MP_TAC(MATCH_MP ITERATE_OP_GEN MONOIDAL_COMPLEX_MUL) THEN
          REWRITE_TAC[support; NEUTRAL_COMPLEX_MUL; IN_ELIM_THM; GSYM
            CONJ_ASSOC] THEN
          ASM_SIMP_TAC[SUPPORT_LEMMA]];
        ALL_TAC]) THEN
    (FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
        COMPLEX_RING_CLAUSES; RE_ADD; CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD])
          THEN
      REWRITE_TAC[COMPLEX_MUL_AC])) in
  let CHAR_INT = prove
   (`!(q:A ring) m.
    number_field q /\ subfield_generated q {} = q
    ==> rational_adelic_character q
         (adele_map q (ring_div q (ring_of_int q m) (ring_of_num q 1))) =
        Cx(&1)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPEC `q:A ring` COMPLEX_EMBEDDINGS_SING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
      SUBGOAL_THEN `ring_homomorphism(q,complex_ring) (g0:A->complex)`
       ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `g0:A->complex` o REWRITE_RULE[EXTENSION])
         THEN
        REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_SING;
                    NOT_IN_EMPTY] THEN MESON_TAC[];
        ALL_TAC]) THEN
    (REWRITE_TAC[adele_map; rational_adelic_character; infinite_adele_map] THEN
      ASM_REWRITE_TAC[CPRODUCT_SING; RESTRICTION; IN_SING; NOT_IN_EMPTY] THEN
      ASM_SIMP_TAC[ARCH; ARITH_EQ; REAL_DIV_1; RE_CX]) THEN
    (SUBGOAL_THEN
       `cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character q p
                (finite_adele_map (ring_of_integers q,q) I
                  (ring_div (q:A ring) (ring_of_int q m) (ring_of_num q 1)) p))
                    = Cx(&1)`
       SUBST1_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        MATCH_MP_TAC PADIC_STANDARD_CHARACTER_INTEGRAL THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MATCH_MP_TAC PADIC_INTEGRAL_COPRIME THEN
        EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[COPRIME_1];
        ALL_TAC]) THEN
    (REWRITE_TAC[COMPLEX_MUL_RID] THEN
      SUBGOAL_THEN `Cx(&2 * pi) * ii * Cx(real_of_int m) =
                    Cx(&2 * real_of_int m * pi) * ii` SUBST1_TAC THENL
       [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
        MATCH_MP_TAC CEXP_INTEGER_2PI THEN REWRITE_TAC[INTEGER_REAL_OF_INT]]))
          in
  let B_FIELD = prove
   (`!q:A ring a u w x y.
    field q /\ a IN ring_carrier q /\ u IN ring_carrier q /\
    w IN ring_carrier q /\ x IN ring_carrier q /\ y IN ring_carrier q /\
    ~(x = ring_0 q) /\ ~(y = ring_0 q)
    ==> ring_div q (ring_mul q a (ring_add q (ring_mul q u y) (ring_mul q w x)))
                   (ring_mul q x y) =
        ring_add q (ring_div q (ring_mul q a u) x) (ring_div q (ring_mul q a w)
          y)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let SPLIT = prove
   (`!(q:A ring) m L e u w.
    number_field q /\ ~(L = 0) /\ ~(e = 0) /\
    u * &e + w * &L = &1
    ==> ring_div q (ring_of_int q m) (ring_of_num q (L * e)) =
        ring_add q (ring_div q (ring_of_int q (m * u)) (ring_of_num q L))
                   (ring_div q (ring_of_int q (m * w)) (ring_of_num q e))`,
    (REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC
        THEN
      SUBGOAL_THEN `!n. ring_of_num q n = ring_0 (q:A ring) <=> n = 0`
        ASSUME_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `ring_add q (ring_mul q (ring_of_int q u) (ring_of_num q e))
                   (ring_mul q (ring_of_int q w) (ring_of_num q L)) = ring_1
                     (q:A ring)`
       ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o AP_TERM `ring_of_int (q:A ring)` o
          check (fun th -> try fst(dest_eq(concl th)) = `u * &e + w * &L:int`
                           with Failure _ -> false)) THEN
        REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
          RING_OF_NUM_1];
        ALL_TAC]) THEN
    (TRANS_TAC EQ_TRANS
       `ring_div q (ring_mul q (ring_of_int q m)
           (ring_add q (ring_mul q (ring_of_int q u) (ring_of_num q e))
                       (ring_mul q (ring_of_int q w) (ring_of_num q L))))
         (ring_mul q (ring_of_num q L) (ring_of_num (q:A ring) e))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_RID; RING_OF_INT; RING_OF_NUM_MUL];
        REWRITE_TAC[RING_OF_INT_MUL] THEN MATCH_MP_TAC B_FIELD THEN
        ASM_REWRITE_TAC[RING_OF_INT; RING_OF_NUM]])) in
  let REDUCE = prove
   (`!(q:A ring).
    number_field q /\ subfield_generated q {} = q /\
    (!b l v. prime l
             ==> rational_adelic_character q
                  (adele_map q (ring_div q (ring_of_int q b)
                                 (ring_of_num q (l EXP v)))) = Cx(&1))
    ==> !x. x IN ring_carrier q
            ==> rational_adelic_character q (adele_map q x) = Cx(&1)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`q:A ring`; `x:A`] RATIONAL_FRACTION) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `d:num`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      POP_ASSUM MP_TAC THEN SPEC_TAC(`m:int`,`m:int`) THEN SPEC_TAC(`d:num`,
        `d:num`)) THEN
    (MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      ASM_CASES_TAC `d = 1` THENL [ASM_SIMP_TAC[CHAR_INT]; ALL_TAC]) THEN
    (MP_TAC(SPEC `d:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`l:num`; `d:num`] W_FAC) THEN ASM_SIMP_TAC[PRIME_GE_2] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `e:num`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM])) THEN
    (SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[EXP; MULT_CLAUSES]) THEN ASM_MESON_TAC[];
        ALL_TAC]) THEN
    (SUBGOAL_THEN `e < l EXP v * e` ASSUME_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `e = 1 * e`] THEN
        ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN
        MP_TAC(SPECL [`l:num`; `0`; `v:num`] LT_EXP) THEN
        ASM_SIMP_TAC[EXP; PRIME_GE_2] THEN ASM_ARITH_TAC;
        ALL_TAC]) THEN
    (SUBGOAL_THEN `coprime(l,e) /\ coprime(e,l EXP v)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_COPRIME_EQ; COPRIME_REXP; COPRIME_SYM]; ALL_TAC]
         THEN
      MP_TAC(SPECL [`e:num`; `l EXP v`] BEZOUT_ADD_STRONG) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN
        `t:num`
        STRIP_ASSUME_TAC))) THEN
      SUBGOAL_THEN `g = 1` SUBST_ALL_TAC THENL [ASM_MESON_TAC[coprime];
        ALL_TAC]) THEN
    (MP_TAC(ISPECL [`q:A ring`; `m:int`; `l EXP v`; `e:num`; `&s:int`;
      `--(&t):int`]
        SPLIT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_MUL;
                                    GSYM INT_OF_NUM_ADD]) THEN
        ASM_INT_ARITH_TAC;
        DISCH_THEN SUBST1_TAC]) THEN
    (MP_TAC(ISPECL [`q:A ring`;
        `ring_div (q:A ring) (ring_of_int q ((m:int) * &(s:num))) (ring_of_num q
          ((l:num) EXP (v:num)))`;
        `ring_div (q:A ring) (ring_of_int q ((m:int) * -- &(t:num)))
          (ring_of_num q (e:num))`]
        CHAR_ADD) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM];
        DISCH_THEN SUBST1_TAC]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `prime l`)]) THEN
    (FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]))) in
  prove
   (`!(q:A ring) a.
    number_field q /\ subfield_generated q {} = q /\
    a IN ring_carrier q
    ==> rational_adelic_character q (adele_map q a) = Cx(&1)`,
    REPEAT STRIP_TAC THEN MP_TAC(ISPEC `q:A ring` REDUCE) THEN
    ASM_SIMP_TAC[PRIME_POWER]);;

let ADELIC_ADDITIVE_CHARACTER_STANDARD =
  let COMPLEX_EMBEDDINGS_SING = prove
   (`!(q:A ring).
    number_field q /\ subfield_generated q {} = q
    ==> ?g0. complex_embeddings q = {g0}`,
    (REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
      EXISTS_TAC `g0:A->complex`) THEN
    (REWRITE_TAC[EXTENSION; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `g:A->complex` THEN
      EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
      DISCH_TAC) THEN
    (UNDISCH_TAC `(g0:A->complex) IN complex_embeddings q` THEN
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings q` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      REPEAT STRIP_TAC) THEN
    (REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN ring_carrier q` THENL [ALL_TAC; ASM_MESON_TAC[]])
        THEN
    (MP_TAC(ISPECL [`g:A->complex`; `g0:A->complex`; `q:A ring`; `complex_ring`;
                     `{}:A->bool`]
                       RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY]) THEN
    (ANTS_TAC THENL
       [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]])) in
  let IMAGE_ADD_COMBINE = prove
   (`!(r:B ring) (s:C ring) f x u y v.
    ring_homomorphism(r,s) f /\
    x IN ring_carrier s /\ u IN ring_carrier s /\
    y IN ring_carrier s /\ v IN ring_carrier s /\
    ring_sub s x u IN IMAGE f (ring_carrier r) /\
    ring_sub s y v IN IMAGE f (ring_carrier r)
    ==> ring_sub s (ring_add s x y) (ring_add s u v) IN IMAGE f (ring_carrier
      r)`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 5 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(ISPECL [`s:C ring`; `x:C`; `u:C`; `y:C`; `v:C`]
     (prove(`!(r:C ring) x u y v. x IN ring_carrier r /\ u IN ring_carrier r /\
                                  y IN ring_carrier r /\ v IN ring_carrier r
             ==> ring_sub r (ring_add r x y) (ring_add r u v) =
                 ring_add r (ring_sub r x u) (ring_sub r y v)`,
            RING_TAC))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:B` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `c2:B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_add r c1 c2:B` THEN
    ASM_SIMP_TAC[RING_ADD] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]) in
  let M_FIELD = prove
   (`!q:A ring a b u v. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
    u IN ring_carrier q /\ v IN ring_carrier q /\ ~(u = ring_0 q) /\ ~(v =
      ring_0 q)
    ==> ring_div q (ring_add q (ring_mul q a v) (ring_mul q b u)) (ring_mul q u
      v) =
        ring_add q (ring_div q a u) (ring_div q b v)`,
    REPEAT STRIP_TAC THEN FIELD_TAC) in
  let M_IMADD = prove
   (`!r s (f:A->B) u v. ring_homomorphism(r,s) f /\ u IN IMAGE f (ring_carrier
     r) /\
    v IN IMAGE f (ring_carrier r) ==> ring_add s u v IN IMAGE f (ring_carrier
      r)`,
    REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `ring_add r (x:A) x'` THEN ASM_SIMP_TAC[RING_ADD] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th])) in
  let M_REAL = prove
   (`!a b u v. ~(u = &0) /\ ~(v = &0) ==> (a * v + b * u) / (u * v) = a / u + b
     / v`,
    CONV_TAC REAL_FIELD) in
  let M_SUB4 = prove
   (`!r:A ring a b c d. a IN ring_carrier r /\ b IN ring_carrier r /\
    c IN ring_carrier r /\ d IN ring_carrier r
    ==> ring_sub r (ring_add r a b) (ring_add r c d) =
        ring_add r (ring_sub r a c) (ring_sub r b d)`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  let COPRIME_IN = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\ ~(l1 = 0) /\ coprime(l1,l2) /\
    ring_of_num q l1 IN p /\ ring_of_num q l2 IN p
    ==> F`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let VAL_DIVIDES = prove
   (`!(q:A ring) p l n m.
    number_field q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ ~(m = 0) /\
    &n * dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l) <=
    dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
    ==> l EXP n divides m`,
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
      [REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC]) THEN
    (X_GEN_TAC `m:num` THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
      ASSUME_TAC THENL
      [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC])
        THEN
    (SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0(q:A ring)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
      [ASM_REWRITE_TAC[GSYM RING_OF_NUM_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ring_of_num q k IN ring_carrier(ring_of_integers q:A
      ring)`
      ASSUME_TAC THENL
      [GEN_TAC THEN MP_TAC(ISPECL [`ring_of_integers q:A ring`; `k:num`]
         RING_OF_NUM) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> ~(ring_of_num q k = ring_0(q:A ring))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
      `!k. ~(k = 0)
           ==> (ring_of_num q k IN p <=>
                &0 < dedekind_valuation (ring_of_integers q,q) I p
                       (ring_of_num q k:A))` ASSUME_TAC THENL
      [REPEAT STRIP_TAC THEN
       MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
         `p:A->bool`; `ring_of_num q k:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
       ASM_SIMP_TAC[I_THM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l:A)`
      ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m:A)`
      ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LTE_TRANS THEN
       EXISTS_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                     (ring_of_num q l:A)` THEN
       ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_MUL THEN
       ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_of_num q m IN (p:A->bool)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `l divides m` MP_TAC THENL
      [ASM_MESON_TAC[COPRIME_IN; PRIME_COPRIME_EQ; PRIME_IMP_NZ];
       ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    (REWRITE_TAC[EXP] THEN
     MATCH_MP_TAC(NUMBER_RULE `d divides x ==> (l:num) * d divides l * x`)) THEN
    (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q l:A) <=
                  dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q (l * m1))` THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
       `p:A->bool`; `ring_of_num q l:A`; `ring_of_num q m1:A`]
       DEDEKIND_VALUATION_MUL) THEN
     ASM_SIMP_TAC[RING_OF_NUM; GSYM RING_OF_NUM_MUL] THEN
     REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC)) in
  let PADIC_INTEGRAL_RATIONAL = prove
   (`!(q:A ring) p l c n.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    finite_adele_map (ring_of_integers q,q) I
     (ring_div q (ring_of_int q c) (ring_pow q (ring_of_num q l) n)) p
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> integer(real_of_int c / &l pow n)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPLICATE_TAC 6 DISCH_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ~(m = 0) /\
          &n * dedekind_valuation (ring_of_integers q,q) I p
                 (ring_of_num q l:A) <=
          dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
          ==> integer(&m / &l pow n)` ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `l EXP n divides m` MP_TAC THENL
       [ASM_MESON_TAC[VAL_DIVIDES]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `&(l EXP n * k) / &l pow n = &k`
       (fun th -> REWRITE_TAC[th; INTEGER_CLOSED]) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) ==> (a * k) / a = k`) THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV; RING_POW;
                 RING_OF_INT; RING_OF_NUM] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `c:int` INT_IMAGE)
      THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; int_of_num_th; int_neg_th]
      THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG; INTEGER_NEG] THEN
    REWRITE_TAC[GSYM real_div] THEN
    (ASM_CASES_TAC `m = 0` THENL
      [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; INTEGER_CLOSED]; ALL_TAC]) THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_POW;
                 DEDEKIND_VALUATION_NEG] THEN
    INT_ARITH_TAC) in
  let PRIME_UNIQUE = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\
    prime l1 /\ ring_of_num q l1 IN p /\
    prime l2 /\ ring_of_num q l2 IN p
    ==> l1 = l2`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(l1:num,l2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DISTINCT_PRIME_COPRIME]; ALL_TAC] THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let SC_LEMMA1 = prove
   (`!(q:A ring) x x' y y'.
    field q /\ x IN ring_carrier q /\ x' IN ring_carrier q /\
    y IN ring_carrier q /\ y' IN ring_carrier q /\
    ~(y = ring_0 q) /\ ~(y' = ring_0 q)
    ==> ring_sub q (ring_div q x y) (ring_div q x' y') =
        ring_div q (ring_sub q (ring_mul q x y') (ring_mul q x' y))
                   (ring_mul q y y')`,
    FIELD_TAC) in
  let SC_LEMMA2 = prove
   (`!(r:C ring) x y z.
    x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
    ==> ring_sub r y z = ring_sub r (ring_sub r x z) (ring_sub r x y)`,
    RING_TAC) in
  let SC_LEMMA3 = prove
   (`!(r:B ring) (s:C ring) t y z.
    ring_homomorphism(r,s) t /\ y IN ring_carrier s /\
    z IN ring_carrier s /\
    (?x. x IN ring_carrier s /\
         ring_sub s x y IN IMAGE t (ring_carrier r) /\
         ring_sub s x z IN IMAGE t (ring_carrier r))
    ==> ring_sub s y z IN IMAGE t (ring_carrier r)`,
    (REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)
          (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)))))))) THEN
    EXISTS_TAC `ring_sub r w u:B` THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
      th]) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    (MATCH_MP_TAC SC_LEMMA2 THEN ASM_REWRITE_TAC[])) in
  let PADIC_STANDARD_CHARACTER_EQ = prove
   (`!(q:A ring) p l a n x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    x IN ring_carrier(fraction_ring
            (adic_completion_ring (ring_of_integers q) p)) /\
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
     (finite_adele_map (ring_of_integers q,q) I
       (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x =
        cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int a / &l pow n))`,
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(ring_pow q (ring_of_num q l) k = ring_0 (q:A ring))`
       ASSUME_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC])
                       THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB)) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!X:A. finite_adele_map (ring_of_integers q,q) I X p =
              fraction_field_map (ring_of_integers q,q) I
               (fraction_ring(adic_completion_ring (ring_of_integers q) p))
               (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {a | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   a} o
                adic_completion_ring_map (ring_of_integers q) p) X`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
       [GEN_TAC THEN REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]
         THEN
        ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (REWRITE_TAC[padic_standard_character; LET_DEF; LET_END_DEF] THEN
      ASM_REWRITE_TAC[]) THEN
    SUBGOAL_THEN `(@l'. prime l' /\ ring_of_num q l' IN (p:A->bool)) = l`
       (fun th -> REWRITE_TAC[th]) THENL
    [MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `l':num` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ASM_SMT_TAC[PRIME_UNIQUE];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);
    MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `c:complex` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ALL_TAC;
        DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`a:int`; `n:num`] THEN
        ASM_REWRITE_TAC[]]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `n':num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    (REWRITE_TAC[CEXP_EQ] THEN
      EXISTS_TAC `real_of_int a / &l pow n - real_of_int a' / &l pow n'`) THEN
    (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CX_MUL; CX_SUB] THEN CONV_TAC
      COMPLEX_RING]) THEN
    MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`;
                     `a * &(l EXP n') - a' * &(l EXP n):int`; `n + n':num`]
             PADIC_INTEGRAL_RATIONAL) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
       `ring_div q (ring_of_int q (a * &(l EXP n') - a' * &(l EXP n)))
          (ring_pow q (ring_of_num q l) (n + n')) =
        ring_sub q (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l)
          n))
         (ring_div q (ring_of_int q a') (ring_pow q (ring_of_num q l) n')):A`
       SUBST1_TAC THENL
    [(ASM_SIMP_TAC[SC_LEMMA1; RING_OF_INT; RING_POW; RING_OF_NUM] THEN
      ASM_SIMP_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
                   RING_OF_NUM_EXP; RING_POW_ADD; RING_OF_NUM]);
    ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_POW;
                   RING_OF_NUM] THEN
    MATCH_MP_TAC SC_LEMMA3 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_DIV; RING_OF_INT;
                    RING_POW; RING_OF_NUM]];
    (MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_POW_ADD;
                  GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD
       `~((u:real) = &0) /\ ~(w = &0) ==> (a * w - b * u) / (u * w) = a / u - b
         / w`) THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]]]) in
  let PRIME_EXISTS = prove
   (`!(q:A ring) p.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)})
    ==> ?l. prime l /\ ring_of_num q l IN p`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
        ALL_TAC]) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[ring_of_integers; SUBRING_GENERATED]) THEN
      ASM_REWRITE_TAC[ring_of_integers]) THEN
    (DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]) THEN
    (MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET] THEN
      MESON_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED])) in
  let PADIC_INTEGRAL_COPRIME = prove
   (`!(q:A ring) p l m d.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ coprime(l,d)
    ==> finite_adele_map (ring_of_integers q,q) I
         (ring_div q (ring_of_int q m) (ring_of_num q d)) p
        IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                  {b | ring_regular (adic_completion_ring (ring_of_integers q)
                    p)
                         b})
                 (ring_carrier(adic_completion_ring (ring_of_integers q) p))`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `~(l = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ; COPRIME_0; PRIME_1]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_monomorphism(ring_of_integers q,q) (I:A->A)`
       ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> ring_of_num q k IN
      ring_carrier(ring_of_integers q) /\
                      ~(ring_of_num q k = ring_0(ring_of_integers (q:A ring)))`
       ASSUME_TAC THENL
       [X_GEN_TAC `k:num` THEN DISCH_TAC THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`ring_of_integers q:A ring`; `k:num`] RING_OF_NUM) THEN
          REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED];
          ASM_REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> &0 <= dedekind_valuation (ring_of_integers
      q,q) I p
                                         (ring_of_num q k:A)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`;
                       `ring_of_num q k:A`] DEDEKIND_VALUATION_IMAGE) THEN
        ASM_SIMP_TAC[I_THM; INT_POS]; ALL_TAC]) THEN
    (SUBGOAL_THEN `~(&0 < dedekind_valuation (ring_of_integers q,q) I p
                            (ring_of_num q d:A))` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
         bool`;
                       `ring_of_num q d:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
        ASM_SIMP_TAC[I_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_MESON_TAC[COPRIME_IN]; ALL_TAC]) THEN
    (REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV;
        RING_OF_INT;
                   RING_OF_NUM]) THEN
    (DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `m:int` INT_IMAGE)
      THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG]) THENL
    [ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_OF_NUM;
                   DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_NEG] THEN
    (ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[DEDEKIND_VALUATION_DIV; RING_OF_NUM] THEN
      SUBGOAL_THEN `&0 <= dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q k:A)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(&0 < dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q d:A))` THEN
      INT_ARITH_TAC);
    (SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)` ASSUME_TAC
      THENL
       [ASM_SMT_TAC[ring_monomorphism]; ALL_TAC]) THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_OF_NUM] THEN
    (ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_NEG; RING_NEG_EQ_0;
      RING_NEG;
                   RING_OF_NUM] THEN
    (SUBGOAL_THEN `&0 <= dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q k:A)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(&0 < dedekind_valuation (ring_of_integers q,q) I p
                           (ring_of_num q d:A))` THEN
      INT_ARITH_TAC)]) in
  let F1_L1 = prove
   (`!(q:A ring) a b x. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
    x IN ring_carrier q /\ ~(b = ring_0 q) /\ ring_mul q b x = a
    ==> x = ring_div q a b`,
    FIELD_TAC) in
  let F1_L2 = prove
   (`!(q:A ring) a b x. field q /\ a IN ring_carrier q /\ b IN ring_carrier q /\
    x IN ring_carrier q /\ ~(b = ring_0 q) /\ ring_mul q (ring_neg q b) x = a
    ==> x = ring_div q (ring_neg q a) b`,
    FIELD_TAC) in
  let RATIONAL_FRACTION = prove
   (`!(q:A ring) x.
    number_field q /\ subfield_generated q {} = q /\ x IN ring_carrier q
    ==> ?m d. ~(d = 0) /\ x = ring_div q (ring_of_int q m) (ring_of_num q d)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!m n. ~(ring_of_int q n = ring_0 q) /\
                          ring_mul q (ring_of_int q n) x = ring_of_int q m
                          ==> ?m' d. ~(d = 0) /\
                                     (x:A) = ring_div q (ring_of_int q m')
                                       (ring_of_num q d)`
       ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN
        DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC) (SPEC `n:int`
          INT_IMAGE) THEN
        REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
        ASM_SIMP_TAC[RING_NEG_EQ_0; RING_OF_NUM] THEN STRIP_TAC THENL
        [MAP_EVERY EXISTS_TAC [`m:int`; `k:num`] THEN ASM_REWRITE_TAC[] THEN
         MATCH_MP_TAC F1_L1 THEN ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM];
         MAP_EVERY EXISTS_TAC [`--m:int`; `k:num`] THEN
           ASM_REWRITE_TAC[RING_OF_INT_NEG] THEN
         MATCH_MP_TAC F1_L2 THEN ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM]];
        ALL_TAC]) THEN
    (FIRST_ASSUM(MP_TAC o SPEC `x:A` o CONJUNCT2 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [field_of_fractions]) THEN
                    ASM_REWRITE_TAC[]) THEN
    (MP_TAC(ISPEC `q:A ring` RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
    (REWRITE_TAC[IN_ELIM_THM; IN_UNIV; I_THM] THEN
      SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0 (q:A ring)` SUBST1_TAC
        THENL
       [REWRITE_TAC[ring_of_integers; SUBRING_GENERATED]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
        (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `n1:int` SUBST_ALL_TAC o check (is_exists o
        concl)) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `n2:int` SUBST_ALL_TAC o check (is_exists o
        concl)) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      MAP_EVERY EXISTS_TAC [`n2:int`; `n1:int`] THEN ASM_REWRITE_TAC[])) in
  let W_FAC = prove
   (`!l d. 2 <= l /\ ~(d = 0) ==> ?v e. d = l EXP v * e /\ ~(l divides e)`,
    GEN_TAC THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
      STRIP_TAC THEN
    ASM_CASES_TAC `l divides d` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
       THEN
      RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `c:num`) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC
        THENL
       [ONCE_REWRITE_TAC[ARITH_RULE `c < l * c <=> 1 * c < l * c`] THEN
        ASM_REWRITE_TAC[LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
        DISCH_THEN(X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `e:num`
          STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`SUC v`; `e:num`] THEN ASM_REWRITE_TAC[EXP;
          MULT_ASSOC]];
      MAP_EVERY EXISTS_TAC [`0`; `d:num`] THEN ASM_REWRITE_TAC[EXP;
        MULT_CLAUSES]]) in
  let W_FIELD = prove
   (`!(q:A ring) mm ll ee ss tt.
    field q /\ mm IN ring_carrier q /\ ll IN ring_carrier q /\ ee IN
      ring_carrier q /\
    ss IN ring_carrier q /\ tt IN ring_carrier q /\ ~(ll = ring_0 q) /\ ~(ee =
      ring_0 q) /\
    ring_mul q ee ss = ring_add q (ring_mul q ll tt) (ring_1 q)
    ==> ring_sub q (ring_div q mm (ring_mul q ll ee)) (ring_div q (ring_mul q mm
      ss) ll) =
        ring_div q (ring_neg q (ring_mul q mm tt)) ee`,
    FIELD_TAC) in
  let W_POW = prove
   (`!(q:A ring) l n. ring_pow q (ring_of_num q l) n = ring_of_num q (l EXP n)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ring_pow; EXP; RING_OF_NUM_MUL; RING_OF_NUM_1; RING_MUL_SYM;
      RING_OF_NUM]) in
  let WITNESS = prove
   (`!(q:A ring) p l x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ x IN ring_carrier q
    ==> ?a n. ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q)
      p))
               (finite_adele_map (ring_of_integers q,q) I x p)
               (finite_adele_map (ring_of_integers q,q) I
                 (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n))
                   p)
              IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers
                q) p)
                   {b | ring_regular (adic_completion_ring (ring_of_integers q)
                     p) b})
                  (ring_carrier(adic_completion_ring (ring_of_integers q) p))`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_homomorphism(q,fraction_ring(adic_completion_ring
      (ring_of_integers q) p))
                      (\c. finite_adele_map (ring_of_integers q,q) I c (p:A->
                        bool))` ASSUME_TAC THENL
       [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`]
          DEDEKIND_ADIC_COMPLETION_FIELD) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`q:A ring`; `x:A`] RATIONAL_FRACTION) THEN ASM_REWRITE_TAC[]
      THEN
      DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2
        ASSUME_TAC SUBST_ALL_TAC)))) THEN
    (MP_TAC(SPECL [`l:num`; `d:num`] W_FAC) THEN ASM_SIMP_TAC[PRIME_GE_2] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `e:num` (CONJUNCTS_THEN2
        SUBST_ALL_TAC ASSUME_TAC)))) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
      SUBGOAL_THEN `coprime(l,e) /\ coprime(e,l EXP v)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[PRIME_COPRIME_EQ; COPRIME_REXP; COPRIME_SYM]; ALL_TAC])
         THEN
    (MP_TAC(SPECL [`e:num`; `l EXP v`] BEZOUT_ADD_STRONG) THEN ASM_REWRITE_TAC[]
      THEN
      DISCH_THEN(X_CHOOSE_THEN `g:num` (X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN
        `t:num`
        STRIP_ASSUME_TAC)))) THEN
    (SUBGOAL_THEN `g = 1` SUBST_ALL_TAC THENL [ASM_MESON_TAC[coprime]; ALL_TAC])
      THEN
    (MAP_EVERY EXISTS_TAC [`m * &s:int`; `v:num`] THEN
      FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(BETA_RULE(MATCH_MP
        RING_HOMOMORPHISM_SUB th));
                                         RING_DIV; RING_OF_INT; RING_OF_NUM;
                                           RING_POW])) THEN
    (SUBGOAL_THEN `ring_sub q (ring_div q (ring_of_int q m) (ring_of_num q (l
      EXP v * e)))
                      (ring_div q (ring_of_int q (m * &s)) (ring_pow q
                        (ring_of_num q l) v)) =
                    ring_div q (ring_of_int q (--(m * &t))) (ring_of_num (q:A
                      ring) e)` SUBST1_TAC THENL
       [REWRITE_TAC[RING_OF_NUM_MUL; W_POW; RING_OF_INT_MUL; RING_OF_INT_NEG;
                    RING_OF_INT_OF_NUM] THEN
        MATCH_MP_TAC W_FIELD THEN ASM_SIMP_TAC[RING_OF_NUM; RING_OF_INT] THEN
        UNDISCH_TAC `e * s = l EXP v * t + 1` THEN
        DISCH_THEN(MP_TAC o AP_TERM `ring_of_num (q:A ring)`) THEN
        REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_ADD; RING_OF_NUM_1];
        MATCH_MP_TAC PADIC_INTEGRAL_COPRIME THEN EXISTS_TAC `l:num` THEN
        ASM_REWRITE_TAC[]])) in
  let ispec_named l th =
  let vs = fst(strip_forall(concl th)) in
  ISPECL (map (fun v -> try assoc (fst(dest_var v)) l with Failure _ -> v) vs)
    th in
  let LOCAL_MUL = prove
   (`!(q:A ring) p x y. number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
    x IN ring_carrier q /\ y IN ring_carrier q
    ==> padic_standard_character q p (finite_adele_map (ring_of_integers q,q) I
      (ring_add q x y) p) =
        padic_standard_character q p (finite_adele_map (ring_of_integers q,q) I
          x p) *
        padic_standard_character q p (finite_adele_map (ring_of_integers q,q) I
          y p)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
        ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
        THEN
    (SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
       [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_homomorphism(q,fraction_ring(adic_completion_ring
      (ring_of_integers q) p))
                      (\c. finite_adele_map (ring_of_integers q,q) I c (p:A->
                        bool))` ASSUME_TAC THENL
       [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`]
          DEDEKIND_ADIC_COMPLETION_FIELD) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!c. c IN ring_carrier q ==> finite_adele_map
      (ring_of_integers q,q) I c (p:A->bool) IN
                      ring_carrier(fraction_ring(adic_completion_ring
                        (ring_of_integers q) p))` ASSUME_TAC THENL
       [FIRST_ASSUM(ACCEPT_TAC o BETA_RULE o MATCH_MP(REWRITE_RULE[IMP_CONJ]
         RING_HOMOMORPHISM_IN_CARRIER));
        ALL_TAC]) THEN
    (MP_TAC(ispec_named ["q",`q:A ring`; "p",`p:A->bool`; "l",`l:num`; "x",
      `x:A`] WITNESS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a1:int` (X_CHOOSE_TAC
        `n1:num`)) THEN
      MP_TAC(ispec_named ["q",`q:A ring`; "p",`p:A->bool`; "l",`l:num`; "x",
        `y:A`] WITNESS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a2:int` (X_CHOOSE_TAC
        `n2:num`))) THEN
    (SUBGOAL_THEN `!z a n. z IN ring_carrier q /\
         ring_sub (fraction_ring (adic_completion_ring (ring_of_integers q) p))
          (finite_adele_map (ring_of_integers q,q) I z p)
          (finite_adele_map (ring_of_integers q,q) I
            (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
              IN
         IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   b})
               (ring_carrier (adic_completion_ring (ring_of_integers (q:A ring))
                 p))
         ==> padic_standard_character q p (finite_adele_map (ring_of_integers q,
           q) I z p) =
             cexp (--(Cx (&2 * pi) * ii) * Cx (real_of_int a / &l pow n))`
               (LABEL_TAC "loc") THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_STANDARD_CHARACTER_EQ THEN
         ASM_SIMP_TAC[];
        ALL_TAC]) THEN
    (USE_THEN "loc" (fun th -> MP_TAC(SPECL [`x:A`; `a1:int`; `n1:num`] th))
      THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "loc" (fun th -> MP_TAC(SPECL [`y:A`; `a2:int`; `n2:num`] th))
        THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    (USE_THEN "loc" (fun th -> MP_TAC(SPECL [`ring_add q x (y:A)`; `(a1:int) *
      &l pow n2 + a2 * &l pow n1`;
                                              `n1 + n2:num`] th)) THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC]) THENL
    [(CONJ_TAC THENL [ASM_SIMP_TAC[RING_ADD]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_div q (ring_of_int q ((a1:int) * &l pow n2 + a2 * &l pow
      n1))
                      (ring_pow q (ring_of_num q l) (n1 + n2)) =
                    ring_add q (ring_div q (ring_of_int q a1) (ring_pow q
                      (ring_of_num q l) n1))
                      (ring_div q (ring_of_int q a2) (ring_pow q (ring_of_num
                        (q:A ring) l) n2))`
       SUBST1_TAC THENL
       [REWRITE_TAC[W_POW; INT_OF_NUM_POW; RING_OF_INT_ADD; RING_OF_INT_MUL;
                    RING_OF_INT_OF_NUM; EXP_ADD; RING_OF_NUM_MUL] THEN
        MATCH_MP_TAC M_FIELD THEN ASM_SIMP_TAC[RING_OF_INT; RING_OF_NUM;
          EXP_EQ_0; PRIME_IMP_NZ];
        ALL_TAC]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD
      th);
                                         RING_DIV; RING_OF_INT; RING_OF_NUM;
                                           RING_POW]) THEN
    (SUBGOAL_THEN `!a n. finite_adele_map (ring_of_integers q,q) I
          (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) (p:A->
            bool) IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers q)
            p))` ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_OF_NUM; RING_POW]; ALL_TAC]
          THEN
      SUBGOAL_THEN `finite_adele_map (ring_of_integers q,q) I x (p:A->bool) IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers q)
            p)) /\
          finite_adele_map (ring_of_integers q,q) I y p IN
          ring_carrier (fraction_ring (adic_completion_ring (ring_of_integers q)
            p))` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[M_SUB4] THEN
    (MATCH_MP_TAC M_IMADD THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
        RING_MULTSYS_REGULAR]);
    (REWRITE_TAC[GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[int_add_th; int_mul_th; int_pow_th; int_of_num_th;
        REAL_POW_ADD] THEN MATCH_MP_TAC M_REAL THEN
      ASM_SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; PRIME_IMP_NZ])]) in
  let IMAGE_SUB_TRANS = prove
   (`!(r:B ring) (s:C ring) f x u w.
    ring_homomorphism(r,s) f /\
    x IN ring_carrier s /\ u IN ring_carrier s /\ w IN ring_carrier s /\
    ring_sub s x u IN IMAGE f (ring_carrier r) /\
    ring_sub s u w IN IMAGE f (ring_carrier r)
    ==> ring_sub s x w IN IMAGE f (ring_carrier r)`,
    REPEAT GEN_TAC THEN
    REPLICATE_TAC 4 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MP_TAC(ISPECL [`s:C ring`; `x:C`; `u:C`; `w:C`]
     (prove(`!(r:C ring) x u w. x IN ring_carrier r /\ u IN ring_carrier r /\
                                w IN ring_carrier r
             ==> ring_sub r x w = ring_add r (ring_sub r x u) (ring_sub r u w)`,
            RING_TAC))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:B` STRIP_ASSUME_TAC)
                               (X_CHOOSE_THEN `c2:B` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_add r c1 c2:B` THEN
    ASM_SIMP_TAC[RING_ADD] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_ADD]) in
  let LOCAL_SHIFT = prove
   (`!(q:A ring) p x x0.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
    x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
      p)) /\
    x0 IN ring_carrier q /\
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
      (finite_adele_map (ring_of_integers q,q) I x0 p)
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x =
        padic_standard_character q p (finite_adele_map (ring_of_integers q,q) I
          x0 p)`,
    (REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC)
        THEN
      MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `x0:A`] WITNESS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_TAC `n:num`))) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC
        THEN
      SUBGOAL_THEN `ring_homomorphism(q,fraction_ring(adic_completion_ring
        (ring_of_integers q) p))
                      (\c. finite_adele_map (ring_of_integers q,q) I c (p:A->
                        bool))` ASSUME_TAC THENL
       [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`]
          DEDEKIND_ADIC_COMPLETION_FIELD) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `finite_adele_map (ring_of_integers q,q) I x0 p IN
        ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
          (p:A->bool))) /\
        finite_adele_map (ring_of_integers q,q) I
          (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p IN
        ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
          (p:A->bool)))`
       STRIP_ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN
        DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
        ASM_SIMP_TAC[RING_DIV; RING_POW; RING_OF_INT; RING_OF_NUM];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int a / &l pow n))`
        THEN
      CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC PADIC_STANDARD_CHARACTER_EQ THEN ASM_REWRITE_TAC[]) THEN
    (MATCH_MP_TAC IMAGE_SUB_TRANS THEN
      EXISTS_TAC `finite_adele_map (ring_of_integers q,q) I x0 (p:A->bool)` THEN
      ASM_REWRITE_TAC[])) in
  let LOCAL_ADD = prove
   (`!(q:A ring) p x y.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)}) /\
    x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
      p)) /\
    y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers q)
      p))
    ==> padic_standard_character q p
          (ring_add (fraction_ring(adic_completion_ring (ring_of_integers q) p))
            x y) =
        padic_standard_character q p x * padic_standard_character q p y`,
    (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC
        THEN
      SUBGOAL_THEN `ring_homomorphism(q,fraction_ring(adic_completion_ring
        (ring_of_integers q) p))
                      (\c. finite_adele_map (ring_of_integers q,q) I c (p:A->
                        bool))` ASSUME_TAC THENL
       [REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[ETA_AX] THEN
        MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`; `p:A->
          bool`]
          DEDEKIND_ADIC_COMPLETION_FIELD) THEN
        ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!c. c IN ring_carrier q
            ==> finite_adele_map (ring_of_integers q,q) I c p IN
                ring_carrier(fraction_ring(adic_completion_ring
                  (ring_of_integers q) (p:A->bool)))`
       ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[ring_homomorphism]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN MESON_TAC[];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!z. z IN ring_carrier(fraction_ring(adic_completion_ring
         (ring_of_integers q) p))
            ==> ?z0. z0 IN ring_carrier q /\
                     ring_sub (fraction_ring(adic_completion_ring
                       (ring_of_integers q) p)) z
                      (finite_adele_map (ring_of_integers q,q) I z0 p)
                     IN IMAGE (ring_fractionate (adic_completion_ring
                       (ring_of_integers q) p)
                        {b | ring_regular (adic_completion_ring
                          (ring_of_integers q) p) b})
                       (ring_carrier(adic_completion_ring (ring_of_integers q)
                         (p:A->bool)))`
       ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC[finite_adele_map; RESTRICTION;
         IN_ELIM_THM] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
          DEDEKIND_ADIC_COMPLETION_FIELD_APPROX THEN
        ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS];
        ALL_TAC]) THEN
    (FIRST_ASSUM(fun th -> X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC (MATCH_MP th
      (ASSUME
        `x IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
          q) (p:A->bool)))`))) THEN
      FIRST_ASSUM(fun th -> X_CHOOSE_THEN `y0:A` STRIP_ASSUME_TAC (MATCH_MP th
        (ASSUME
        `y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers
          q) (p:A->bool)))`)))) THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `x:(num->A->bool)#(num->A->bool)->
      bool`; `x0:A`]
        LOCAL_SHIFT) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `y:(num->A->bool)#(num->A->bool)->
        bool`; `y0:A`]
        LOCAL_SHIFT) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`;
        `ring_add (fraction_ring(adic_completion_ring (ring_of_integers q)
          (p:A->bool))) x y`;
        `ring_add q x0 (y0:A)`] LOCAL_SHIFT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_ADD] THEN
        FIRST_ASSUM(fun th -> ASM_SIMP_TAC[BETA_RULE(MATCH_MP
          RING_HOMOMORPHISM_ADD th)]) THEN
        MATCH_MP_TAC IMAGE_ADD_COMBINE THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC]) THEN
    (MATCH_MP_TAC LOCAL_MUL THEN ASM_REWRITE_TAC[])) in
  let HOM_IMAGE = prove
   (`!r s (f:A->B) x.
    ring_homomorphism(r,s) f /\ x IN IMAGE f (ring_carrier r)
    ==> x IN ring_carrier s`,
    REWRITE_TAC[ring_homomorphism; SUBSET] THEN MESON_TAC[]) in
  let PADIC_STANDARD_CHARACTER_INTEGRAL = prove
   (`!(q:A ring) p x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    x IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC))
        THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `&0:int`;
         `0`; rand(lhs w)] PADIC_STANDARD_CHARACTER_EQ)) THEN
    (REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1; COMPLEX_MUL_RZERO; CEXP_0]
      THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; ring_pow; ring_div;
                   RING_INV_1; RING_MUL_LZERO; RING_1; RING_0] THEN
    ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0)
      ths)) THEN
    (FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP HOM_IMAGE (CONJ
        (find (can (MATCH_MP RING_HOMOMORPHISM_FRACTIONATE o K th) o concl)
          [th]) th)))
       ORELSE ALL_TAC) THEN
    ASM_SMT_TAC[HOM_IMAGE; RING_SUB_RZERO]) in
  let CHAR_ADELE_ADD = prove
   (`!(q:A ring) x y.
    number_field q /\ subfield_generated q {} = q /\
    x IN ring_carrier(adele_ring q) /\ y IN ring_carrier(adele_ring q)
    ==> rational_adelic_character q (ring_add (adele_ring q) x y) =
        rational_adelic_character q x * rational_adelic_character q y`,
    (GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC
       [`z1:(A->complex)->complex`; `a1:(A->bool)->(num->A->bool)#(num->A->
         bool)->bool`;
        `z2:(A->complex)->complex`; `a2:(A->bool)->(num->A->bool)#(num->A->
          bool)->bool`] THEN
      REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS] THEN
      CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[rational_adelic_character] THEN STRIP_TAC) THEN
    (MP_TAC(ISPEC `q:A ring` COMPLEX_EMBEDDINGS_SING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`)) THEN
    (SUBGOAL_THEN
       `!a P. a IN ring_carrier(finite_adele_ring(ring_of_integers q)) /\
              prime_ideal (ring_of_integers q) P /\ ~(P =
                {ring_0(ring_of_integers q)})
              ==> (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
                  ring_carrier(fraction_ring(adic_completion_ring
                    (ring_of_integers q) P))`
       ASSUME_TAC THENL
       [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product] THEN
         SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!a. a IN ring_carrier(finite_adele_ring(ring_of_integers q))
            ==> FINITE {p | prime_ideal (ring_of_integers q) p /\
                            ~(p = {ring_0(ring_of_integers q)}) /\
                            ~(padic_standard_character q p
                               ((a:(A->bool)->(num->A->bool)#(num->A->bool)->
                                 bool) p) = Cx(&1))}`
       ASSUME_TAC THENL
       [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
          FINITE_SUBSET)) THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        ASM_SMT_TAC[PADIC_STANDARD_CHARACTER_INTEGRAL];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
       `cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character q p
                (ring_add (finite_adele_ring (ring_of_integers (q:A ring))) a1
                  a2 p)) =
        cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character (q:A ring) p ((a1:(A->bool)->(num->A->
            bool)#(num->A->bool)->bool) p)) *
        cproduct {p | prime_ideal (ring_of_integers q) p /\
                      ~(p = {ring_0(ring_of_integers q)})}
          (\p. padic_standard_character (q:A ring) p ((a2:(A->bool)->(num->A->
            bool)#(num->A->bool)->bool) p))`
       SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `cproduct {p | prime_ideal (ring_of_integers q) p /\
                        ~(p = {ring_0(ring_of_integers q)})}
            (\p. padic_standard_character (q:A ring) p ((a1:(A->bool)->(num->A->
              bool)#(num->A->bool)->bool) p) *
                 padic_standard_character (q:A ring) p ((a2:(A->bool)->(num->A->
                   bool)#(num->A->bool)->bool) p))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CPRODUCT_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
          REPEAT STRIP_TAC THEN REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION;
            IN_ELIM_THM] THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LOCAL_ADD THEN ASM_SMT_TAC[];
          REWRITE_TAC[cproduct] THEN
          MATCH_MP_TAC(MATCH_MP ITERATE_OP_GEN MONOIDAL_COMPLEX_MUL) THEN
          REWRITE_TAC[support; NEUTRAL_COMPLEX_MUL; IN_ELIM_THM; GSYM
            CONJ_ASSOC] THEN
          ASM_SIMP_TAC[]];
        ALL_TAC]) THEN
    (ASM_REWRITE_TAC[CPRODUCT_SING; INFINITE_ADELE_RING; RESTRICTION; IN_SING;
                     NOT_IN_EMPTY]
      THEN
      REWRITE_TAC[RE_ADD; CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD;
        COMPLEX_MUL_AC])) in
  let ARCH_CONT = prove
   (`!(q:A ring). number_field q /\ subfield_generated q {} = q
    ==> continuous_map (infinite_adele_topology q,euclidean)
         (\z. cproduct (complex_embeddings q)
                (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(z g)))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `q:A ring` COMPLEX_EMBEDDINGS_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    ASM_REWRITE_TAC[CPRODUCT_SING; infinite_adele_topology] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
    SUBGOAL_THEN
     `(\z:(A->complex)->complex. cexp(Cx(&2 * pi) * ii * Cx(Re(z g0)))) =
      (cexp o (\w. (Cx(&2 * pi) * ii) * (Cx o Re) w)) o (\z. z g0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `euclidean:complex topology` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`(\g. euclidean):(A->complex)->complex topology`;
                     `{g0:A->complex}`; `g0:A->complex`]
       CONTINUOUS_MAP_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY];
      MP_TAC(ISPECL [`cexp o (\w. (Cx(&2 * pi) * ii) * (Cx o Re) w)`;
                     `(:complex)`] CONTINUOUS_MAP_EUCLIDEAN) THEN
      REWRITE_TAC[SUBTOPOLOGY_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      REWRITE_TAC[ETA_AX; CONTINUOUS_ON_CX_RE]]) in
  let FIN_CONT = prove
   (`!(q:A ring). number_field q /\ subfield_generated q {} = q
    ==> continuous_map (finite_adele_topology (ring_of_integers q),euclidean)
         (\a. cproduct {p | prime_ideal (ring_of_integers q) p /\
                            ~(p = {ring_0(ring_of_integers q)})}
                (\p. padic_standard_character q p (a p)))`,
    (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `dedekind_domain(ring_of_integers(q:A ring))` ASSUME_TAC
        THENL
       [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS]; ALL_TAC] THEN
      SUBGOAL_THEN
       `!a P. a IN ring_carrier(finite_adele_ring(ring_of_integers q)) /\
              prime_ideal (ring_of_integers q) P /\ ~(P =
                {ring_0(ring_of_integers q)})
              ==> (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P IN
                  ring_carrier(fraction_ring(adic_completion_ring
                    (ring_of_integers (q:A ring)) P))`
       ASSUME_TAC THENL
       [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; cartesian_product] THEN
         SMT_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPEC `ring_of_integers(q:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
      REWRITE_TAC[subring_of] THEN STRIP_TAC) THEN
    (SUBGOAL_THEN
       `!a i. a IN ring_carrier(finite_adele_ring(ring_of_integers q)) /\
              i IN integral_finite_adeles(ring_of_integers q)
              ==> cproduct {p | prime_ideal (ring_of_integers q) p /\
                                ~(p = {ring_0(ring_of_integers q)})}
                    (\p. padic_standard_character q p
                          (ring_add (finite_adele_ring(ring_of_integers q)) a i
                            p)) =
                  cproduct {p | prime_ideal (ring_of_integers q) p /\
                                ~(p = {ring_0(ring_of_integers q)})}
                    (\p. padic_standard_character (q:A ring) p
                          ((a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
                            p))`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN
        REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
        REWRITE_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM] THEN
          ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(i:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
          ring_carrier(finite_adele_ring(ring_of_integers (q:A ring)))`
        ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
        W(MP_TAC o PART_MATCH (lhand o rand) LOCAL_ADD o lhand o snd) THEN
        ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC(COMPLEX_RING `y = Cx(&1) ==> x * y = x`) THEN
        MATCH_MP_TAC PADIC_STANDARD_CHARACTER_INTEGRAL THEN ASM_REWRITE_TAC[]
          THEN
        UNDISCH_TAC
         `(i:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
          integral_finite_adeles(ring_of_integers (q:A ring))` THEN
        REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM]
          THEN
        ASM_SMT_TAC[];
        ALL_TAC]) THEN
    (REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
      X_GEN_TAC `u:complex->bool` THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN
      ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; IN_ELIM_THM] THEN
      X_GEN_TAC `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        STRIP_TAC THEN
      EXISTS_TAC
       `left_coset (ring_additive_group(finite_adele_ring(ring_of_integers (q:A
         ring))))
         (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool)
         (integral_finite_adeles(ring_of_integers q))`) THEN
    (CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`ring_additive_group(finite_adele_ring(ring_of_integers(q:A ring)))`;
                       `finite_adele_topology(ring_of_integers(q:A ring))`;
                       `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
                       `integral_finite_adeles(ring_of_integers(q:A ring))`]
          OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
        ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
        ASM_SIMP_TAC[OPEN_IN_INTEGRAL_FINITE_ADELES; RING_ADDITIVE_GROUP] THEN
        MP_TAC(ISPEC `ring_of_integers(q:A ring)`
          TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
        ASM_SIMP_TAC[TOPOLOGICAL_RING_ADDITIVE_GROUP];
        ALL_TAC]) THEN
    (CONJ_TAC THENL
       [REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; RING_ADDITIVE_GROUP] THEN
        EXISTS_TAC `ring_0(finite_adele_ring(ring_of_integers(q:A ring)))` THEN
        ASM_SIMP_TAC[RING_ADD_RZERO];
        ALL_TAC]) THEN
    (REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE;
      RING_ADDITIVE_GROUP;
                  IN_ELIM_THM] THEN
      X_GEN_TAC `i:(A->bool)->(num->A->bool)#(num->A->bool)->bool` THEN
        DISCH_TAC THEN
      SUBGOAL_THEN
       `(i:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
        ring_carrier(finite_adele_ring(ring_of_integers (q:A ring)))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[RING_ADD]])) in
  let CHAR_CONT = prove
   (`!(q:A ring). number_field q /\ subfield_generated q {} = q
    ==> continuous_map (adele_topology q,euclidean) (rational_adelic_character
      q)`,
    (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `rational_adelic_character (q:A ring) =
        (\x. ring_mul complex_ring (FST x) (SND x)) o
        (\x. ((\z. cproduct (complex_embeddings q)
                     (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(z g))))) o FST) x,
             ((\a. cproduct {p | prime_ideal (ring_of_integers q) p /\
                                 ~(p = {ring_0(ring_of_integers q)})}
                     (\p. padic_standard_character q p (a p))) o SND) x)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM;
         rational_adelic_character;
                    COMPLEX_RING_CLAUSES];
        ALL_TAC]) THEN
    (MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `prod_topology (euclidean:complex topology) (euclidean:complex
        topology)` THEN
      CONJ_TAC THENL
       [ALL_TAC; MP_TAC TOPOLOGICAL_RING_COMPLEX_RING THEN
         SIMP_TAC[topological_ring]]) THEN
    (REWRITE_TAC[CONTINUOUS_MAP_PAIRED; adele_topology; ETA_AX] THEN CONJ_TAC
      THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `infinite_adele_topology (q:A ring)` THEN
        ASM_SIMP_TAC[CONTINUOUS_MAP_FST; ARCH_CONT];
        ALL_TAC]) THEN
    (MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `finite_adele_topology (ring_of_integers (q:A ring))` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_SND; FIN_CONT])) in
  let ARCH_CONST = prove
   (`!(q:A ring) t r.
    FINITE(complex_embeddings q) /\
    (!g. g IN complex_embeddings q ==> g t = Cx r)
    ==> cproduct (complex_embeddings q)
          (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(infinite_adele_map q t g)))) =
        cexp(Cx(&2 * pi * r * &(CARD(complex_embeddings q))) * ii)`,
    REPEAT STRIP_TAC THEN
    (TRANS_TAC EQ_TRANS `cproduct (complex_embeddings (q:A ring)) (\g.
      cexp(Cx(&2 * pi * r) * ii))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[infinite_adele_map; RESTRICTION; RE_CX] THEN
        AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
          ALL_TAC]) THEN
    ASM_SIMP_TAC[CPRODUCT_CONST; GSYM CEXP_N] THEN
    (AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING)) in
  let PRIME_SUBFIELD = prove
   (`!k:A ring. number_field k
    ==> number_field (subfield_generated k {}) /\
        subfield_generated (subfield_generated k {}) {} =
        subfield_generated k {}`,
    SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED;
      SUBFIELD_GENERATED_IDEMPOT]) in
  let SUBFIELD_INCL = prove
   (`!k:A ring s. ring_homomorphism(subfield_generated k s,k) I`,
    REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]) in
  let TRACE_VALUE = prove
   (`!(q:A ring) (k:A ring) n.
    number_field q /\ field_extension(q,k) I /\ ~(n = 0)
    ==> ?c. c IN ring_carrier q /\
            !g. g IN complex_embeddings q
                ==> g(algebra_trace(q,k) I c) =
                    Cx(&(extension_degree(q,k) I) * inv(&n))`,
    REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `field(q:A ring)` ASSUME_TAC THENL
      [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_unit (q:A ring) (ring_of_num q n)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN DISCH_TAC THEN
        MP_TAC(ISPEC `q:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
          ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
        REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
        DISCH_THEN(X_CHOOSE_THEN `g0:A->complex` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(MP_TAC o AP_TERM `g0:A->complex`) THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
          th;
                                          MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        ASM_REWRITE_TAC[COMPLEX_RING_OF_NUM; COMPLEX_RING_CLAUSES; CX_INJ;
          REAL_OF_NUM_EQ]; ALL_TAC]) THEN
    EXISTS_TAC `ring_inv (q:A ring) (ring_of_num q n)` THEN
    (SUBGOAL_THEN `ring_inv (q:A ring) (ring_of_num q n) IN ring_carrier q`
      ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_UNIT_INV; ring_unit]; ALL_TAC]) THEN
    (CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (X_GEN_TAC `g:A->complex` THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM]
      THEN STRIP_TAC) THEN
    (MP_TAC(ISPECL [`I:A->A`; `q:A ring`; `k:A ring`; `ring_inv (q:A ring)
      (ring_of_num q n)`]
        ALGEBRA_TRACE_NORM_BASE) THEN ASM_SIMP_TAC[RING_INV; I_THM] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th])) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_INV th;
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th; RING_OF_NUM; RING_INV;
          COMPLEX_RING_OF_NUM; COMPLEX_RING_INV;
        COMPLEX_RING_CLAUSES; CX_MUL; CX_INV])) in
  let NONTRIVIAL = prove
   (`!k:A ring. number_field k
    ==> ?x. x IN ring_carrier(adele_ring k) /\ ~(standard_adelic_character k x =
      Cx(&1))`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    (SUBGOAL_THEN `field_extension(q,k) (I:A->A)` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
         NUMBER_FIELD_IMP_FIELD]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_homomorphism(q,k) (I:A->A)` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN REWRITE_TAC[SUBFIELD_INCL]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_carrier q SUBSET ring_carrier (k:A ring)` ASSUME_TAC
      THENL
       [EXPAND_TAC "q" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
         ALL_TAC]) THEN
    (SUBGOAL_THEN `~(extension_degree(q,k) (I:A->A) = 0)` ASSUME_TAC THENL
       [MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN MP_TAC(ISPEC
         `k:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[HAS_SIZE_0]; ALL_TAC]) THEN
    (MP_TAC(ISPEC `k:A ring` PRIME_SUBFIELD) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC) THEN
    (SUBGOAL_THEN `FINITE(complex_embeddings(q:A ring)) /\
      ~(CARD(complex_embeddings q) = 0)` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS; CARD_EQ_0;
         COMPLEX_EMBEDDINGS_NONEMPTY]; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`q:A ring`; `k:A ring`;
        `2 * CARD(complex_embeddings(q:A ring)) * extension_degree(q,k) (I:A->
          A)`] TRACE_VALUE) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN DISCH_THEN(X_CHOOSE_THEN `c:A`
        STRIP_ASSUME_TAC)) THEN
    (SUBGOAL_THEN `(c:A) IN ring_carrier k /\ ring_0 (q:A ring) IN ring_carrier
      k` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `ring_carrier q SUBSET ring_carrier (k:A ring)` THEN
         REWRITE_TAC[SUBSET] THEN
        DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
          ASM_REWRITE_TAC[RING_0]; ALL_TAC]) THEN
    EXISTS_TAC `(infinite_adele_map k (c:A), finite_adele_map (ring_of_integers
      k,k) I (ring_0 (q:A ring)))` THEN
    (SUBGOAL_THEN `adele_map k (c:A) IN ring_carrier(adele_ring k) /\
                    adele_map k (ring_0 (q:A ring)) IN ring_carrier(adele_ring
                      k)` MP_TAC THENL
       [MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
        ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
          FORALL_IN_IMAGE] THEN
        STRIP_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[]) THEN
    (REWRITE_TAC[standard_adelic_character] THEN ASM_REWRITE_TAC[]) THEN
    (MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `c:A`]
      ADELIC_TRACE_PRINCIPAL) THEN
      MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `ring_0 (q:A ring)`]
        ADELIC_TRACE_PRINCIPAL) THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[adelic_trace; adele_map; PAIR_EQ] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2]))) THEN
    REWRITE_TAC[rational_adelic_character] THEN
    (MP_TAC(ISPECL [`q:A ring`; `algebra_trace(q,k) (I:A->A) c`;
        `&(extension_degree(q,k) (I:A->A)) * inv(&(2 *
          CARD(complex_embeddings(q:A ring)) * extension_degree(q,k) I))`]
        ARCH_CONST) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC) THEN
    (SUBGOAL_THEN `algebra_trace(q,k) (I:A->A) (ring_0 q) = ring_0 q` SUBST1_TAC
      THENL
       [MP_TAC(ISPECL [`I:A->A`; `q:A ring`; `k:A ring`; `ring_0 (q:A ring)`]
         ALGEBRA_TRACE_NORM_BASE) THEN
        ASM_SIMP_TAC[RING_0; I_THM; RING_MUL_RZERO; RING_OF_NUM]; ALL_TAC]) THEN
    (SUBGOAL_THEN `cproduct (complex_embeddings q)
         (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(infinite_adele_map (q:A ring)
           (ring_0 q) g)))) = Cx(&1)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`q:A ring`; `ring_0 (q:A ring)`; `&0`] ARCH_CONST) THEN
         ANTS_TAC THENL
         [CONJ_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[complex_embeddings;
           IN_ELIM_THM] THEN
            MESON_TAC[RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES]]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO;
          COMPLEX_MUL_LZERO; CEXP_0]; ALL_TAC]) THEN
    (MP_TAC(ISPECL [`q:A ring`; `ring_0 (q:A ring)`]
      RATIONAL_ADELIC_CHARACTER_PRINCIPAL) THEN
      ASM_REWRITE_TAC[RING_0; adele_map; rational_adelic_character;
        COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC) THEN
    (SUBGOAL_THEN `&2 * pi * (&(extension_degree(q,k) (I:A->A)) * inv(&(2 *
      CARD(complex_embeddings(q:A ring)) *
          extension_degree(q,k) I))) * &(CARD(complex_embeddings q)) = pi`
            SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC `~(extension_degree(q,k) (I:A->A) = 0)` THEN UNDISCH_TAC
          `~(CARD(complex_embeddings(q:A ring)) = 0)` THEN
        REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD; ALL_TAC])
          THEN
    (REWRITE_TAC[COMPLEX_MUL_RID; ONCE_REWRITE_RULE[COMPLEX_MUL_SYM] CEXP_II_PI]
      THEN
      REWRITE_TAC[GSYM CX_NEG; CX_INJ] THEN REAL_ARITH_TAC)) in
  prove
   (`!k:A ring.
    number_field k
    ==> adelic_additive_character k (standard_adelic_character k) /\
        ?x. x IN ring_carrier(adele_ring k) /\
            ~(standard_adelic_character k x = Cx(&1))`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NONTRIVIAL] THEN
    (SUBGOAL_THEN `standard_adelic_character (k:A ring) =
         rational_adelic_character (subfield_generated k {}) o
         adelic_trace (subfield_generated k {},k) I` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; standard_adelic_character]; ALL_TAC])
         THEN
    REWRITE_TAC[adelic_additive_character; o_THM] THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    (SUBGOAL_THEN `ring_homomorphism(q,k) (I:A->A)` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN REWRITE_TAC[SUBFIELD_INCL]; ALL_TAC]) THEN
    (MP_TAC(ISPEC `k:A ring` PRIME_SUBFIELD) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC) THEN
    (SUBGOAL_THEN `!x. x IN ring_carrier(adele_ring k)
                        ==> adelic_trace(q,k) (I:A->A) x IN
                          ring_carrier(adele_ring q)` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`]
         ADELIC_TRACE_CONTINUOUS) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
        ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE];
          ALL_TAC]) THEN
    (SUBGOAL_THEN `!a. a IN ring_carrier k
                        ==> rational_adelic_character q (adelic_trace(q,k)
                          (I:A->A) (adele_map k a)) = Cx(&1)`
       ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_TRACE_PRINCIPAL] THEN
        MATCH_MP_TAC RATIONAL_ADELIC_CHARACTER_PRINCIPAL THEN
          ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]; ALL_TAC]) THEN
    (REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_TRACE_ADD] THEN
        MATCH_MP_TAC CHAR_ADELE_ADD THEN ASM_SIMP_TAC[];
        MP_TAC(ISPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
          ASM_REWRITE_TAC[ring_monomorphism] THEN
        DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_0];
        FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `adele_topology (q:A
          ring)` THEN
        ASM_SIMP_TAC[ADELIC_TRACE_CONTINUOUS; CHAR_CONT]]));;

let STANDARD_LOCAL_CHARACTER_RATIONAL =
  let CP1 = prove
   (`!(f:A->complex) s a c.
    a IN s /\ f a = c /\ (!x. x IN s /\ ~(x = a) ==> f x = Cx(&1))
    ==> cproduct s f = c`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `cproduct {a:A} f` THEN
    (CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_SUPERSET THEN REWRITE_TAC[SING_SUBSET;
                                                        EMPTY_SUBSET; IN_SING;
                                                        NOT_IN_EMPTY]
         THEN ASM_MESON_TAC[];
        ASM_REWRITE_TAC[CPRODUCT_SING]])) in
  let Z0 = prove
   (`!r:A ring. ring_0(fraction_ring r) IN
    IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
    GEN_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_0(r:A ring)` THEN
    REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `{a | ring_regular (r:A ring) a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])) in
  let LOCAL_POINT = prove
   (`!(k:A ring) p y.
    prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0(ring_of_integers k)}) /\
    y IN ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers k)
      p))
    ==> (ring_0(infinite_adele_ring k),
         RESTRICTION {P | prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0(ring_of_integers k)})}
          (\P. if P = p then y
               else ring_0(fraction_ring(adic_completion_ring (ring_of_integers
                 k) P))))
        IN ring_carrier(adele_ring k)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0] THEN
    REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM] THEN
    (CONJ_TAC THENL
       [REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
        X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_0];
        MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:A->bool}` THEN
        REWRITE_TAC[FINITE_SING; SUBSET; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `P:A->bool`
          THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_CASES_TAC `P:A->bool = p` THEN
          ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[TAUT `~(a /\ b /\ ~c) <=> a /\ b ==> c`] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[Z0]])) in
  let HOM_IMAGE = prove
   (`!r s (f:A->B) x.
    ring_homomorphism(r,s) f /\ x IN IMAGE f (ring_carrier r)
    ==> x IN ring_carrier s`,
    REWRITE_TAC[ring_homomorphism; SUBSET] THEN MESON_TAC[]) in
  let COPRIME_IN = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\ ~(l1 = 0) /\ coprime(l1,l2) /\
    ring_of_num q l1 IN p /\ ring_of_num q l2 IN p
    ==> F`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let VAL_DIVIDES = prove
   (`!(q:A ring) p l n m.
    number_field q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ ~(m = 0) /\
    &n * dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l) <=
    dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
    ==> l EXP n divides m`,
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
      [REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC]) THEN
    (X_GEN_TAC `m:num` THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
      ASSUME_TAC THENL
      [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC])
        THEN
    (SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0(q:A ring)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
      [ASM_REWRITE_TAC[GSYM RING_OF_NUM_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ring_of_num q k IN ring_carrier(ring_of_integers q:A
      ring)`
      ASSUME_TAC THENL
      [GEN_TAC THEN MP_TAC(ISPECL [`ring_of_integers q:A ring`; `k:num`]
         RING_OF_NUM) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> ~(ring_of_num q k = ring_0(q:A ring))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
      `!k. ~(k = 0)
           ==> (ring_of_num q k IN p <=>
                &0 < dedekind_valuation (ring_of_integers q,q) I p
                       (ring_of_num q k:A))` ASSUME_TAC THENL
      [REPEAT STRIP_TAC THEN
       MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
         `p:A->bool`; `ring_of_num q k:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
       ASM_SIMP_TAC[I_THM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l:A)`
      ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m:A)`
      ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LTE_TRANS THEN
       EXISTS_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                     (ring_of_num q l:A)` THEN
       ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_MUL THEN
       ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_of_num q m IN (p:A->bool)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `l divides m` MP_TAC THENL
      [ASM_MESON_TAC[COPRIME_IN; PRIME_COPRIME_EQ; PRIME_IMP_NZ];
       ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    (REWRITE_TAC[EXP] THEN
     MATCH_MP_TAC(NUMBER_RULE `d divides x ==> (l:num) * d divides l * x`)) THEN
    (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q l:A) <=
                  dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q (l * m1))` THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
       `p:A->bool`; `ring_of_num q l:A`; `ring_of_num q m1:A`]
       DEDEKIND_VALUATION_MUL) THEN
     ASM_SIMP_TAC[RING_OF_NUM; GSYM RING_OF_NUM_MUL] THEN
     REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC)) in
  let PADIC_INTEGRAL_RATIONAL = prove
   (`!(q:A ring) p l c n.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    finite_adele_map (ring_of_integers q,q) I
     (ring_div q (ring_of_int q c) (ring_pow q (ring_of_num q l) n)) p
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> integer(real_of_int c / &l pow n)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPLICATE_TAC 6 DISCH_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ~(m = 0) /\
          &n * dedekind_valuation (ring_of_integers q,q) I p
                 (ring_of_num q l:A) <=
          dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
          ==> integer(&m / &l pow n)` ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `l EXP n divides m` MP_TAC THENL
       [ASM_MESON_TAC[VAL_DIVIDES]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `&(l EXP n * k) / &l pow n = &k`
       (fun th -> REWRITE_TAC[th; INTEGER_CLOSED]) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) ==> (a * k) / a = k`) THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV; RING_POW;
                 RING_OF_INT; RING_OF_NUM] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `c:int` INT_IMAGE)
      THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; int_of_num_th; int_neg_th]
      THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG; INTEGER_NEG] THEN
    REWRITE_TAC[GSYM real_div] THEN
    (ASM_CASES_TAC `m = 0` THENL
      [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; INTEGER_CLOSED]; ALL_TAC]) THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_POW;
                 DEDEKIND_VALUATION_NEG] THEN
    INT_ARITH_TAC) in
  let PRIME_UNIQUE = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\
    prime l1 /\ ring_of_num q l1 IN p /\
    prime l2 /\ ring_of_num q l2 IN p
    ==> l1 = l2`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(l1:num,l2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DISTINCT_PRIME_COPRIME]; ALL_TAC] THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let SC_LEMMA1 = prove
   (`!(q:A ring) x x' y y'.
    field q /\ x IN ring_carrier q /\ x' IN ring_carrier q /\
    y IN ring_carrier q /\ y' IN ring_carrier q /\
    ~(y = ring_0 q) /\ ~(y' = ring_0 q)
    ==> ring_sub q (ring_div q x y) (ring_div q x' y') =
        ring_div q (ring_sub q (ring_mul q x y') (ring_mul q x' y))
                   (ring_mul q y y')`,
    FIELD_TAC) in
  let SC_LEMMA2 = prove
   (`!(r:C ring) x y z.
    x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
    ==> ring_sub r y z = ring_sub r (ring_sub r x z) (ring_sub r x y)`,
    RING_TAC) in
  let SC_LEMMA3 = prove
   (`!(r:B ring) (s:C ring) t y z.
    ring_homomorphism(r,s) t /\ y IN ring_carrier s /\
    z IN ring_carrier s /\
    (?x. x IN ring_carrier s /\
         ring_sub s x y IN IMAGE t (ring_carrier r) /\
         ring_sub s x z IN IMAGE t (ring_carrier r))
    ==> ring_sub s y z IN IMAGE t (ring_carrier r)`,
    (REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)
          (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)))))))) THEN
    EXISTS_TAC `ring_sub r w u:B` THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
      th]) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    (MATCH_MP_TAC SC_LEMMA2 THEN ASM_REWRITE_TAC[])) in
  let PADIC_STANDARD_CHARACTER_EQ = prove
   (`!(q:A ring) p l a n x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    x IN ring_carrier(fraction_ring
            (adic_completion_ring (ring_of_integers q) p)) /\
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
     (finite_adele_map (ring_of_integers q,q) I
       (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x =
        cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int a / &l pow n))`,
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(ring_pow q (ring_of_num q l) k = ring_0 (q:A ring))`
       ASSUME_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC])
                       THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB)) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!X:A. finite_adele_map (ring_of_integers q,q) I X p =
              fraction_field_map (ring_of_integers q,q) I
               (fraction_ring(adic_completion_ring (ring_of_integers q) p))
               (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {a | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   a} o
                adic_completion_ring_map (ring_of_integers q) p) X`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
       [GEN_TAC THEN REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]
         THEN
        ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (REWRITE_TAC[padic_standard_character; LET_DEF; LET_END_DEF] THEN
      ASM_REWRITE_TAC[]) THEN
    SUBGOAL_THEN `(@l'. prime l' /\ ring_of_num q l' IN (p:A->bool)) = l`
       (fun th -> REWRITE_TAC[th]) THENL
    [MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `l':num` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ASM_SMT_TAC[PRIME_UNIQUE];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);
    MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `c:complex` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ALL_TAC;
        DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`a:int`; `n:num`] THEN
        ASM_REWRITE_TAC[]]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `n':num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    (REWRITE_TAC[CEXP_EQ] THEN
      EXISTS_TAC `real_of_int a / &l pow n - real_of_int a' / &l pow n'`) THEN
    (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CX_MUL; CX_SUB] THEN CONV_TAC
      COMPLEX_RING]) THEN
    MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`;
                     `a * &(l EXP n') - a' * &(l EXP n):int`; `n + n':num`]
             PADIC_INTEGRAL_RATIONAL) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
       `ring_div q (ring_of_int q (a * &(l EXP n') - a' * &(l EXP n)))
          (ring_pow q (ring_of_num q l) (n + n')) =
        ring_sub q (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l)
          n))
         (ring_div q (ring_of_int q a') (ring_pow q (ring_of_num q l) n')):A`
       SUBST1_TAC THENL
    [(ASM_SIMP_TAC[SC_LEMMA1; RING_OF_INT; RING_POW; RING_OF_NUM] THEN
      ASM_SIMP_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
                   RING_OF_NUM_EXP; RING_POW_ADD; RING_OF_NUM]);
    ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_POW;
                   RING_OF_NUM] THEN
    MATCH_MP_TAC SC_LEMMA3 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_DIV; RING_OF_INT;
                    RING_POW; RING_OF_NUM]];
    (MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_POW_ADD;
                  GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD
       `~((u:real) = &0) /\ ~(w = &0) ==> (a * w - b * u) / (u * w) = a / u - b
         / w`) THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]]]) in
  let PRIME_EXISTS = prove
   (`!(q:A ring) p.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)})
    ==> ?l. prime l /\ ring_of_num q l IN p`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
        ALL_TAC]) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[ring_of_integers; SUBRING_GENERATED]) THEN
      ASM_REWRITE_TAC[ring_of_integers]) THEN
    (DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]) THEN
    (MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET] THEN
      MESON_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED])) in
  let PADIC_STANDARD_CHARACTER_INTEGRAL = prove
   (`!(q:A ring) p x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    x IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC))
        THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `&0:int`;
         `0`; rand(lhs w)] PADIC_STANDARD_CHARACTER_EQ)) THEN
    (REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1; COMPLEX_MUL_RZERO; CEXP_0]
      THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; ring_pow; ring_div;
                   RING_INV_1; RING_MUL_LZERO; RING_1; RING_0] THEN
    ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0)
      ths)) THEN
    (FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP HOM_IMAGE (CONJ
        (find (can (MATCH_MP RING_HOMOMORPHISM_FRACTIONATE o K th) o concl)
          [th]) th)))
       ORELSE ALL_TAC) THEN
    ASM_SMT_TAC[HOM_IMAGE; RING_SUB_RZERO]) in
  let QP0 = prove
   (`subfield_generated rational_field {} = rational_field`,
    (* Library/rational_field.ml *)
    ACCEPT_TAC SUBFIELD_GENERATED_RATIONAL_FIELD_EMPTY) in
  let QPRIME = prove
   (`subfield_generated rational_field {} =
     rational_field`,
    GEN_REWRITE_TAC RAND_CONV [GSYM QP0] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_SUBSET_EQ THEN
    REWRITE_TAC[FIELD_RATIONAL_FIELD; EMPTY_SUBSET; SING_SUBSET] THEN
    REWRITE_TAC[QP0; RING_0]) in
  prove
   (`!p. prime_ideal (ring_of_integers rational_field) p /\
    ~(p = {ring_0(ring_of_integers rational_field)})
    ==> !y. y IN ring_carrier(fraction_ring
                  (adic_completion_ring (ring_of_integers rational_field) p))
            ==> standard_local_character rational_field p y =
                padic_standard_character rational_field p y`,
    GEN_TAC THEN
    STRIP_TAC THEN
    GEN_TAC THEN
    DISCH_TAC THEN
    REWRITE_TAC[standard_local_character; standard_adelic_character; QPRIME]
      THEN
    ASM_SIMP_TAC[ADELIC_TRACE_RATIONAL; NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
      LOCAL_POINT] THEN
    REWRITE_TAC[rational_adelic_character] THEN
    (SUBGOAL_THEN
       `cproduct (complex_embeddings rational_field)
         (\g. cexp(Cx(&2 * pi) * ii * Cx(Re(ring_0(infinite_adele_ring
           rational_field) g)))) = Cx(&1)`
       SUBST1_TAC THENL
       [MATCH_MP_TAC CPRODUCT_EQ_1 THEN
        SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION_DEFINED; RE_CX;
          COMPLEX_MUL_RZERO; CEXP_0];
        ALL_TAC]) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC CP1 THEN
    EXISTS_TAC `p:real->bool` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RESTRICTION] THEN
    (X_GEN_TAC `P:real->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (MATCH_MP_TAC PADIC_STANDARD_CHARACTER_INTEGRAL THEN
      ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; QPRIME; Z0]));;

(* standard_local_character k p y = 1 for y in the integers of the
   completion. *)
let STANDARD_LOCAL_CHARACTER_EQ_ONE_OF_INTEGRAL =
  let HOM_IMAGE = prove
   (`!r s (f:A->B) x.
    ring_homomorphism(r,s) f /\ x IN IMAGE f (ring_carrier r)
    ==> x IN ring_carrier s`,
    REWRITE_TAC[ring_homomorphism; SUBSET] THEN MESON_TAC[]) in
  let COPRIME_IN = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\ ~(l1 = 0) /\ coprime(l1,l2) /\
    ring_of_num q l1 IN p /\ ring_of_num q l2 IN p
    ==> F`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let VAL_DIVIDES = prove
   (`!(q:A ring) p l n m.
    number_field q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\ ~(m = 0) /\
    &n * dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l) <=
    dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
    ==> l EXP n divides m`,
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
      [REWRITE_TAC[EXP; DIVIDES_1]; ALL_TAC]) THEN
    (X_GEN_TAC `m:num` THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
     ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
      ASSUME_TAC THENL
      [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC])
        THEN
    (SUBGOAL_THEN `ring_0(ring_of_integers q) = ring_0(q:A ring)`
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
      [ASM_REWRITE_TAC[GSYM RING_OF_NUM_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ring_of_num q k IN ring_carrier(ring_of_integers q:A
      ring)`
      ASSUME_TAC THENL
      [GEN_TAC THEN MP_TAC(ISPECL [`ring_of_integers q:A ring`; `k:num`]
         RING_OF_NUM) THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(k = 0) ==> ~(ring_of_num q k = ring_0(q:A ring))`
      ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO];
        ALL_TAC]) THEN
    (SUBGOAL_THEN
      `!k. ~(k = 0)
           ==> (ring_of_num q k IN p <=>
                &0 < dedekind_valuation (ring_of_integers q,q) I p
                       (ring_of_num q k:A))` ASSUME_TAC THENL
      [REPEAT STRIP_TAC THEN
       MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
         `p:A->bool`; `ring_of_num q k:A`] DEDEKIND_VALUATION_PRIME_IDEAL) THEN
       ASM_SIMP_TAC[I_THM]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q l:A)`
      ASSUME_TAC THENL [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `&0 < dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m:A)`
      ASSUME_TAC THENL
      [MATCH_MP_TAC INT_LTE_TRANS THEN
       EXISTS_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                     (ring_of_num q l:A)` THEN
       ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INT_LT_MUL THEN
       ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_0]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_of_num q m IN (p:A->bool)` ASSUME_TAC THENL
      [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN `(l:num) divides m` MP_TAC THENL
      [ASM_MESON_TAC[COPRIME_IN; PRIME_COPRIME_EQ; PRIME_IMP_NZ];
       ALL_TAC]) THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:num` SUBST_ALL_TAC o REWRITE_RULE[divides])
      THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
    (REWRITE_TAC[EXP] THEN
     MATCH_MP_TAC(NUMBER_RULE `d divides x ==> (l:num) * d divides l * x`)) THEN
    (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    UNDISCH_TAC `&(SUC n) * dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q l:A) <=
                  dedekind_valuation (ring_of_integers q,q) I p
                   (ring_of_num q (l * m1))` THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
       `p:A->bool`; `ring_of_num q l:A`; `ring_of_num q m1:A`]
       DEDEKIND_VALUATION_MUL) THEN
     ASM_SIMP_TAC[RING_OF_NUM; GSYM RING_OF_NUM_MUL] THEN
     REWRITE_TAC[GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC)) in
  let PADIC_INTEGRAL_RATIONAL = prove
   (`!(q:A ring) p l c n.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    finite_adele_map (ring_of_integers q,q) I
     (ring_div q (ring_of_int q c) (ring_pow q (ring_of_num q l) n)) p
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> integer(real_of_int c / &l pow n)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    REPLICATE_TAC 6 DISCH_TAC THEN
    MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `!k. ring_of_num q k = ring_0 (q:A ring) <=> k = 0` ASSUME_TAC
      THENL
     [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(ring_of_integers q,q) (I:A->A)`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[field_of_fractions; ring_monomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!m. ~(m = 0) /\
          &n * dedekind_valuation (ring_of_integers q,q) I p
                 (ring_of_num q l:A) <=
          dedekind_valuation (ring_of_integers q,q) I p (ring_of_num q m)
          ==> integer(&m / &l pow n)` ASSUME_TAC THENL
     [X_GEN_TAC `m:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `l EXP n divides m` MP_TAC THENL
       [ASM_MESON_TAC[VAL_DIVIDES]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC o REWRITE_RULE[divides]) THEN
      SUBGOAL_THEN `&(l EXP n * k) / &l pow n = &k`
       (fun th -> REWRITE_TAC[th; INTEGER_CLOSED]) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
      MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) ==> (a * k) / a = k`) THEN
      ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FIELD_INTEGRAL; RING_DIV; RING_POW;
                 RING_OF_INT; RING_OF_NUM] THEN
    DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC) (SPEC `c:int` INT_IMAGE)
      THEN
    REWRITE_TAC[RING_OF_INT_OF_NUM; RING_OF_INT_NEG; int_of_num_th; int_neg_th]
      THEN
    REWRITE_TAC[real_div; REAL_MUL_LNEG; INTEGER_NEG] THEN
    REWRITE_TAC[GSYM real_div] THEN
    (ASM_CASES_TAC `m = 0` THENL
      [ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; INTEGER_CLOSED]; ALL_TAC]) THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN
    ASM_SIMP_TAC[FIELD_DIV_EQ_0; RING_NEG_EQ_0; RING_NEG; RING_POW; RING_OF_NUM;
                 INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 DEDEKIND_VALUATION_DIV; DEDEKIND_VALUATION_POW;
                 DEDEKIND_VALUATION_NEG] THEN
    INT_ARITH_TAC) in
  let PRIME_UNIQUE = prove
   (`!(q:A ring) p l1 l2.
    prime_ideal (ring_of_integers q) p /\
    prime l1 /\ ring_of_num q l1 IN p /\
    prime l2 /\ ring_of_num q l2 IN p
    ==> l1 = l2`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `coprime(l1:num,l2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[DISTINCT_PRIME_COPRIME]; ALL_TAC] THEN
    MP_TAC(SPECL [`l1:num`; `l2:num`] BEZOUT_ADD_STRONG) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`d:num`; `u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[NUMBER_RULE
       `coprime(a:num,b) /\ d divides a /\ d divides b ==> d = 1`];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_PROPER_IDEAL) THEN
    REWRITE_TAC[PROPER_IDEAL_ALT] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_of_num (ring_of_integers q) = ring_of_num (q:A ring)`
     ASSUME_TAC THENL
     [REWRITE_TAC[ring_of_integers; RING_OF_NUM_SUBRING_GENERATED]; ALL_TAC]
       THEN
    SUBGOAL_THEN `ring_1(ring_of_integers q:A ring) IN p` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_1(ring_of_integers q:A ring) =
        ring_sub (ring_of_integers q)
         (ring_mul (ring_of_integers q) (ring_of_num q l1)
           (ring_of_num (ring_of_integers q) u))
         (ring_mul (ring_of_integers q) (ring_of_num q l2)
           (ring_of_num (ring_of_integers q) v))`
       SUBST1_TAC THENL
       [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
        REWRITE_TAC[GSYM RING_OF_NUM_MUL] THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_1] THEN
        SIMP_TAC[RING_OF_NUM; RING_1; RING_RULE
         `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                    ==> ring_sub r (ring_add r x y) x = y`];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[] THEN FIRST_ASSUM(SUBST1_TAC o SYM) THEN
        REWRITE_TAC[RING_OF_NUM]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(p = ring_carrier(ring_of_integers q:A ring))` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z = ring_mul (ring_of_integers q) (ring_1(ring_of_integers q))
                        (z:A)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_LID];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]) in
  let SC_LEMMA1 = prove
   (`!(q:A ring) x x' y y'.
    field q /\ x IN ring_carrier q /\ x' IN ring_carrier q /\
    y IN ring_carrier q /\ y' IN ring_carrier q /\
    ~(y = ring_0 q) /\ ~(y' = ring_0 q)
    ==> ring_sub q (ring_div q x y) (ring_div q x' y') =
        ring_div q (ring_sub q (ring_mul q x y') (ring_mul q x' y))
                   (ring_mul q y y')`,
    FIELD_TAC) in
  let SC_LEMMA2 = prove
   (`!(r:C ring) x y z.
    x IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
    ==> ring_sub r y z = ring_sub r (ring_sub r x z) (ring_sub r x y)`,
    RING_TAC) in
  let SC_LEMMA3 = prove
   (`!(r:B ring) (s:C ring) t y z.
    ring_homomorphism(r,s) t /\ y IN ring_carrier s /\
    z IN ring_carrier s /\
    (?x. x IN ring_carrier s /\
         ring_sub s x y IN IMAGE t (ring_carrier r) /\
         ring_sub s x z IN IMAGE t (ring_carrier r))
    ==> ring_sub s y z IN IMAGE t (ring_carrier r)`,
    (REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:C` (CONJUNCTS_THEN2
        ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC)
          (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC)))))))) THEN
    EXISTS_TAC `ring_sub r w u:B` THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[RING_SUB; MATCH_MP RING_HOMOMORPHISM_SUB
      th]) THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl))) THEN
    (MATCH_MP_TAC SC_LEMMA2 THEN ASM_REWRITE_TAC[])) in
  let PADIC_STANDARD_CHARACTER_EQ = prove
   (`!(q:A ring) p l a n x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    prime l /\ ring_of_num q l IN p /\
    x IN ring_carrier(fraction_ring
            (adic_completion_ring (ring_of_integers q) p)) /\
    ring_sub (fraction_ring(adic_completion_ring (ring_of_integers q) p)) x
     (finite_adele_map (ring_of_integers q,q) I
       (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l) n)) p)
    IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x =
        cexp(--(Cx(&2 * pi) * ii) * Cx(real_of_int a / &l pow n))`,
    (REPEAT GEN_TAC THEN STRIP_TAC) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC]) THEN
    (SUBGOAL_THEN `!k. ~(ring_pow q (ring_of_num q l) k = ring_0 (q:A ring))`
       ASSUME_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_OF_NUM; RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC])
                       THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB)) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (SUBGOAL_THEN
       `!X:A. finite_adele_map (ring_of_integers q,q) I X p =
              fraction_field_map (ring_of_integers q,q) I
               (fraction_ring(adic_completion_ring (ring_of_integers q) p))
               (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
                 {a | ring_regular (adic_completion_ring (ring_of_integers q) p)
                   a} o
                adic_completion_ring_map (ring_of_integers q) p) X`
       (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
       [GEN_TAC THEN REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM]
         THEN
        ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    (REWRITE_TAC[padic_standard_character; LET_DEF; LET_END_DEF] THEN
      ASM_REWRITE_TAC[]) THEN
    SUBGOAL_THEN `(@l'. prime l' /\ ring_of_num q l' IN (p:A->bool)) = l`
       (fun th -> REWRITE_TAC[th]) THENL
    [MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `l':num` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ASM_SMT_TAC[PRIME_UNIQUE];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);
    MATCH_MP_TAC SELECT_UNIQUE THEN
    (X_GEN_TAC `c:complex` THEN REWRITE_TAC[] THEN
      EQ_TAC THENL
       [ALL_TAC;
        DISCH_THEN SUBST1_TAC THEN MAP_EVERY EXISTS_TAC [`a:int`; `n:num`] THEN
        ASM_REWRITE_TAC[]]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a':int` (X_CHOOSE_THEN `n':num`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
    (REWRITE_TAC[CEXP_EQ] THEN
      EXISTS_TAC `real_of_int a / &l pow n - real_of_int a' / &l pow n'`) THEN
    (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[CX_MUL; CX_SUB] THEN CONV_TAC
      COMPLEX_RING]) THEN
    MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`;
                     `a * &(l EXP n') - a' * &(l EXP n):int`; `n + n':num`]
             PADIC_INTEGRAL_RATIONAL) THEN
    ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
       `ring_div q (ring_of_int q (a * &(l EXP n') - a' * &(l EXP n)))
          (ring_pow q (ring_of_num q l) (n + n')) =
        ring_sub q (ring_div q (ring_of_int q a) (ring_pow q (ring_of_num q l)
          n))
         (ring_div q (ring_of_int q a') (ring_pow q (ring_of_num q l) n')):A`
       SUBST1_TAC THENL
    [(ASM_SIMP_TAC[SC_LEMMA1; RING_OF_INT; RING_POW; RING_OF_NUM] THEN
      ASM_SIMP_TAC[RING_OF_INT_SUB; RING_OF_INT_MUL; RING_OF_INT_OF_NUM;
                   RING_OF_NUM_EXP; RING_POW_ADD; RING_OF_NUM]);
    ASM_SIMP_TAC[RING_DIV; RING_OF_INT; RING_POW;
                   RING_OF_NUM] THEN
    MATCH_MP_TAC SC_LEMMA3 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_DIV; RING_OF_INT;
                    RING_POW; RING_OF_NUM]];
    (MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC) THEN
    REWRITE_TAC[int_sub_th; int_mul_th; int_of_num_th; REAL_POW_ADD;
                  GSYM REAL_OF_NUM_POW] THEN
    MATCH_MP_TAC(REAL_FIELD
       `~((u:real) = &0) /\ ~(w = &0) ==> (a * w - b * u) / (u * w) = a / u - b
         / w`) THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ]]]) in
  let PRIME_EXISTS = prove
   (`!(q:A ring) p.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\ ~(p = {ring_0(ring_of_integers q)})
    ==> ?l. prime l /\ ring_of_num q l IN p`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`]
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD; number_field];
        ALL_TAC]) THEN
    (RULE_ASSUM_TAC(REWRITE_RULE[ring_of_integers; SUBRING_GENERATED]) THEN
      ASM_REWRITE_TAC[ring_of_integers]) THEN
    (DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `l:num` THEN ASM_REWRITE_TAC[]) THEN
    (MATCH_MP_TAC IDEAL_GENERATED_INC THEN
      REWRITE_TAC[IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET] THEN
      MESON_TAC[RING_OF_NUM; RING_OF_NUM_SUBRING_GENERATED])) in
  let PADIC_STANDARD_CHARACTER_INTEGRAL = prove
   (`!(q:A ring) p x.
    number_field q /\ subfield_generated q {} = q /\
    prime_ideal (ring_of_integers q) p /\
    ~(p = {ring_0(ring_of_integers q)}) /\
    x IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
              {b | ring_regular (adic_completion_ring (ring_of_integers q) p)
                     b})
             (ring_carrier(adic_completion_ring (ring_of_integers q) p))
    ==> padic_standard_character q p x = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    (MP_TAC(ISPECL [`q:A ring`; `p:A->bool`] PRIME_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC))
        THEN
    W(fun (_,w) -> MP_TAC(ISPECL [`q:A ring`; `p:A->bool`; `l:num`; `&0:int`;
         `0`; rand(lhs w)] PADIC_STANDARD_CHARACTER_EQ)) THEN
    (REWRITE_TAC[int_of_num_th; real_pow; REAL_DIV_1; COMPLEX_MUL_RZERO; CEXP_0]
      THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) THEN
    (MP_TAC(SPEC `q:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    (FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [number_field]) THEN STRIP_TAC)
      THEN
    (MP_TAC(ISPECL [`ring_of_integers q:A ring`; `q:A ring`; `I:A->A`;
                     `p:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    (SUBGOAL_THEN
       `ring_homomorphism(adic_completion_ring (ring_of_integers q) p,
          fraction_ring(adic_completion_ring (ring_of_integers q) p))
         (ring_fractionate (adic_completion_ring (ring_of_integers q) p)
           {b | ring_regular (adic_completion_ring (ring_of_integers (q:A ring))
             p)
                  b})` ASSUME_TAC THENL
       [SIMP_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
                 RING_MULTSYS_REGULAR]; ALL_TAC]) THEN
    (REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[RING_OF_INT_OF_NUM; RING_OF_NUM_0; ring_pow; ring_div;
                   RING_INV_1; RING_MUL_LZERO; RING_1; RING_0] THEN
    ASSUM_LIST(fun ths -> REWRITE_TAC(mapfilter (MATCH_MP RING_HOMOMORPHISM_0)
      ths)) THEN
    (FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP HOM_IMAGE (CONJ
        (find (can (MATCH_MP RING_HOMOMORPHISM_FRACTIONATE o K th) o concl)
          [th]) th)))
       ORELSE ALL_TAC) THEN
    ASM_SMT_TAC[HOM_IMAGE; RING_SUB_RZERO]) in
  let Z0 = prove
   (`!r:A ring. ring_0(fraction_ring r) IN
    IMAGE (ring_fractionate r {a | ring_regular r a}) (ring_carrier r)`,
    GEN_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_0(r:A ring)` THEN
    REWRITE_TAC[RING_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `{a | ring_regular (r:A ring) a}`]
      RING_HOMOMORPHISM_FRACTIONATE) THEN
    REWRITE_TAC[RING_MULTSYS_REGULAR; GSYM fraction_ring] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th])) in
  let lemma_data = prove
   (`!k:A ring l:B ring h p P.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P
          ==> dedekind_domain(ring_of_integers k) /\
              dedekind_domain(ring_of_integers l) /\
              ring_monomorphism(ring_of_integers k,ring_of_integers l) h /\
              ~(P = {ring_0(ring_of_integers l)}) /\
              {x | x IN ring_carrier(ring_of_integers k) /\ h x IN P} = p /\
              ~(residue_degree (ring_of_integers k,ring_of_integers l) h P =
                0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      NUMBER_FIELD_ADIC_COMPLETION_DATA) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p = {ring_0(ring_of_integers k:A ring)})` THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      SMT_TAC[]]) in
  let lemma_tint = prove
   (`!k:A ring l:B ring h p P y.
          number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
          prime_ideal (ring_of_integers k) p /\
          ~(p = {ring_0(ring_of_integers k)}) /\
          prime_ideal (ring_of_integers l) P /\ IMAGE h p SUBSET P /\
          y IN IMAGE (ring_fractionate
                       (adic_completion_ring (ring_of_integers l) P)
                       {a | ring_regular
                             (adic_completion_ring (ring_of_integers l) P) a})
                     (ring_carrier(adic_completion_ring (ring_of_integers l) P))
          ==> algebra_trace
               (fraction_ring(adic_completion_ring (ring_of_integers k) p),
                fraction_ring(adic_completion_ring (ring_of_integers l) P))
               (adic_completion_field_hom
                 (ring_of_integers k,ring_of_integers l) h p P) y IN
              IMAGE (ring_fractionate
                      (adic_completion_ring (ring_of_integers k) p)
                      {a | ring_regular
                            (adic_completion_ring (ring_of_integers k) p) a})
                    (ring_carrier
                      (adic_completion_ring (ring_of_integers k) p))`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`; `P:B->bool`]
      lemma_data) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                   `h:A->B`; `P:B->bool`; `p:A->bool`;
                   `x:num->B->bool`]
      DEDEKIND_ADIC_COMPLETION_TRACE_NORM_INTEGRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MESON_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]) in
  prove
   (`!(k:A ring) p y.
     number_field k /\ prime_ideal (ring_of_integers k) p /\
     ~(p = {ring_0(ring_of_integers k)}) /\
     y IN IMAGE (ring_fractionate (adic_completion_ring (ring_of_integers k) p)
                 {b | ring_regular (adic_completion_ring (ring_of_integers k) p)
                        b})
                (ring_carrier(adic_completion_ring (ring_of_integers k) p))
     ==> standard_local_character k p y = Cx(&1)`,
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[standard_local_character; standard_adelic_character] THEN
    SUBGOAL_THEN
     `number_field (subfield_generated (k:A ring) {}) /\
      subfield_generated (subfield_generated k {}) {} =
      subfield_generated k {}`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED;
                   SUBFIELD_GENERATED_IDEMPOT];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(subfield_generated (k:A ring) {},k)
        I`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
      REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION];
      ALL_TAC] THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    REWRITE_TAC[adelic_trace; rational_adelic_character] THEN
    MATCH_MP_TAC(COMPLEX_RING `x = Cx(&1) /\ y = Cx(&1) ==> x * y = Cx(&1)`)
        THEN
    CONJ_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; INFINITE_ADELE_RING] THEN
      SUBGOAL_THEN
       `vsum (ring_homomorphism_extensions (q,k,complex_ring) ((I:A->A),g))
             (RESTRICTION (complex_embeddings (k:A ring)) (\g. Cx(&0))) =
        Cx(&0)`
      SUBST1_TAC THENL
       [SUBGOAL_THEN
         `ring_homomorphism_extensions (q,k,complex_ring) ((I:A->A),g) SUBSET
          complex_embeddings (k:A ring)`
        ASSUME_TAC THENL
         [REWRITE_TAC[SUBSET; ring_homomorphism_extensions; complex_embeddings;
                      IN_ELIM_THM] THEN
          MESON_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        REWRITE_TAC[RE_CX; COMPLEX_MUL_RZERO; CEXP_0]];
      X_GEN_TAC `p':A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
      MATCH_MP_TAC PADIC_STANDARD_CHARACTER_INTEGRAL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN
      REWRITE_TAC[SUBRING_ADIC_COMPLETION_INTEGERS; IN_ELIM_THM] THEN
      X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`q:A ring`; `k:A ring`; `I:A->A`; `p':A->bool`;
                    `P:A->bool`] lemma_data) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MATCH_MP_TAC lemma_tint THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[Z0]]);;

let STANDARD_ADELIC_CHARACTER_INFINITE =
  let COMPLEX_EMBEDDINGS_SING = prove
   (`!(q:A ring).
    number_field q /\ subfield_generated q {} = q
    ==> ?g0. complex_embeddings q = {g0}`,
    (REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
      EXISTS_TAC `g0:A->complex`) THEN
    (REWRITE_TAC[EXTENSION; IN_SING; NOT_IN_EMPTY] THEN X_GEN_TAC `g:A->complex` THEN
      EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
      DISCH_TAC) THEN
    (UNDISCH_TAC `(g0:A->complex) IN complex_embeddings q` THEN
      UNDISCH_TAC `(g:A->complex) IN complex_embeddings q` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL] THEN
      REPEAT STRIP_TAC) THEN
    (REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN ring_carrier q` THENL [ALL_TAC; ASM_MESON_TAC[]])
        THEN
    (MP_TAC(ISPECL [`g:A->complex`; `g0:A->complex`; `q:A ring`; `complex_ring`;
                     `{}:A->bool`]
                       RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[IN_SING; NOT_IN_EMPTY]) THEN
    (ANTS_TAC THENL
       [ASM_MESON_TAC[NUMBER_FIELD_IMP_FIELD];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]])) in
  let PRIME_SUBFIELD = prove
   (`!k:A ring. number_field k
    ==> number_field (subfield_generated k {}) /\
        subfield_generated (subfield_generated k {}) {} =
        subfield_generated k {}`,
    SIMP_TAC[NUMBER_FIELD_SUBFIELD_GENERATED; SUBFIELD_GENERATED;
      SUBFIELD_GENERATED_IDEMPOT]) in
  let SUBFIELD_INCL = prove
   (`!k:A ring s. ring_homomorphism(subfield_generated k s,k) I`,
    REPEAT GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[I_DEF; RING_HOMOMORPHISM_INCLUSION]) in
  let ADELE_MAP_0 = prove
   (`!r:A ring. number_field r
       ==> infinite_adele_map r (ring_0 r) = ring_0(infinite_adele_ring r) /\
           finite_adele_map (ring_of_integers r,r) I (ring_0 r) =
           ring_0(finite_adele_ring(ring_of_integers r))`,
    GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_MONOMORPHISM_ADELE_MAP) THEN
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0 o CONJUNCT1) THEN
    REWRITE_TAC[adele_map; adele_ring; PROD_RING; PAIR_EQ]) in
  prove
   (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> standard_adelic_character k
          (z,ring_0(finite_adele_ring(ring_of_integers k))) =
         cexp(Cx(&2 * pi) * ii *
              Cx(sum (complex_embeddings k) (\g. Re(z g))))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[standard_adelic_character] THEN
    ABBREV_TAC `q = subfield_generated (k:A ring) {}` THEN
    (SUBGOAL_THEN `field_extension(q,k) (I:A->A)` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
         NUMBER_FIELD_IMP_FIELD]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_homomorphism(q,k) (I:A->A)` ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN REWRITE_TAC[SUBFIELD_INCL]; ALL_TAC]) THEN
    (SUBGOAL_THEN `ring_carrier q SUBSET ring_carrier (k:A ring)` ASSUME_TAC
      THENL
       [EXPAND_TAC "q" THEN REWRITE_TAC[RING_CARRIER_SUBFIELD_GENERATED_SUBSET];
         ALL_TAC]) THEN
    (SUBGOAL_THEN `~(extension_degree(q,k) (I:A->A) = 0)` ASSUME_TAC THENL
       [MP_TAC(ISPEC `k:A ring` COMPLEX_EMBEDDINGS_HAS_SIZE) THEN MP_TAC(ISPEC
         `k:A ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[HAS_SIZE_0]; ALL_TAC]) THEN
    (MP_TAC(ISPEC `k:A ring` PRIME_SUBFIELD) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC) THEN
    SUBGOAL_THEN
     `SND(adelic_trace (q,k) (I:A->A)
           (z,ring_0(finite_adele_ring(ring_of_integers k)))) =
      ring_0(finite_adele_ring(ring_of_integers q))`
     ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `SND(adelic_trace (q,k) (I:A->A) (adele_map k (ring_0 k)))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[adele_map; ADELE_MAP_0] THEN
        REWRITE_TAC[adelic_trace; FST; SND];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ADELIC_TRACE_PRINCIPAL; RING_0] THEN
      SUBGOAL_THEN `algebra_trace(q,k) (I:A->A) (ring_0 k) = ring_0 q`
       SUBST1_TAC THENL
       [SUBGOAL_THEN `ring_0 (k:A ring) = ring_0 q` SUBST1_TAC THENL
         [UNDISCH_TAC `subfield_generated k {} = (q:A ring)` THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[SUBFIELD_GENERATED];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`I:A->A`; `q:A ring`; `k:A ring`; `ring_0 (q:A ring)`]
         ALGEBRA_TRACE_NORM_BASE) THEN
        ASM_SIMP_TAC[RING_0; I_THM; RING_MUL_RZERO; RING_OF_NUM];
        ASM_SIMP_TAC[adele_map; ADELE_MAP_0; SND]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `cproduct {p | prime_ideal (ring_of_integers q) p /\
                    ~(p = {ring_0(ring_of_integers q)})}
        (\p. padic_standard_character q p
              (ring_0(finite_adele_ring(ring_of_integers (q:A ring))) p)) =
      Cx(&1)`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`q:A ring`; `ring_0 (q:A ring)`]
        RATIONAL_ADELIC_CHARACTER_PRINCIPAL) THEN
      ASM_SIMP_TAC[RING_0; adele_map; ADELE_MAP_0] THEN
      REWRITE_TAC[rational_adelic_character] THEN
      SUBGOAL_THEN
       `cproduct (complex_embeddings q)
          (\g. cexp(Cx(&2 * pi) * ii *
                    Cx(Re(ring_0(infinite_adele_ring (q:A ring)) g)))) =
        Cx(&1)`
       (fun th -> REWRITE_TAC[th; COMPLEX_MUL_LID]) THEN
      MATCH_MP_TAC CPRODUCT_EQ_1 THEN
      SIMP_TAC[INFINITE_ADELE_RING; RESTRICTION; COMPLEX_VEC_0; RE_CX;
               COMPLEX_MUL_RZERO; CEXP_0];
      ALL_TAC] THEN
    MP_TAC(ISPEC `q:A ring` COMPLEX_EMBEDDINGS_SING) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g0:A->complex`) THEN
    SUBGOAL_THEN
     `ring_homomorphism_extensions (q,k,complex_ring) (I:A->A,g0) =
      complex_embeddings k`
     ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; ring_homomorphism_extensions; complex_embeddings;
                  IN_ELIM_THM; I_THM] THEN
      X_GEN_TAC `f:A->complex` THEN EQ_TAC THENL [MESON_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `RESTRICTION (ring_carrier q) (f:A->complex) IN
                    complex_embeddings q` MP_TAC THENL
       [REWRITE_TAC[complex_embeddings; IN_ELIM_THM;
                    RESTRICTION_IN_EXTENSIONAL] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_EQ THEN
        EXISTS_TAC `(f:A->complex) o (I:A->A)` THEN
        SIMP_TAC[RESTRICTION; o_THM; I_THM] THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE];
        ASM_REWRITE_TAC[IN_SING;
                        NOT_IN_EMPTY] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        SIMP_TAC[RESTRICTION]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `adelic_trace (q,k) (I:A->A)
        (z,ring_0(finite_adele_ring(ring_of_integers k))) =
      (FST(adelic_trace (q,k) (I:A->A)
            (z,ring_0(finite_adele_ring(ring_of_integers k)))),
       ring_0(finite_adele_ring(ring_of_integers q)))`
     SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
      REWRITE_TAC[PAIR];
      ALL_TAC] THEN
    REWRITE_TAC[rational_adelic_character] THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RID; CPRODUCT_SING] THEN BETA_TAC THEN
    ASM_REWRITE_TAC[adelic_trace; FST; RESTRICTION; IN_SING; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[RE_VSUM; FINITE_COMPLEX_EMBEDDINGS]);;

let STANDARD_ADELIC_CHARACTER_COMPLEX_EMBEDDING = prove
 (`!(k:A ring) g w.
     number_field k /\ g IN complex_embeddings k /\
     ~(RESTRICTION (ring_carrier k) (cnj o g) = g)
     ==> standard_adelic_character k
          (RESTRICTION (complex_embeddings k)
            (\h. if h = g then w
                 else if h = RESTRICTION (ring_carrier k) (cnj o g)
                 then cnj w else Cx(&0)),
           ring_0(finite_adele_ring(ring_of_integers k))) =
         cexp(Cx(&2 * pi) * ii * Cx(&2 * Re w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `RESTRICTION (complex_embeddings k)
      (\h. if h = g then w
           else if h = RESTRICTION (ring_carrier k) (cnj o g)
           then cnj w else Cx(&0)):(A->complex)->complex`]
   STANDARD_ADELIC_CHARACTER_INFINITE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
                RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV] THEN
    X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
    ASM_CASES_TAC `h:A->complex = g` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC
     `h = RESTRICTION (ring_carrier k) (cnj o (g:A->complex))` THEN
    ASM_SIMP_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ; CNJ_CNJ] THEN
    SUBGOAL_THEN
     `~(RESTRICTION (ring_carrier k) (cnj o h) = (g:A->complex)) /\
      ~(RESTRICTION (ring_carrier k) (cnj o h) =
        RESTRICTION (ring_carrier k) (cnj o (g:A->complex)))`
     (fun th -> REWRITE_TAC[th; CNJ_CX]) THEN
    ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ];
    DISCH_THEN SUBST1_TAC THEN
    REPEAT AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS
     `sum (complex_embeddings k)
        (\h:A->complex. (if h = g then Re w else &0) +
                        (if h = RESTRICTION (ring_carrier k) (cnj o g)
                         then Re w else &0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `h:A->complex` THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
      ASM_CASES_TAC `h:A->complex = g` THEN
      ASM_REWRITE_TAC[RE_CX; RE_CNJ; REAL_ADD_LID; REAL_ADD_RID] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[RE_CX; RE_CNJ; REAL_ADD_LID; REAL_ADD_RID];
      ASM_SIMP_TAC[SUM_ADD; FINITE_COMPLEX_EMBEDDINGS; SUM_DELTA;
                   COMPLEX_EMBEDDINGS_CNJ] THEN
      REAL_ARITH_TAC]]);;
