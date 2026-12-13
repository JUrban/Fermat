(* ========================================================================= *)
(* The tame field of level e inside an algebraic closure of Q_p.             *)
(*                                                                           *)
(* The setting is that of hopfkummer.ml and localfield_kummer.ml: c is an    *)
(* algebraically closed field, algebraic over Q_p along h, and g is a        *)
(* nonarchimedean absolute value of c whose unit ball is the integral        *)
(* closure of Z_p. The inertia consists of the t in Gal(c/Q_p) with          *)
(* g(t y - y) < 1 on the unit ball; Ou, the inertia-fixed part of the unit   *)
(* ball, is a discrete valuation ring with uniformizer p                     *)
(* (PADIC_INERTIA_FIXED_INTEGERS). Let e be prime to p and z0^e = p.         *)
(*                                                                           *)
(* The representatives. The roots of unity of order prime to p, with 0,      *)
(* represent every residue of the unit ball exactly once                     *)
(* (PADIC_ROOTS_OF_UNITY_RESIDUE_INJECTIVE,                                  *)
(* PADIC_UNIT_BALL_RESIDUE_REPRESENTATIVE), there are infinitely many of     *)
(* them, the residue field is perfect and has no Artin-Schreier extension,   *)
(* and the inertia is the pointwise stabilizer of these roots of unity       *)
(* (PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY).                                  *)
(*                                                                           *)
(* The tame field M = Frac(Ou)(z0). The elements u z0^i (u fixed by the      *)
(* inertia, i < e) have pairwise different absolute values, so the powers of *)
(* z0 below e are a basis of M over Frac(Ou), the absolute values of M are   *)
(* the integral powers of g(z0) (PADIC_TAME_VALUE_GROUP), and the unit ball  *)
(* Om of M is a discrete valuation ring with uniformizer z0, free over Ou on *)
(* these powers (PADIC_TAME_INTEGERS, PADIC_TAME_INTEGERS_BASIS). M is the   *)
(* fixed field of the inertia elements that fix z0 (PADIC_TAME_FIXED_FIELD), *)
(* by the Galois correspondence of an algebraic closure, and it holds the    *)
(* p-th roots of unity when p - 1 divides e                                  *)
(* (PADIC_TAME_PTH_ROOTS_OF_UNITY). An inertia element multiplies z0 by an   *)
(* e-th root of unity; this character is multiplicative and onto             *)
(* (PADIC_TAME_CHARACTER, _MUL, _ONTO), and some Frobenius element fixes z0  *)
(* (PADIC_TAME_FROBENIUS).                                                   *)
(*                                                                           *)
(* Finite levels. For a finite set s the field N = M(s) is the fixed field   *)
(* of the inertia elements fixing z0 and s (PADIC_TAME_LEVEL_FIXED_FIELD);   *)
(* N is finite over M (PADIC_TAME_LEVEL_EXTENSION), its absolute values      *)
(* form a discrete group, so its unit ball Os is a discrete valuation ring;  *)
(* Os is the integral closure of Om in N and so free of finite rank over Om, *)
(* with the same residues as Om (PADIC_TAME_LEVEL_INTEGERS, by               *)
(* INTEGRAL_CLOSURE_FREE_BASIS of dvrextension.ml in the form for subfields  *)
(* of one field, INTEGRAL_CLOSURE_FREE_BASIS_SUBFIELDS), and finitely many   *)
(* inertia elements fixing z0 represent their action on N                    *)
(* (PADIC_TAME_LEVEL_FINITE_INDEX). A finite subset of c generates a finite  *)
(* extension of Q_p, whose unit ball is a complete discrete valuation ring   *)
(* in which p is a unit times a power of a uniformizer                       *)
(* (PADIC_FINITE_SUBSET_FINITE_EXTENSION, PADIC_FINITE_SUBFIELD_INTEGERS).   *)
(*                                                                           *)
(* The first section holds lemmas on absolute values of general use.         *)
(* ========================================================================= *)
(* Pruned for this repository: 52 of the 53 theorems of this file are kept.  *)

let padic_tame_level_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/hopfkummer.ml";;
type_invention_error := false;;
needs "FLT/localfield_twistkummer.ml";;
type_invention_error := true;;

let padic_tame_level_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Two absolute values with the same unit ball order the elements in the     *)
(* same way (ABSOLUTE_VALUE_SAME_UNIT_BALL_LE). In a finite sum whose        *)
(* nonzero terms have pairwise different nonarchimedean absolute values,     *)
(* every term is bounded by the sum, and the sum has the absolute value of   *)
(* one of its nonzero terms or is 0                                          *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT_MAX). If the d-th        *)
(* powers of the absolute values of the fixed elements of the unit ball are  *)
(* powers of one g(q0) < 1, then these elements are the products of a power  *)
(* of one of them and an element of absolute value 1                         *)
(* (FIXED_UNIT_BALL_DISCRETE): the hypothesis of FIXED_UNIT_BALL_DVR.        *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_SAME_UNIT_BALL_LE = prove
 (`!(k:A ring) f g.
        field k /\ absolute_value k f /\ absolute_value k g /\
        (!x. x IN ring_carrier k ==> (f x <= &1 <=> g x <= &1))
        ==> !x y. x IN ring_carrier k /\ y IN ring_carrier k
                  ==> (f x <= f y <=> g x <= g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `y:A = ring_0 k` THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`] ABSOLUTE_VALUE_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `x:A`] ABSOLUTE_VALUE_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->real`; `x:A`] ABSOLUTE_VALUE_POS) THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `x:A`] ABSOLUTE_VALUE_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A->real`; `x:A`] ABSOLUTE_VALUE_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k x y:A IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_div k x y:A`) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV] THEN
  SUBGOAL_THEN `&0 < (f:A->real) y /\ &0 < (g:A->real) y`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]);;

let NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT_MAX = prove
 (`!(k:A ring) f s (a:K->A).
        field k /\ nonarchimedean_absolute_value k f /\ FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier k) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\ ~(a i = ring_0 k)
               ==> ~(f(a i) = f(a j)))
        ==> (!i. i IN s ==> f(a i) <= f(ring_sum k s a)) /\
            (f(ring_sum k s a) = &0 \/
             ?j. j IN s /\ ~(a j = ring_0 k) /\
                 f(ring_sum k s a) = f(a j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> (!i. i IN s ==> (a:K->A) i IN ring_carrier k) /\
            (!i j. i IN s /\ j IN s /\ ~(i = j) /\ ~(a i = ring_0 k)
                   ==> ~((f:A->real)(a i) = f(a j)))
            ==> (!i. i IN s ==> f(a i) <= f(ring_sum k s a)) /\
                (f(ring_sum k s a) = &0 \/
                 ?j. j IN s /\ ~(a j = ring_0 k) /\
                     f(ring_sum k s a) = f(a j))`
  (fun th -> STRIP_TAC THEN MP_TAC(SPEC `s:K->bool` th) THEN
             ASM_REWRITE_TAC[] THEN SIMP_TAC[]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; RING_SUM_CLAUSES] THEN
    ASM_MESON_TAC[ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:K`; `t:K->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; FORALL_IN_INSERT; IN_INSERT] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `b:A = ring_sum k t (a:K->A)` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_CASES_TAC `(a:K->A) x = ring_0 k` THENL
   [ASM_SIMP_TAC[RING_ADD_LZERO] THEN
    SUBGOAL_THEN `(f:A->real)(ring_0 k) = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (SUBGOAL_THEN `~((f:A->real)(a(x:K)) = f(b:A))` ASSUME_TAC THENL
    [FIRST_ASSUM(DISJ_CASES_THEN MP_TAC o check (is_disj o concl)) THENL
      [DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0];
       DISCH_THEN(X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC) THEN
       ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
     ALL_TAC] THEN
   SUBGOAL_THEN
    `(f:A->real)(ring_add k (a(x:K)) b) = max (f(a x)) (f b)`
   SUBST1_TAC THENL
    [FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
      `~(u:real = v) ==> v < u \/ u < v`)) THENL
      [ASM_SIMP_TAC[REAL_ARITH `v < u ==> max u v = u`] THEN
       MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
       ASM_SIMP_TAC[];
       ASM_SIMP_TAC[REAL_ARITH `u < v ==> max u v = v`] THEN
       SUBGOAL_THEN `ring_add k ((a:K->A) x) b = ring_add k b (a x)`
       SUBST1_TAC THENL [ASM_SIMP_TAC[RING_ADD_SYM]; ALL_TAC] THEN
       MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
       ASM_SIMP_TAC[]];
     ALL_TAC] THEN
   CONJ_TAC THENL
    [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
     X_GEN_TAC `i:K` THEN DISCH_TAC THEN
     MATCH_MP_TAC(REAL_ARITH `u <= v ==> u <= max w v`) THEN
     ASM_SIMP_TAC[];
     ALL_TAC] THEN
   DISJ2_TAC THEN
   FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
     `~(u:real = v) ==> v < u \/ u < v`)) THENL
    [EXISTS_TAC `x:K` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
     ALL_TAC] THEN
   FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (is_disj o concl)) THENL
    [DISCH_TAC THEN
     MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(a:K->A) x`]
       ABSOLUTE_VALUE_POS) THEN
     ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
     DISCH_THEN(X_CHOOSE_THEN `j:K` STRIP_ASSUME_TAC) THEN
     EXISTS_TAC `j:K` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]));;

let FIXED_UNIT_BALL_DISCRETE = prove
 (`!(c:C ring) g G q0 d.
        field c /\ nonarchimedean_absolute_value c g /\
        (!t. t IN G ==> ring_homomorphism(c,c) t) /\
        q0 IN ring_carrier c /\ (!t. t IN G ==> t q0 = q0) /\
        &0 < g q0 /\ g q0 < &1 /\ ~(d = 0) /\
        (!z. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
             (!t. t IN G ==> t z = z)
             ==> ?m. g z pow d = g q0 pow m)
        ==> ?q. q IN ring_carrier c /\ ~(q = ring_0 c) /\ g q < &1 /\
                (!t. t IN G ==> t q = q) /\
                !z. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
                    (!t. t IN G ==> t z = z)
                    ==> ?n w. w IN ring_carrier c /\ g w = &1 /\
                              ring_mul c (ring_pow c q n) w = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "q0fix") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "disc"))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  MP_TAC(ISPEC
   `\m. ?z:C. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z < &1 /\
              (!t. t IN G ==> t z = z) /\ g z pow d = g q0 pow m`
   num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`d:num`; `q0:C`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `q:C` STRIP_ASSUME_TAC) (LABEL_TAC "min"))) THEN
  EXISTS_TAC `q:C` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (g:C->real) q` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`d:num`; `(g:C->real) q`] REAL_POW_1_LT) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; real_pow; REAL_LT_REFL];
    ALL_TAC] THEN
  USE_THEN "disc" (MP_TAC o SPEC `z:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `m:num`)] THEN
  SUBGOAL_THEN
   `ring_pow c q (m DIV m1):C IN ring_carrier c /\
    ~(ring_pow c q (m DIV m1):C = ring_0 c) /\
    (g:C->real)(ring_pow c q (m DIV m1)) = g q pow (m DIV m1) /\
    (!t. t IN G
         ==> t(ring_pow c q (m DIV m1):C) = ring_pow c q (m DIV m1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y:C = ring_pow c q (m DIV m1)` THEN
  SUBGOAL_THEN
   `ring_div c z y:C IN ring_carrier c /\
    ring_mul c y (ring_div c z y):C = z /\
    (g:C->real)(ring_div c z y) pow d = g(q0:C) pow (m MOD m1) /\
    (!t. t IN G ==> t(ring_div c z y:C) = ring_div c z y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      TRANS_TAC EQ_TRANS `ring_mul c z (ring_mul c y (ring_inv c y)):C` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_AC; RING_INV];
        ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_RID]];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_DIV] THEN
      REWRITE_TAC[REAL_POW_DIV; REAL_POW_POW] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [MULT_SYM] THEN
      ASM_REWRITE_TAC[GSYM REAL_POW_POW] THEN
      MP_TAC(SPECL [`m:num`; `m1:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC
        (LAND_CONV o LAND_CONV o RAND_CONV) [CONJUNCT1 th]) THEN
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_POW] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV)
       [MULT_SYM] THEN
      MATCH_MP_TAC(REAL_FIELD `~(a = &0) ==> (a * b) / a = b`) THEN
      REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `w:C = ring_div c z y` THEN
  MAP_EVERY EXISTS_TAC [`m DIV m1`; `w:C`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (g:C->real) w` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_POS]; ALL_TAC] THEN
  ASM_CASES_TAC `m MOD m1 = 0` THENL
   [MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `d:num` THEN
    ASM_REWRITE_TAC[REAL_POW_ONE; REAL_POS; real_pow];
    ALL_TAC] THEN
  REMOVE_THEN "min" (MP_TAC o SPEC `m MOD m1`) THEN
  ASM_SIMP_TAC[DIVISION] THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  EXISTS_TAC `w:C` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_mul c y (ring_0 c):C = z` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`m MOD m1`; `(g:C->real) q0`] REAL_POW_1_LT) THEN
    MP_TAC(SPECL [`d:num`; `(g:C->real) w`] REAL_POW_LE_1) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The setting. The facts that every proof below starts from: c is a field   *)
(* of characteristic 0, Galois over Q_p; g(p) < 1; the elements of           *)
(* Gal(c/Q_p) preserve g (two absolute values with the same unit ball order  *)
(* the elements in the same way, and the normalized absolute value is        *)
(* preserved). The Galois group over Z_p is the Galois group over Q_p.       *)
(* ------------------------------------------------------------------------- *)

let PADIC_ALGEBRAIC_CLOSURE_SETTING = prove
 (`!p (c:C ring) h g.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x))
        ==> field c /\ ring_char c = 0 /\ ~(ring_1 c = ring_0 c) /\
            field_extension(padic_number_field p,c) h /\
            ring_homomorphism(padic_number_field p,c) h /\
            galois_extension(padic_number_field p,c) h /\
            absolute_value c g /\
            ~(ring_of_num c p = ring_0 c) /\
            &0 < g(ring_of_num c p) /\ g(ring_of_num c p) < &1 /\
            (!s x. s IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   x IN ring_carrier c
                   ==> s x IN ring_carrier c /\ g(s x) = g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `ring_monomorphism(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:C->C`; `x:C`] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(s:C->C) x IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_CLOSURE_NORMALIZED_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:C->real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "ball0")
     (LABEL_TAC "iso0"))))) THEN
  MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `g:C->real`]
    ABSOLUTE_VALUE_SAME_UNIT_BALL_LE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]; ALL_TAC] THEN
  SUBGOAL_THEN `(g0:C->real)((s:C->C) x) = g0 x` ASSUME_TAC THENL
   [USE_THEN "iso0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`(s:C->C) x`; `x:C`] th) THEN
    MP_TAC(SPECL [`x:C`; `(s:C->C) x`] th)) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The representatives: 0 and the roots of unity of order prime to p. Two of *)
(* them that are congruent modulo the maximal ideal {g < 1} are equal        *)
(* (PADIC_ROOTS_OF_UNITY_RESIDUE_INJECTIVE, from the same fact for the       *)
(* integral closure in an extension of Q_p;                                  *)
(* PADIC_REPRESENTATIVES_RESIDUE_INJECTIVE with 0), so by                    *)
(* PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY every element of the unit   *)
(* ball is congruent to exactly one of them. The first lemma is the          *)
(* ultrametric inequality through a third point.                             *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LT_TRANS = prove
 (`!(k:A ring) f x y z b.
        nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ z IN ring_carrier k /\
        f(ring_sub k x y) < b /\ f(ring_sub k y z) < b
        ==> f(ring_sub k x z) < b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_sub k x z:A = ring_add k (ring_sub k x y) (ring_sub k y z)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x:A) IN ring_carrier k`; `(y:A) IN ring_carrier k`;
      `(z:A) IN ring_carrier k`] THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `max ((f:A->real)(ring_sub k x y)) (f(ring_sub k y z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE THEN
    ASM_SIMP_TAC[RING_SUB];
    ASM_REAL_ARITH_TAC]);;

let PADIC_ROOTS_OF_UNITY_RESIDUE_INJECTIVE = prove
 (`!p (c:C ring) h g x y m n.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        x IN ring_carrier c /\ y IN ring_carrier c /\
        ~(p divides m) /\ ~(p divides n) /\
        ring_pow c x m = ring_1 c /\ ring_pow c y n = ring_1 c /\
        g(ring_sub c x y) < &1
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(m = 0) /\ ~(n = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) x = &1 /\ g y = &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_ROOT_OF_UNITY]; ALL_TAC] THEN
  SUBGOAL_THEN
   `integral_element (padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p) x /\
    integral_element (padic_integer_ring p,c)
     (h o padic_integer_inclusion p) y`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`));
      GSYM(MATCH_MP th (ASSUME `(y:C) IN ring_carrier c`))]) THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `{x:C | x IN ring_carrier c /\ g x < &1}`; `m * n:num`; `x:C`; `y:C`]
   PADIC_INTEGRAL_CLOSURE_ROOTS_OF_UNITY_RESIDUE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[PRIME_DIVPROD_EQ; IN_ELIM_THM; RING_SUB] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{x | integral_element (padic_integer_ring p,c)
            ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) x} =
      {x:C | x IN ring_carrier c /\ g x <= &1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER];
      ASM_SIMP_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING]];
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]]);;

let PADIC_REPRESENTATIVES_RESIDUE_INJECTIVE = prove
 (`!p (c:C ring) h g x y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        x IN ring_carrier c /\ y IN ring_carrier c /\
        (x = ring_0 c \/ ?n. ~(p divides n) /\ ring_pow c x n = ring_1 c) /\
        (y = ring_0 c \/ ?n. ~(p divides n) /\ ring_pow c y n = ring_1 c) /\
        g(ring_sub c x y) < &1
        ==> x = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z n. z IN ring_carrier c /\ ~(p divides n) /\ ring_pow c z n = ring_1 c
          ==> (g:C->real) z = &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[DIVIDES_0];
    ALL_TAC] THEN
  UNDISCH_TAC `(g:C->real)(ring_sub c x y) < &1` THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) o check (fun th ->
     is_disj(concl th) && free_in `y:C` (concl th))) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) o check (fun th ->
     is_disj(concl th))) THEN
  REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[RING_SUB_RZERO] THEN
    SUBGOAL_THEN `(g:C->real) x = &1` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REAL_ARITH_TAC];
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_0 c:C`; `y:C`]
      ABSOLUTE_VALUE_SUB) THEN
    ASM_SIMP_TAC[RING_0; RING_SUB_RZERO] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(g:C->real) y = &1` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REAL_ARITH_TAC];
    DISCH_TAC THEN
    MATCH_MP_TAC PADIC_ROOTS_OF_UNITY_RESIDUE_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `m:num`; `n:num`] THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_UNIT_BALL_RESIDUE_REPRESENTATIVE = prove
 (`!p (c:C ring) h g y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        y IN ring_carrier c /\ g y <= &1
        ==> ?!z. z IN ring_carrier c /\
                 (z = ring_0 c \/
                  ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c) /\
                 g(ring_sub c y z) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[EXISTS_UNIQUE] THEN
  SUBGOAL_THEN
   `?z:C. z IN ring_carrier c /\
          (z = ring_0 c \/
           ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c) /\
          g(ring_sub c y z) < &1`
  MP_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `y:C`]
      PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [EXISTS_TAC `ring_0 c:C` THEN ASM_SIMP_TAC[RING_0; RING_SUB_RZERO];
      EXISTS_TAC `z:C` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:C` THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  X_GEN_TAC `w:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC PADIC_REPRESENTATIVES_RESIDUE_INJECTIVE THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_LT_TRANS THEN
  EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `w:C`; `y:C`]
    ABSOLUTE_VALUE_SUB) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* More on the representatives: there are infinitely many, the residue field *)
(* is perfect (every residue is the p-th power of a representative) and has  *)
(* no Artin-Schreier extension (b^p + b = y has a representative b as a      *)
(* solution modulo the maximal ideal: c is algebraically closed). The first  *)
(* lemma is general: x^n - y^n is bounded by x - y on the unit ball.         *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_POW_LE = prove
 (`!(k:A ring) f x y n.
        field k /\ nonarchimedean_absolute_value k f /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        f x <= &1 /\ f y <= &1
        ==> f(ring_sub k (ring_pow k x n) (ring_pow k y n)) <=
            f(ring_sub k x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ring_pow; RING_SUB_REFL; RING_1] THEN
    SUBGOAL_THEN `(f:A->real)(ring_0 k) = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[ring_pow] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_mul k x (ring_pow k x n))
               (ring_mul k y (ring_pow k y n)):A =
    ring_add k (ring_mul k x (ring_sub k (ring_pow k x n) (ring_pow k y n)))
               (ring_mul k (ring_sub k x y) (ring_pow k y n))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x:A`; `n:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `y:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow k (y:A) n`,`b:A`) THEN
    SPEC_TAC(`ring_pow k (x:A) n`,`a:A`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(x:A) IN ring_carrier k`; `(y:A) IN ring_carrier k`] THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
  ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; ABSOLUTE_VALUE_MUL;
               ABSOLUTE_VALUE_POW] THEN
  SUBGOAL_THEN
   `&0 <= (f:A->real) x /\ &0 <= f y /\ &0 <= f(ring_sub k x y) /\
    &0 <= f(ring_sub k (ring_pow k x n) (ring_pow k y n))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_SUB; RING_POW];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `&1 * (f:A->real)(ring_sub k (ring_pow k x n) (ring_pow k y n))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_LID]];
    TRANS_TAC REAL_LE_TRANS `(f:A->real)(ring_sub k x y) * &1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_RID; REAL_LE_REFL]]]);;

let PADIC_ROOTS_OF_UNITY_INFINITE = prove
 (`!p (c:C ring) h.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h
        ==> INFINITE {z | z IN ring_carrier c /\
                          ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INFINITE] THEN DISCH_TAC THEN
  ABBREV_TAC
   `N = CARD {z:C | z IN ring_carrier c /\
                    ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c}` THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    REWRITE_TAC[field_extension] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      last o CONJUNCTS) THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p * N + 1`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[DIVIDES_ZERO; ADD_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{x:C | x IN ring_carrier c /\ ring_pow c x (p * N + 1) = ring_1 c}`;
    `{z:C | z IN ring_carrier c /\
            ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c}`]
   CARD_SUBSET) THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `p * N + 1` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[DIVIDES_ADD_REVR; DIVIDES_RMUL; DIVIDES_REFL; DIVIDES_ONE;
                  PRIME_1];
    SUBGOAL_THEN `N <= p * N` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `N = 1 * N`] THEN
      REWRITE_TAC[LE_MULT_RCANCEL] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ARITH_TAC]]);;

let PADIC_UNIT_BALL_RESIDUE_PTH_POWER = prove
 (`!p (c:C ring) h g y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        y IN ring_carrier c /\ g y <= &1
        ==> ?z. z IN ring_carrier c /\
                (z = ring_0 c \/
                 ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c) /\
                g(ring_sub c y (ring_pow c z p)) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `y:C`]
    PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [EXISTS_TAC `ring_0 c:C` THEN
    ASM_SIMP_TAC[RING_0; RING_POW_ZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] BEZOUT_ADD_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `a:num`
   (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `d = 1` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[prime]; ALL_TAC] THEN
  EXISTS_TAC `ring_pow c z a:C` THEN ASM_SIMP_TAC[RING_POW] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE];
    SUBGOAL_THEN `ring_pow c (ring_pow c z a) p:C = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_POW_1;
                 RING_MUL_LID]]);;

let PADIC_UNIT_BALL_RESIDUE_ARTIN_SCHREIER = prove
 (`!p (c:C ring) h g y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        y IN ring_carrier c /\ g y <= &1
        ==> ?z. z IN ring_carrier c /\
                (z = ring_0 c \/
                 ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c) /\
                g(ring_sub c (ring_add c (ring_pow c z p) z) y) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  SUBGOAL_THEN
   `?b:C. b IN ring_carrier c /\ ring_add c (ring_pow c b p) b = y`
  (X_CHOOSE_THEN `b:C` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN
     `ring_polynomial c (poly_pow c (poly_var c one) p:(1->num)->C) /\
      ring_polynomial c (poly_var c one:(1->num)->C) /\
      ring_polynomial c (poly_const c (ring_neg c y):(1->num)->C)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_POLYNOMIAL_POW; RING_POLYNOMIAL_VAR;
                   RING_POLYNOMIAL_CONST; RING_NEG];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC
     `poly_add c (poly_pow c (poly_var c one) p)
        (poly_add c (poly_var c one)
                    (poly_const c (ring_neg c y))):(1->num)->C` o
      CONJUNCT2 o GEN_REWRITE_RULE I [algebraically_closed_field]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_ADD] THEN
      SUBGOAL_THEN
       `poly_deg c (poly_add c (poly_var c one)
                      (poly_const c (ring_neg c y)):(1->num)->C) <= 1`
      ASSUME_TAC THENL
       [W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD_LE o
          lhand o snd) THEN
        ASM_SIMP_TAC[POLY_DEG_VAR; POLY_DEG_CONST] THEN ARITH_TAC;
        ALL_TAC] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) POLY_DEG_ADD o
        lhand o rand o snd) THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_ADD; POLY_DEG_VAR_POW] THEN
      ASM_ARITH_TAC;
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_SIMP_TAC[POLY_EVAL_ADD; POLY_EVAL_POW; POLY_EVAL_VAR;
                   POLY_EVAL_CONST; RING_POLYNOMIAL_ADD; RING_NEG] THEN
      MP_TAC(ISPECL [`c:C ring`; `b:C`; `p:num`] RING_POW) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`ring_pow c (b:C) p`,`a:C`) THEN
      MAP_EVERY UNDISCH_TAC
       [`(b:C) IN ring_carrier c`; `(y:C) IN ring_carrier c`] THEN
      RING_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `(g:C->real) b <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:C->real) b < g b pow p` ASSUME_TAC THENL
     [SUBGOAL_THEN `p = SUC(p - 1)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_pow] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LT_1 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c b p:C`; `b:C`]
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
    ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `b:C`]
    PADIC_UNIT_BALL_RESIDUE_REPRESENTATIVE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(?!z:C. P z) ==> (?z. P z)`)) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(g:C->real)(ring_sub c z b) < &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z:C`; `b:C`]
      ABSOLUTE_VALUE_SUB) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `z:C = ring_add c (ring_sub c z b) b` SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(b:C) IN ring_carrier c`; `(z:C) IN ring_carrier c`] THEN
      RING_TAC;
      MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `y:C`)) THEN
  SUBGOAL_THEN
   `ring_sub c (ring_add c (ring_pow c z p) z)
               (ring_add c (ring_pow c b p) b):C =
    ring_add c (ring_sub c (ring_pow c z p) (ring_pow c b p))
               (ring_sub c z b)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `b:C`; `p:num`] RING_POW) THEN
    MP_TAC(ISPECL [`c:C ring`; `z:C`; `p:num`] RING_POW) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_pow c (b:C) p`,`v:C`) THEN
    SPEC_TAC(`ring_pow c (z:C) p`,`u:C`) THEN
    MAP_EVERY UNDISCH_TAC
     [`(b:C) IN ring_carrier c`; `(z:C) IN ring_carrier c`] THEN
    RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(g:C->real)(ring_sub c z b)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_BOUND THEN
  ASM_SIMP_TAC[RING_SUB; RING_POW; REAL_LE_REFL] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_POW_LE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inertia is the pointwise stabilizer of the roots of unity of order    *)
(* prime to p in Gal(c/Q_p).                                                 *)
(* ------------------------------------------------------------------------- *)

let PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY = prove
 (`!p (c:C ring) h g t.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> ((!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) <=>
             (!z n. z IN ring_carrier c /\ ~(p divides n) /\
                    ring_pow c z n = ring_1 c
                    ==> t z = z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:C`; `n:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `t:C->C`; `z:C`; `n:num`]
      PADIC_INERTIA_ROOT_OF_UNITY_FIXED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t:C->C) y IN ring_carrier c /\ (g:C->real)(t y) = g y`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `y:C`]
    PADIC_ALGEBRAIC_CLOSURE_RESIDUE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `!u. a <= u /\ u < &1 ==> a < &1`) THEN
    EXISTS_TAC `(g:C->real) y` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:C->C) z = z` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub c ((t:C->C) y) y =
    ring_sub c (t(ring_sub c y z)) (ring_sub c y z)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:C`; `z:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r u y z:A.
        u IN ring_carrier r /\ y IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_sub r u y =
            ring_sub r (ring_sub r u z) (ring_sub r y z)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!u. a <= u /\ u < &1 ==> a < &1`) THEN
  EXISTS_TAC `(g:C->real)(ring_sub c y z)` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUB_BOUND THEN
  ASM_SIMP_TAC[RING_SUB; REAL_LE_REFL] THEN
  ASM_MESON_TAC[RING_SUB; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The root z0 of p of order e, and the tame character. z0 exists; g(z0) < 1 *)
(* and g(z0)^e = g(p) (PADIC_TAME_UNIFORMIZER_ABS). An element t of          *)
(* Gal(c/Q_p) maps z0 to a root of X^e - p, so t z0 = a z0 with a^e = 1      *)
(* (PADIC_TAME_CONJUGATE; PADIC_TAME_CHARACTER for t in the inertia); the    *)
(* inertia fixes such a, so t -> a is multiplicative on it                   *)
(* (PADIC_TAME_CHARACTER_MUL).                                               *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_UNIFORMIZER_EXISTS = prove
 (`!p (c:C ring) e.
        algebraically_closed_field c /\ ~(e = 0)
        ==> ?z0. z0 IN ring_carrier c /\ ring_pow c z0 e = ring_of_num c p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

let PADIC_TAME_UNIFORMIZER_ABS = prove
 (`!p (c:C ring) h g e z0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p
        ==> ~(e = 0) /\ ~(z0 = ring_0 c) /\ &0 < g z0 /\ g z0 < &1 /\
            g z0 pow e = g(ring_of_num c p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z0:C = ring_0 c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow c (ring_0 c:C) e = ring_of_num c p` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) z0 pow e = g(ring_of_num c p)` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_of_num c p:C`)) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`e:num`; `(g:C->real) z0`] REAL_POW_LE_1) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let PADIC_TAME_CONJUGATE = prove
 (`!p (c:C ring) h g e z0 t.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        t IN group_carrier(galois_group(padic_number_field p,c) h)
        ==> ?a. a IN ring_carrier c /\ ring_pow c a e = ring_1 c /\
                t z0 = ring_mul c a z0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(t:C->C) z0 IN ring_carrier c` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c ((t:C->C) z0) e = ring_of_num c p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`z0:C`; `e:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  EXISTS_TAC `ring_div c ((t:C->C) z0) z0` THEN
  ASM_SIMP_TAC[RING_DIV] THEN REWRITE_TAC[ring_div] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_OF_NUM];
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
                 RING_MUL_RID]]);;

let PADIC_TAME_CHARACTER = prove
 (`!p (c:C ring) h g e z0 t.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> ?a. a IN ring_carrier c /\ ring_pow c a e = ring_1 c /\
                t z0 = ring_mul c a z0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PADIC_TAME_CONJUGATE THEN
  MAP_EVERY EXISTS_TAC
   [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`] THEN
  ASM_REWRITE_TAC[]);;

let PADIC_TAME_CHARACTER_MUL = prove
 (`!p (c:C ring) h g e z0 s t a b.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        s IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (s y) y) < &1) /\
        a IN ring_carrier c /\ ring_pow c a e = ring_1 c /\
        b IN ring_carrier c /\ ring_pow c b e = ring_1 c /\
        s z0 = ring_mul c a z0 /\ t z0 = ring_mul c b z0
        ==> s(t z0) = ring_mul c (ring_mul c a b) z0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  SUBGOAL_THEN `(s:C->C) b = b` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `s:C->C`; `b:C`; `e:num`]
      PADIC_INERTIA_ROOT_OF_UNITY_FIXED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `s:C->C`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`b:C`; `z0:C`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(RING_RULE
   `!r a b z:A.
      a IN ring_carrier r /\ b IN ring_carrier r /\ z IN ring_carrier r
      ==> ring_mul r b (ring_mul r a z) = ring_mul r (ring_mul r a b) z`) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Absolute values. A nonzero inertia-fixed element has the absolute value   *)
(* of a power of p with an integral exponent (PADIC_INERTIA_FIXED_VALUE,     *)
(* from PADIC_INERTIA_FIXED_POWER_UNIT for the element or its inverse). So   *)
(* for inertia-fixed u, v and i, j < e different, the elements u z0^i and    *)
(* v z0^j have different absolute values unless u = 0                        *)
(* (PADIC_TAME_VALUES_DISTINCT): the exponents of g(z0) differ modulo e.     *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_INJ_LT_1 = prove
 (`!x m n. &0 < x /\ x < &1 /\ x pow m = x pow n ==> m = n`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `~(m < n) /\ ~(n < m) ==> m = n`) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`m:num`; `n:num`; `inv x:real`] REAL_POW_MONO_LT);
    MP_TAC(SPECL [`n:num`; `m:num`; `inv x:real`] REAL_POW_MONO_LT)] THEN
  ASM_REWRITE_TAC[REAL_POW_INV; REAL_LT_REFL] THEN
  MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]);;

let PADIC_INERTIA_FIXED_VALUE = prove
 (`!p (c:C ring) h g u.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        u IN ring_carrier c /\ ~(u = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t u = u)
        ==> ?a b. g u * g(ring_of_num c p) pow a = g(ring_of_num c p) pow b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_INERTIA_FIXED_POWER_UNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pu") THEN
  SUBGOAL_THEN
   `!w n. w IN ring_carrier c /\ (g:C->real) w = &1
          ==> g(ring_mul c (ring_pow c (ring_of_num c p) n) w) =
              g(ring_of_num c p) pow n`
  (LABEL_TAC "val") THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; RING_OF_NUM;
                 ABSOLUTE_VALUE_POW; REAL_MUL_RID];
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `(g:C->real) u <= &1 \/ &1 < g u`) THENL
   [USE_THEN "pu" (MP_TAC o SPEC `u:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`0`; `n:num`] THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `u:C`)) THEN
    USE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv c u:C IN ring_carrier c /\ ~(ring_inv c u:C = ring_0 c) /\
    (g:C->real)(ring_inv c u) = inv(g u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; ABSOLUTE_VALUE_INV];
    ALL_TAC] THEN
  USE_THEN "pu" (MP_TAC o SPEC `ring_inv c u:C`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      FIELD_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `u:C`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `0`] THEN REWRITE_TAC[real_pow] THEN
  USE_THEN "val" (MP_TAC o SPECL [`w:C`; `n:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC);;

let PADIC_TAME_VALUES_DISTINCT = prove
 (`!p (c:C ring) h g e z0 u v i j.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        u IN ring_carrier c /\ v IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t u = u) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t v = v) /\
        ~(u = ring_0 c) /\ i < e /\ j < e /\ ~(i = j)
        ==> ~(g(ring_mul c u (ring_pow c z0 i)) =
              g(ring_mul c v (ring_pow c z0 j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> t (u:C) = u` (LABEL_TAC "ufix" o EQT_INTRO) THEN
  UNDISCH_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1)
        ==> t (v:C) = v` (LABEL_TAC "vfix" o EQT_INTRO) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW; ABSOLUTE_VALUE_POW] THEN
  SUBGOAL_THEN `&0 < (g:C->real) u` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `v:C = ring_0 c` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_ENTIRE; REAL_POW_EQ_0] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `u:C`] PADIC_INERTIA_FIXED_VALUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` MP_TAC)) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `v:C`] PADIC_INERTIA_FIXED_VALUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':num` (X_CHOOSE_THEN `b':num` MP_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(g:C->real)(ring_of_num c p)`)) THEN
  REWRITE_TAC[REAL_POW_POW] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(g:C->real) z0 pow (e * b + e * a' + i) =
    g z0 pow (e * b' + e * a + j)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && type_of(lhand(concl th)) = `:real`))) THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP REAL_POW_INJ_LT_1
   (CONJ (ASSUME `&0 < (g:C->real) z0`)
         (CONJ (ASSUME `(g:C->real) z0 < &1`) th)))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\n:num. n MOD e`) THEN
  REWRITE_TAC[ARITH_RULE `e * x + e * y + z = e * (x + y) + z`] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* Fixed fields. c is Galois over Q_p, so the fixed field of the pointwise   *)
(* stabilizer of a set s in Gal(c/Q_p) is the subfield generated by Q_p and  *)
(* s (PADIC_GALOIS_STABILIZER_FIXED_FIELD, from the Galois correspondence    *)
(* FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE; no topology is needed). The        *)
(* inertia is the stabilizer of the roots of unity of order prime to p, and  *)
(* Q_p with these roots of unity generates the same field as the             *)
(* inertia-fixed integers Ou (PADIC_INERTIA_FIXED_SUBFIELD_GENERATORS). So   *)
(* the fixed field of the inertia elements that fix a set s is the field     *)
(* generated by s and Ou (PADIC_INERTIA_STABILIZER_FIXED_FIELD): for s =     *)
(* {z0} it is M = Frac(Ou)(z0), for z0 INSERT s it is N = M(s).              *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_STABILIZER_FIXED_FIELD = prove
 (`!p (c:C ring) h s x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        s SUBSET ring_carrier c /\ x IN ring_carrier c
        ==> ((!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!a. a IN s ==> t a = a)
                  ==> t x = x) <=>
             x IN ring_carrier
                   (subfield_generated c
                     (IMAGE h (ring_carrier(padic_number_field p)) UNION
                      s)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_GALOIS_EXTENSION THEN
    ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_carrier(padic_number_field p)) SUBSET ring_carrier c`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    REWRITE_TAC[field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
              RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
              (ring_carrier(padic_number_field p)) UNION s` THEN
  MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `padic_number_field p`; `c:C ring`;
    `ring_carrier(subfield_generated c (u:C->bool))`]
   FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
               SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "u" THEN SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
  ASM_SIMP_TAC[IN_FIXED_FIELD; IN_GALOIS_GROUP_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[IN_GALOIS_GROUP] THEN EXPAND_TAC "u" THEN
  REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE] THEN SMT_TAC[]);;

let PADIC_INERTIA_FIXED_SUBFIELD_GENERATORS = prove
 (`!p (c:C ring) h g s.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        s SUBSET ring_carrier c
        ==> ring_carrier
             (subfield_generated c
               (IMAGE h (ring_carrier(padic_number_field p)) UNION
                ({z | z IN ring_carrier c /\
                      ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c} UNION
                 s))) =
            ring_carrier
             (subfield_generated c
               (s UNION
                {x | x IN ring_carrier c /\ g x <= &1 /\
                     !t. t IN group_carrier
                               (galois_group(padic_number_field p,c) h) /\
                         (!y. y IN ring_carrier c /\ g y <= &1
                              ==> g(ring_sub c (t y) y) < &1)
                         ==> t x = x}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `Ou = {x:C | x IN ring_carrier c /\ g x <= &1 /\
                !t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1)
                    ==> t x = x}` THEN
  ABBREV_TAC
   `T' = {z:C | z IN ring_carrier c /\
                ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c}` THEN
  SUBGOAL_THEN `(Ou:C->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [EXPAND_TAC "Ou" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(T':C->bool) SUBSET Ou` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["T'"; "Ou"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `z:C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_ROOT_OF_UNITY THEN
      MAP_EVERY EXISTS_TAC [`c:C ring`; `n:num`] THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[DIVIDES_0];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `g:C->real`; `t:C->C`; `z:C`; `n:num`]
        PADIC_INERTIA_ROOT_OF_UNITY_FIXED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[UNION_SUBSET] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:(num->int->bool)#(num->int->bool)->bool` THEN DISCH_TAC THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC
       `x:(num->int->bool)#(num->int->bool)->bool`))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:num->int->bool` (X_CHOOSE_THEN
      `b:num->int->bool` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `padic_integer_inclusion p a IN ring_carrier(padic_number_field p) /\
      padic_integer_inclusion p b IN ring_carrier(padic_number_field p) /\
      ~(padic_integer_inclusion p b = ring_0(padic_number_field p))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier(padic_integer_ring p)
          ==> (h:((num->int->bool)#(num->int->bool)->bool)->C)
               (padic_integer_inclusion p y) IN Ou`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:num->int->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `padic_integer_inclusion p y IN ring_carrier(padic_number_field p)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:((num->int->bool)#(num->int->bool)->bool)->C)
         (padic_integer_inclusion p y) IN ring_carrier c`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      EXPAND_TAC "Ou" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
         `(h:((num->int->bool)#(num->int->bool)->bool)->C)
           (padic_integer_inclusion p y) IN ring_carrier c`)]) THEN
        MP_TAC(ISPECL
         [`padic_integer_ring p`; `c:C ring`;
          `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p`; `y:num->int->bool`]
         INTEGRAL_ELEMENT_IMAGE) THEN
        REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `t:C->C` THEN
        REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_carrier(subfield_generated c ((s:C->bool) UNION Ou))
      subfield_of c /\
      Ou SUBSET ring_carrier(subfield_generated c ((s:C->bool) UNION Ou))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
      MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `kq = ring_carrier(subfield_generated c ((s:C->bool) UNION Ou))` THEN
    ABBREV_TAC
     `hb = (h:((num->int->bool)#(num->int->bool)->bool)->C)
            (padic_integer_inclusion p b)` THEN
    ABBREV_TAC
     `ha = (h:((num->int->bool)#(num->int->bool)->bool)->C)
            (padic_integer_inclusion p a)` THEN
    SUBGOAL_THEN
     `(ha:C) IN kq /\ (hb:C) IN kq /\ ~(hb = ring_0 c) /\
      hb IN ring_carrier c /\
      (h:((num->int->bool)#(num->int->bool)->bool)->C) x IN ring_carrier c /\
      ring_mul c hb (h x) = ha`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ha"; "hb"] THEN REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        ASM SET_TAC[];
        ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; field_extension];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        MP_TAC(ISPECL
         [`padic_number_field p`; `c:C ring`;
          `h:((num->int->bool)#(num->int->bool)->bool)->C`]
         RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`padic_integer_inclusion p b`;
          `x:(num->int->bool)#(num->int->bool)->bool`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:((num->int->bool)#(num->int->bool)->bool)->C) x =
      ring_mul c (ring_inv c hb) ha`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ha:C`)) THEN
      ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV; RING_MUL_LID];
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_SUBFIELD_INV THEN ASM_REWRITE_TAC[]];
    TRANS_TAC SUBSET_TRANS `Ou:C->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `(T':C->bool) UNION s`; `x:C`]
     PADIC_GALOIS_STABILIZER_FIXED_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    X_GEN_TAC `t:C->C` THEN REWRITE_TAC[FORALL_IN_UNION] THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:C) IN Ou` THEN EXPAND_TAC "Ou" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `t:C->C`]
      PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `!x:C. x IN T' ==> t x = x` THEN EXPAND_TAC "T'" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

let PADIC_INERTIA_STABILIZER_FIXED_FIELD = prove
 (`!p (c:C ring) h g s x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        s SUBSET ring_carrier c /\ x IN ring_carrier c
        ==> ((!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  (!a. a IN s ==> t a = a)
                  ==> t x = x) <=>
             x IN ring_carrier
                   (subfield_generated c
                     (s UNION
                      {x | x IN ring_carrier c /\ g x <= &1 /\
                           !t. t IN group_carrier
                                 (galois_group(padic_number_field p,c) h) /\
                               (!y. y IN ring_carrier c /\ g y <= &1
                                    ==> g(ring_sub c (t y) y) < &1)
                               ==> t x = x})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `s:C->bool`]
    PADIC_INERTIA_FIXED_SUBFIELD_GENERATORS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `{z:C | z IN ring_carrier c /\
            ?n. ~(p divides n) /\ ring_pow c z n = ring_1 c} UNION s`;
    `x:C`]
   PADIC_GALOIS_STABILIZER_FIXED_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_CASES_TAC
   `(t:C->C) IN group_carrier(galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `t:C->C`]
    PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FORALL_IN_UNION; IN_ELIM_THM] THEN MESON_TAC[]);;

let PADIC_TAME_FIXED_FIELD = prove
 (`!p (c:C ring) h g e z0 Ou x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        x IN ring_carrier c
        ==> ((!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0
                  ==> t x = x) <=>
             x IN ring_carrier(subfield_generated c (z0 INSERT Ou)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `{z0:C}`; `x:C`]
    PADIC_INERTIA_STABILIZER_FIXED_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SET_RULE `{a:C} UNION s = a INSERT s`]);;

let PADIC_TAME_LEVEL_FIXED_FIELD = prove
 (`!p (c:C ring) h g e z0 s Ou x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        s SUBSET ring_carrier c /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        x IN ring_carrier c
        ==> ((!t. t IN group_carrier
                        (galois_group(padic_number_field p,c) h) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0 /\ (!x. x IN s ==> t x = x)
                  ==> t x = x) <=>
             x IN ring_carrier
                   (subfield_generated c (s UNION (z0 INSERT Ou))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(z0:C) INSERT s`; `x:C`]
    PADIC_INERTIA_STABILIZER_FIXED_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INSERT_SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SET_RULE `(a:C) INSERT s UNION t = s UNION (a INSERT t)`]);;

(* ------------------------------------------------------------------------- *)
(* The degree of z0 over the fixed field K0 of the inertia. The conjugates   *)
(* of z0 under the inertia are among the e elements a z0, a^e = 1, so the    *)
(* minimal polynomial of z0 over K0 has degree at most e                     *)
(* (MINIMAL_POLYNOMIAL_FINITE_ORBIT); the powers of z0 below e are linearly  *)
(* independent over K0, their multiples by elements of K0 having different   *)
(* absolute values, so the degree is at least e. Hence these powers are a    *)
(* basis of K0(z0) = K0[z0] over K0 and every a z0 is a conjugate            *)
(* (PADIC_TAME_FRACTION_BASIS). The first lemma is general: sums in a        *)
(* generated subring.                                                        *)
(* ------------------------------------------------------------------------- *)

let RING_SUM_SUBRING_GENERATED_ALL = prove
 (`!r s k (f:K->A).
        (!i. i IN k ==> f i IN ring_carrier(subring_generated r s))
        ==> ring_sum (subring_generated r s) k f = ring_sum r k f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_SUM_SUBRING_GENERATED_GEN] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let PADIC_TAME_FRACTION_BASIS = prove
 (`!p (c:C ring) h g e z0 ig.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        ig = {t | t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                  !y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1}
        ==> fixed_field c ig subfield_of c /\
            field(subring_generated c (z0 INSERT fixed_field c ig)) /\
            free_basis
             (subfield_generated c (fixed_field c ig),
              subring_generated c (z0 INSERT fixed_field c ig))
             I e (ring_pow c z0) /\
            (!a. a IN ring_carrier c /\ ring_pow c a e = ring_1 c
                 ==> ?t. t IN ig /\ t z0 = ring_mul c a z0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_INERTIA_CLOSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_GALOIS_GROUP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (K ALL_TAC)) THEN
  SUBGOAL_THEN `!f:C->C. f IN ig ==> ring_automorphism c f` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "ig" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SIMP_TAC[IN_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `fixed_field c (ig:(C->C)->bool) subfield_of c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBFIELD_OF_FIXED_FIELD THEN
    ASM_SIMP_TAC[RING_AUTOMORPHISM_IMP_ENDOMORPHISM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kq = subfield_generated c (fixed_field c (ig:(C->C)->bool))` THEN
  SUBGOAL_THEN
   `field(kq:C ring) /\ ring_carrier kq = fixed_field c (ig:(C->C)->bool) /\
    field_extension(kq,c) (I:C->C) /\ ring_0 kq = ring_0 c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kq" THEN
    ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 FIELD_EXTENSION_SUBFIELD_GENERATED;
                 CONJUNCT2 SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a:C | a IN ring_carrier c /\ ring_pow c a e = ring_1 c} HAS_SIZE e`
  MP_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `e:num`]
      ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO] THEN SIMP_TAC[];
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (\a:C. ring_mul c a z0)
             {a | a IN ring_carrier c /\ ring_pow c a e = ring_1 c}) /\
    CARD(IMAGE (\a:C. ring_mul c a z0)
           {a | a IN ring_carrier c /\ ring_pow c a e = ring_1 c}) <= e`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE] THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `e:num`
      then GEN_REWRITE_TAC RAND_CONV [SYM th] else NO_TAC) THEN
    MATCH_MP_TAC CARD_IMAGE_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cj = IMAGE (\a:C. ring_mul c a z0)
               {a | a IN ring_carrier c /\ ring_pow c a e = ring_1 c}` THEN
  SUBGOAL_THEN `{(f:C->C) z0 | f IN ig} SUBSET cj` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN X_GEN_TAC `t:C->C` THEN
    EXPAND_TAC "ig" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `t:C->C`]
      PADIC_TAME_CHARACTER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "cj" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {(f:C->C) z0 | f IN ig} /\ CARD {(f:C->C) z0 | f IN ig} <= e`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    TRANS_TAC LE_TRANS `CARD(cj:C->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `kq:C ring`; `c:C ring`; `ig:(C->C)->bool`;
                 `z0:C`] MINIMAL_POLYNOMIAL_FINITE_ORBIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I; SUBSET_REFL]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o last o CONJUNCTS)) THEN
  ABBREV_TAC `d = poly_deg kq (minimal_polynomial (kq,c) (I:C->C) z0)` THEN
  DISCH_TAC THEN
  ABBREV_TAC
   `L = subring_generated c ((z0:C) INSERT fixed_field c (ig:(C->C)->bool))`
  THEN
  MP_TAC(ISPECL [`kq:C ring`; `c:C ring`; `I:C->C`; `z0:C`]
    FREE_BASIS_SIMPLE_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `kq:C ring`; `c:C ring`; `z0:C`]
    FIELD_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `kq:C ring`; `c:C ring`; `z0:C`]
    FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `kq:C ring`; `c:C ring`; `z0:C`]
    EXTENSION_DEGREE_SIMPLE) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. ring_pow c (z0:C) i IN ring_carrier L /\
        ring_pow c z0 i IN ring_carrier c /\
        ~(ring_pow c z0 i = ring_0 c) /\
        (g:C->real)(ring_pow c z0 i) = g z0 pow i`
  (LABEL_TAC "pw") THENL
   [GEN_TAC THEN ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:C ring`; `z0:C`; `i:num`] RING_POW) THEN
      EXPAND_TAC "L" THEN REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN
      DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[INSERT_SUBSET; IN_INSERT] THEN
      ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < e /\ j < e /\ ring_pow c (z0:C) i = ring_pow c z0 j ==> i = j`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_INJ_LT_1 THEN
    EXISTS_TAC `(g:C->real) z0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `g:C->real`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(kq:C ring,L) (I:C->C)` ASSUME_TAC THENL
   [UNDISCH_TAC `finite_extension(kq:C ring,L) (I:C->C)` THEN
    REWRITE_TAC[finite_extension; field_extension] THEN
    MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_independent (kq:C ring,L) (I:C->C)
      (IMAGE (ring_pow c z0) {i | i < e})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `kq:C ring`; `L:C ring`; `e:num`;
                   `ring_pow c (z0:C)`] FREE_BASIS_INDEPENDENT_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `cf:num->C` THEN
    ASM_REWRITE_TAC[I_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf") MP_TAC) THEN
    SUBGOAL_THEN
     `ring_0 L = ring_0 c /\ ring_mul L = ring_mul (c:C ring)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "L" THEN REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!i. i < e
          ==> (cf:num->C) i IN ring_carrier c /\
              (!t. t IN group_carrier(galois_group(padic_number_field p,c)
                     (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c ((t:C->C) y) y) < &1)
                   ==> t(cf i) = cf i)`
    (LABEL_TAC "cfx") THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(cf:num->C) i IN ring_carrier kq` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_FIXED_FIELD] THEN
      EXPAND_TAC "ig" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum L {i | i < e}
        (\i. ring_mul c ((cf:num->C) i) (ring_pow c z0 i)) =
      ring_sum c {i | i < e} (\i. ring_mul c (cf i) (ring_pow c z0 i))`
    SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_ALL THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`L:C ring`; `(cf:num->C) i`; `ring_pow c (z0:C) i`]
        RING_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL [`kq:C ring`; `L:C ring`; `I:C->C`; `(cf:num->C) i`]
        RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_SIMP_TAC[I_THM];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`c:C ring`; `g:C->real`; `{i:num | i < e}`;
      `\i. ring_mul c ((cf:num->C) i) (ring_pow c z0 i)`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT_MAX) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      MATCH_MP_TAC PADIC_TAME_VALUES_DISTINCT THEN
      MAP_EVERY EXISTS_TAC
       [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `e:num`] THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(ring_mul c (ring_0 c) (ring_pow c (z0:C) i) = ring_0 c)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
    ASM_CASES_TAC `i:num < e` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(cf:num->C) i`]
      ABSOLUTE_VALUE_EQ_0) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(cf:num->C) i`]
      ABSOLUTE_VALUE_POS) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (g:C->real) z0 pow i` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(&0 < a) ==> a = &0`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`(g:C->real)((cf:num->C) i)`; `(g:C->real) z0 pow i`]
      REAL_LT_MUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `kq:C ring`; `L:C ring`;
                 `IMAGE (ring_pow c (z0:C)) {i | i < e}`]
    RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `CARD(IMAGE (ring_pow c (z0:C)) {i | i < e}) = e`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ring_pow c (z0:C)`; `{i:num | i < e}`]
      CARD_IMAGE_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `d:num = e` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{(f:C->C) z0 | f IN ig} = cj` MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_LE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION] THEN DISCH_THEN(LABEL_TAC "orb") THEN
  X_GEN_TAC `a:C` THEN STRIP_TAC THEN
  USE_THEN "orb" (MP_TAC o SPEC `ring_mul c a z0:C`) THEN
  EXPAND_TAC "cj" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [EXISTS_TAC `a:C` THEN ASM_REWRITE_TAC[]; MESON_TAC[]]);;

let PADIC_TAME_CHARACTER_ONTO = prove
 (`!p (c:C ring) h g e z0 a.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        a IN ring_carrier c /\ ring_pow c a e = ring_1 c
        ==> ?t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                t z0 = ring_mul c a z0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `e:num`; `z0:C`;
    `{t:C->C | t IN group_carrier
                      (galois_group(padic_number_field p,c)
                        (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
               !y. y IN ring_carrier c /\ g y <= &1
                   ==> g(ring_sub c (t y) y) < &1}`]
   PADIC_TAME_FRACTION_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `a:C` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The elements fixed by the inertia elements that fix z0 are the            *)
(* combinations of the powers of z0 below e with inertia-fixed coefficients  *)
(* (PADIC_TAME_EXPANSION); the absolute value of such a sum is that of one   *)
(* of its terms, so it is an integral power of g(z0)                         *)
(* (PADIC_TAME_VALUE_NAT, PADIC_TAME_VALUE_GROUP). REAL_POW_LE_LT_1 is a     *)
(* general lemma.                                                            *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_LE_LT_1 = prove
 (`!x m n. &0 < x /\ x < &1 ==> (x pow m <= x pow n <=> n <= m)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_LE; REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `n:num = m + (n - m)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_ADD] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    MATCH_MP_TAC REAL_POW_1_LT THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let PADIC_TAME_EXPANSION = prove
 (`!p (c:C ring) h g e z0 x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        x IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t x = x)
        ==> ?w. (!i. i < e
                     ==> w i IN ring_carrier c /\
                         !t. t IN group_carrier
                                   (galois_group(padic_number_field p,c) h) /\
                             (!y. y IN ring_carrier c /\ g y <= &1
                                  ==> g(ring_sub c (t y) y) < &1)
                             ==> t(w i) = w i) /\
                x = ring_sum c {i | i < e}
                     (\i. ring_mul c (w i) (ring_pow c z0 i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC
   `ig = {t:C->C | t IN group_carrier
                         (galois_group(padic_number_field p,c)
                           (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  !y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (t y) y) < &1}` THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `e:num`; `z0:C`; `ig:(C->C)->bool`]
   PADIC_TAME_FRACTION_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))) THEN
  ABBREV_TAC
   `L = subring_generated c ((z0:C) INSERT fixed_field c (ig:(C->C)->bool))`
  THEN
  SUBGOAL_THEN
   `fixed_field c (ig:(C->C)->bool) SUBSET ring_carrier L /\
    (z0:C) IN ring_carrier L /\ ring_carrier L subfield_of c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "L" THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      ASM_REWRITE_TAC[INSERT_SUBSET; IN_INSERT] THEN
      ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      EXPAND_TAC "L" THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN
      REWRITE_TAC[INSERT_SUBSET; IN_INSERT] THEN
      ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      REWRITE_TAC[subfield_of] THEN EXPAND_TAC "L" THEN
      REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED;
                  SUBRING_SUBRING_GENERATED] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:C) IN ring_carrier L` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `{z0:C}`; `x:C`]
      PADIC_INERTIA_STABILIZER_FIXED_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `(s:C->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[UNION_SUBSET; SING_SUBSET] THEN
    TRANS_TAC SUBSET_TRANS `fixed_field c (ig:(C->C)->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_FIXED_FIELD; IN_ELIM_THM] THEN
    EXPAND_TAC "ig" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[I_THM; MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD
   (ASSUME `fixed_field c (ig:(C->C)->bool) subfield_of c`)] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w") MP_TAC) THEN
  SUBGOAL_THEN `ring_mul L = ring_mul (c:C ring)` SUBST1_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum L {i | i < e}
      (\i. ring_mul c ((w:num->C) i) (ring_pow c z0 i)) =
    ring_sum c {i | i < e} (\i. ring_mul c (w i) (ring_pow c z0 i))`
  SUBST1_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_ALL THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBFIELD_MUL THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_SUBFIELD_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:num->C) i IN fixed_field c (ig:(C->C)->bool)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_FIXED_FIELD] THEN EXPAND_TAC "ig" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]);;

let PADIC_TAME_VALUE_NAT = prove
 (`!p (c:C ring) h g e z0 x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        x IN ring_carrier c /\ ~(x = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t x = x)
        ==> ?a b. g x * g z0 pow a = g z0 pow b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `x:C`]
    PADIC_TAME_EXPANSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "w") ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`; `{i:num | i < e}`;
    `\i. ring_mul c ((w:num->C) i) (ring_pow c z0 i)`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT_MAX) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      USE_THEN "w" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `i < e`)]) THEN
      MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "w" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `i < e`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `j < e`))) THEN
    MATCH_MP_TAC PADIC_TAME_VALUES_DISTINCT THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `e:num`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_mul c (ring_0 c) (ring_pow c (z0:C) i) = ring_0 c)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `x:C`)) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `~((g:C->real) x = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~((w:num->C) j = ring_0 c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_mul c (ring_0 c) (ring_pow c (z0:C) j) = ring_0 c)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "w" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `j < e`))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `(w:num->C) j`] PADIC_INERTIA_FIXED_VALUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` MP_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(g:C->real)(ring_of_num c p)`)) THEN
  REWRITE_TAC[REAL_POW_POW] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`e * a:num`; `e * b + j:num`] THEN
  SUBGOAL_THEN `ring_pow c (z0:C) j IN ring_carrier c` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(w:num->C) j`;
                 `ring_pow c (z0:C) j`] ABSOLUTE_VALUE_MUL) THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z0:C`; `j:num`]
    ABSOLUTE_VALUE_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[REAL_POW_ADD] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(g:C->real) z0 pow (e * b)`)) THEN
  CONV_TAC REAL_RING);;

let PADIC_TAME_VALUE_GROUP = prove
 (`!p (c:C ring) h g e z0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p
        ==> ~(z0 = ring_0 c) /\ &0 < g z0 /\ g z0 < &1 /\
            g z0 pow e = g(ring_of_num c p) /\
            !y. y IN ring_carrier c /\ ~(y = ring_0 c) /\
                (!t. t IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1) /\
                     t z0 = z0
                     ==> t y = y)
                ==> ?n:int. g y = g z0 zpow n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `y:C`]
    PADIC_TAME_VALUE_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
  EXISTS_TAC `&b - &a:int` THEN
  SUBGOAL_THEN `~((g:C->real) z0 = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ZPOW_SUB; REAL_ZPOW_NUM] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(g:C->real) z0 pow b`)) THEN
  MATCH_MP_TAC(REAL_FIELD `~(q = &0) ==> u = (u * q) / q`) THEN
  ASM_REWRITE_TAC[REAL_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* The integers Om of the tame field. An element of the unit ball fixed by   *)
(* the inertia elements that fix z0 is a power of z0 times an element of     *)
(* absolute value 1 that is fixed too (PADIC_TAME_DECOMPOSITION), and every  *)
(* fixed element becomes integral after multiplication by a power of z0      *)
(* (PADIC_TAME_DENOMINATOR). So Om is a discrete valuation ring with         *)
(* uniformizer z0 (PADIC_TAME_INTEGERS, by FIXED_UNIT_BALL_DVR).             *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_DECOMPOSITION = prove
 (`!p (c:C ring) h g e z0 x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        x IN ring_carrier c /\ ~(x = ring_0 c) /\ g x <= &1 /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t x = x)
        ==> ?n w. w IN ring_carrier c /\ g w = &1 /\
                  (!t. t IN group_carrier
                             (galois_group(padic_number_field p,c) h) /\
                       (!y. y IN ring_carrier c /\ g y <= &1
                            ==> g(ring_sub c (t y) y) < &1) /\
                       t z0 = z0
                       ==> t w = w) /\
                  ring_mul c (ring_pow c z0 n) w = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((g:C->real) z0 = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `x:C`]
    PADIC_TAME_VALUE_NAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
  SUBGOAL_THEN `a:num <= b` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(g:C->real) z0`; `b:num`; `a:num`] REAL_POW_LE_LT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(g:C->real) z0 pow b`)) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real) x = g z0 pow (b - a)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD
     `!q. ~(q = &0) /\ u * q = v * q ==> u = v`) THEN
    EXISTS_TAC `(g:C->real) z0 pow a` THEN
    ASM_REWRITE_TAC[REAL_POW_EQ_0; GSYM REAL_POW_ADD] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c z0 (b - a):C IN ring_carrier c /\
    ~(ring_pow c z0 (b - a):C = ring_0 c) /\
    (g:C->real)(ring_pow c z0 (b - a)) = g z0 pow (b - a) /\
    (!t. t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
         t z0 = z0
         ==> t(ring_pow c z0 (b - a):C) = ring_pow c z0 (b - a))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_THEN
     `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
          (!y. y IN ring_carrier c /\ g y <= &1
               ==> g(ring_sub c (t y) y) < &1) /\
          t z0 = z0
          ==> t (x:C) = x` (K ALL_TAC) THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`z0:C`; `b - a:num`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `y:C = ring_pow c z0 (b - a)` THEN
  SUBGOAL_THEN
   `ring_div c x y:C IN ring_carrier c /\
    ring_mul c y (ring_div c x y):C = x /\
    (g:C->real)(ring_div c x y) = &1 /\
    (!t. t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
         (!y. y IN ring_carrier c /\ g y <= &1
              ==> g(ring_sub c (t y) y) < &1) /\
         t z0 = z0
         ==> t(ring_div c x y:C) = ring_div c x y)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_DIV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ring_div] THEN
      TRANS_TAC EQ_TRANS `ring_mul c x (ring_mul c y (ring_inv c y)):C` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r x y z:A.
            x IN ring_carrier r /\ y IN ring_carrier r /\
            z IN ring_carrier r
            ==> ring_mul r y (ring_mul r x z) =
                ring_mul r x (ring_mul r y z)`) THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_INV THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`c:C ring`; `y:C`] FIELD_MUL_RINV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `x:C`; `y:C`]
        ABSOLUTE_VALUE_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC REAL_DIV_REFL THEN ASM_REWRITE_TAC[REAL_POW_EQ_0];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        FIELD_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:C`; `y:C`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      BINOP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`b - a:num`; `ring_div c x y:C`] THEN
  ASM_REWRITE_TAC[]);;

let PADIC_TAME_DENOMINATOR = prove
 (`!p (c:C ring) h g e z0 x.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        x IN ring_carrier c
        ==> ?n. ring_mul c (ring_pow c z0 n) x IN ring_carrier c /\
                g(ring_mul c (ring_pow c z0 n) x) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ring_pow c (z0:C) n IN ring_carrier c /\
        ring_mul c (ring_pow c z0 n) x IN ring_carrier c /\
        (g:C->real)(ring_mul c (ring_pow c z0 n) x) = g z0 pow n * g x`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ring_pow c (z0:C) n IN ring_carrier c` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c (z0:C) n`; `x:C`]
      ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z0:C`; `n:num`]
      ABSOLUTE_VALUE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= (g:C->real) x` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`inv((g:C->real) z0)`; `(g:C->real) x`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[REAL_POW_INV] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (g:C->real) z0 pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN
  MP_TAC(ISPECL [`(g:C->real) x`; `&1`; `(g:C->real) z0 pow n`]
    REAL_LT_RDIV_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[real_div; REAL_MUL_LID] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_SYM]);;

let PADIC_TAME_INTEGERS = prove
 (`!p (c:C ring) h g e z0 Ou Om.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        Om = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x}
        ==> Om subring_of c /\ Ou SUBSET Om /\ z0 IN Om /\
            DVR(subring_generated c Om) /\
            ring_irreducible (subring_generated c Om) z0 /\
            (!x. x IN Om
                 ==> (ring_unit (subring_generated c Om) x <=> g x = &1)) /\
            (!x. x IN Om /\ ~(x = ring_0 c)
                 ==> ?n w. w IN Om /\ g w = &1 /\
                           x = ring_mul c (ring_pow c z0 n) w) /\
            (!y. y IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t y = y)
                 ==> ?n. ring_mul c (ring_pow c z0 n) y IN Om)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0
        ==> ring_homomorphism(c,c) (t:C->C)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1) /\
             t z0 = z0
             ==> t z = z)
        ==> ?n w:C. w IN ring_carrier c /\ g w = &1 /\
                    ring_mul c (ring_pow c z0 n) w = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `z:C`]
      PADIC_TAME_DECOMPOSITION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`;
    `{t:C->C | t IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
               (!y. y IN ring_carrier c /\ g y <= &1
                    ==> g(ring_sub c (t y) y) < &1) /\
               t z0 = z0}`;
    `z0:C`;
    `{x:C | x IN ring_carrier c /\ g x <= &1 /\
            !t. t IN {t:C->C | t IN group_carrier
                                 (galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                               (!y. y IN ring_carrier c /\ g y <= &1
                                    ==> g(ring_sub c (t y) y) < &1) /\
                               t z0 = z0}
                ==> t x = x}`]
   FIXED_UNIT_BALL_DVR) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `x:C`]
      PADIC_TAME_DECOMPOSITION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `y:C`]
      PADIC_TAME_DENOMINATOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `(t:C->C)(ring_pow c z0 n) = ring_pow c z0 n /\ t y = y`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
          RING_HOMOMORPHISM_POW) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`z0:C`; `n:num`]) THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_pow c (z0:C) n`; `y:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Om is free over Ou on the powers of z0 below e. In a combination of       *)
(* these powers with inertia-fixed coefficients every term is bounded by     *)
(* the sum, and the sum vanishes only if the coefficients do                 *)
(* (PADIC_TAME_EXPANSION_ABS); an inertia-fixed u with g(u z0^i) <= 1 for    *)
(* some i < e has g(u) <= 1, because g(u) is an integral power of g(p)       *)
(* (PADIC_TAME_COEFFICIENT_INTEGRAL). So the coefficients of an element of   *)
(* Om are in Ou (PADIC_TAME_INTEGERS_BASIS).                                 *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_EXPANSION_ABS = prove
 (`!p (c:C ring) h g e z0 w.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        (!i. i < e
             ==> w i IN ring_carrier c /\
                 !t. t IN group_carrier
                           (galois_group(padic_number_field p,c) h) /\
                     (!y. y IN ring_carrier c /\ g y <= &1
                          ==> g(ring_sub c (t y) y) < &1)
                     ==> t(w i) = w i)
        ==> (!i. i < e
                 ==> g(ring_mul c (w i) (ring_pow c z0 i)) <=
                     g(ring_sum c {i | i < e}
                        (\i. ring_mul c (w i) (ring_pow c z0 i)))) /\
            (ring_sum c {i | i < e}
              (\i. ring_mul c (w i) (ring_pow c z0 i)) = ring_0 c
             ==> !i. i < e ==> w i = ring_0 c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "w" o check (fun th ->
    is_forall(concl th) && free_in `w:num->C` (concl th))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ring_pow c (z0:C) i IN ring_carrier c /\
        (g:C->real)(ring_pow c z0 i) = g z0 pow i /\
        &0 < g z0 pow i`
  (LABEL_TAC "pw") THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`; `{i:num | i < e}`;
    `\i. ring_mul c ((w:num->C) i) (ring_pow c z0 i)`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT_MAX) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
      USE_THEN "w" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `i < e`)]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "w" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `i < e`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `j < e`))) THEN
    MATCH_MP_TAC PADIC_TAME_VALUES_DISTINCT THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `e:num`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `~(ring_mul c (ring_0 c) (ring_pow c (z0:C) i) = ring_0 c)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  USE_THEN "w" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `i < e`))) THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < e`) o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "real_le"))
        (concl th))) THEN
  SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(w:num->C) i`;
                 `ring_pow c (z0:C) i`] ABSOLUTE_VALUE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(w:num->C) i`]
    ABSOLUTE_VALUE_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(w:num->C) i`]
    ABSOLUTE_VALUE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ ~(&0 < a) ==> a = &0`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`(g:C->real)((w:num->C) i)`; `(g:C->real) z0 pow i`]
    REAL_LT_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let PADIC_TAME_COEFFICIENT_INTEGRAL = prove
 (`!p (c:C ring) h g e z0 u i.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        u IN ring_carrier c /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t u = u) /\
        i < e /\ g(ring_mul c u (ring_pow c z0 i)) <= &1
        ==> g u <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `u:C = ring_0 c` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_0]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (z0:C) i IN ring_carrier c /\
    (g:C->real)(ring_pow c z0 i) = g z0 pow i`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `(g:C->real)(ring_mul c u (ring_pow c z0 i)) <= &1` THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `u:C`; `ring_pow c (z0:C) i`]
    ABSOLUTE_VALUE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `u:C`] PADIC_INERTIA_FIXED_VALUE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num` MP_TAC)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `(g:C->real)(ring_of_num c p)`)) THEN
  REWRITE_TAC[REAL_POW_POW] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (g:C->real) z0 pow (e * a) /\ &0 < g z0 pow i`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * b < e * a` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN
    MP_TAC(SPECL [`(g:C->real) z0`; `e * b:num`; `e * a:num`]
      REAL_POW_LE_LT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(g:C->real) z0 pow (e * b)`)) THEN
    REWRITE_TAC[REAL_NOT_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * a <= e * b + i` ASSUME_TAC THENL
   [MP_TAC(SPECL [`(g:C->real) z0`; `e * b + i:num`; `e * a:num`]
      REAL_POW_LE_LT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[REAL_POW_ADD] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `(g:C->real) z0 pow (e * b)`)) THEN
    SUBGOAL_THEN
     `((g:C->real) u * g z0 pow (e * a)) * g z0 pow i =
      (g u * g z0 pow i) * g z0 pow (e * a)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * (b + 1) <= e * a` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    UNDISCH_TAC `e * b < e * a` THEN REWRITE_TAC[LT_MULT_LCANCEL] THEN
    ARITH_TAC;
    REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC]);;

let PADIC_TAME_INTEGERS_BASIS = prove
 (`!p (c:C ring) h g e z0 Ou Om.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        Ou = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1)
                      ==> t x = x} /\
        Om = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x}
        ==> (!x. x IN Om
                 ==> ?w. (!i. i < e ==> w i IN Ou) /\
                         x = ring_sum c {i | i < e}
                              (\i. ring_mul c (w i) (ring_pow c z0 i))) /\
            (!w. (!i. i < e ==> w i IN Ou) /\
                 ring_sum c {i | i < e}
                  (\i. ring_mul c (w i) (ring_pow c z0 i)) = ring_0 c
                 ==> !i. i < e ==> w i = ring_0 c) /\
            (!w i. (!i. i < e ==> w i IN Ou) /\ i < e
                   ==> g(ring_mul c (w i) (ring_pow c z0 i)) <=
                       g(ring_sum c {i | i < e}
                          (\i. ring_mul c (w i) (ring_pow c z0 i)))) /\
            free_basis (subring_generated c Ou,subring_generated c Om) I
                       e (\i. ring_pow c z0 i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:C. x IN Ou
           ==> x IN ring_carrier c /\ g x <= &1 /\
               !t. t IN group_carrier(galois_group(padic_number_field p,c)
                     (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1)
                   ==> t x = x) /\
    (!x:C. x IN ring_carrier c /\ g x <= &1 /\
           (!t. t IN group_carrier(galois_group(padic_number_field p,c)
                  (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1)
                ==> t x = x)
           ==> x IN Ou) /\
    (!x:C. x IN Om
           ==> x IN ring_carrier c /\ g x <= &1 /\
               !t. t IN group_carrier(galois_group(padic_number_field p,c)
                     (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t x = x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ou1") (CONJUNCTS_THEN2 (LABEL_TAC "ou2")
     (LABEL_TAC "om1"))) THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `Ou:C->bool`; `Om:C->bool`]
    PADIC_TAME_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `(Ou:C->bool) subring_of c` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`c:C ring`; `g:C->real`;
      `{t:C->C | t IN group_carrier(galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                 !y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1}`]
     FIXED_UNIT_BALL_SUBRING) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM)];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th))))) THEN
  SUBGOAL_THEN
   `!w. (!i. i < e ==> (w:num->C) i IN Ou)
        ==> !i. i < e
                ==> w i IN ring_carrier c /\
                    !t. t IN group_carrier
                          (galois_group(padic_number_field p,c)
                     (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                        (!y. y IN ring_carrier c /\ g y <= &1
                             ==> g(ring_sub c (t y) y) < &1)
                        ==> t(w i) = w i`
  (LABEL_TAC "wfix") THENL
   [GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < e`)) THEN
    DISCH_THEN(fun th -> USE_THEN "ou1" (fun ou -> MP_TAC(MATCH_MP ou th)))
    THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN Om
          ==> ?w. (!i. i < e ==> w i IN Ou) /\
                  x = ring_sum c {i | i < e}
                       (\i. ring_mul c (w i) (ring_pow c z0 i))`
  (LABEL_TAC "c1") THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "om1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:C) IN Om`))) THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `x:C`]
      PADIC_TAME_EXPANSION) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:num->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w") (LABEL_TAC "xs")) THEN
    CONJ_TAC THENL [ALL_TAC; USE_THEN "xs" ACCEPT_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "w" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `i < e`))) THEN
    USE_THEN "ou2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC PADIC_TAME_COEFFICIENT_INTEGRAL THEN
    MAP_EVERY EXISTS_TAC
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `e:num`; `z0:C`;
      `i:num`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `w:num->C`]
      PADIC_TAME_EXPANSION_ABS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `i < e`) o CONJUNCT1) THEN
    USE_THEN "xs" (SUBST1_TAC o SYM) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. (!i. i < e ==> (w:num->C) i IN Ou) /\
        ring_sum c {i | i < e}
         (\i. ring_mul c (w i) (ring_pow c z0 i)) = ring_0 c
        ==> !i. i < e ==> w i = ring_0 c`
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC `w:num->C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `w:num->C`]
      PADIC_TAME_EXPANSION_ABS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "wfix" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w i. (!i. i < e ==> (w:num->C) i IN Ou) /\ i < e
          ==> (g:C->real)(ring_mul c (w i) (ring_pow c z0 i)) <=
              g(ring_sum c {i | i < e}
                 (\i. ring_mul c (w i) (ring_pow c z0 i)))`
  (LABEL_TAC "c3") THENL
   [MAP_EVERY X_GEN_TAC [`w:num->C`; `i:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `e:num`; `z0:C`; `w:num->C`]
      PADIC_TAME_EXPANSION_ABS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "wfix" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> ACCEPT_TAC
       (MATCH_MP (SPEC `i:num` (CONJUNCT1 th)) (ASSUME `i < e`)))];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "c1" ACCEPT_TAC;
    USE_THEN "c2" ACCEPT_TAC;
    USE_THEN "c3" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c (Ou:C->bool)) = Ou /\
    ring_carrier(subring_generated c (Om:C->bool)) = Om`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ring_pow c (z0:C) i IN Om` (LABEL_TAC "pwm") THENL
   [GEN_TAC THEN MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!cf. (!i. i < e ==> (cf:num->C) i IN Ou)
         ==> ring_sum (subring_generated c Om) {i | i < e}
               (\i. ring_mul c (cf i) (ring_pow c z0 i)) =
             ring_sum c {i | i < e}
               (\i. ring_mul c (cf i) (ring_pow c z0 i))`
  (LABEL_TAC "sumeq") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_SUBRING_GENERATED_ALL THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBRING_MUL THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      free_in `cf:num->C` (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis; I_THM] THEN
  ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "c1" (MP_TAC o C MATCH_MP (ASSUME `(x:C) IN Om`)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `cf:num->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "sumeq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `cf:num->C` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "sumeq" (fun th ->
      REWRITE_TAC[MATCH_MP th
       (ASSUME `!i. i < e ==> (cf:num->C) i IN Ou`)]) THEN
    DISCH_TAC THEN USE_THEN "c2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The p-th roots of unity lie in the tame field when p - 1 divides e. With  *)
(* z1 = z0^(e/(p-1)) every p-th root of unity z other than 1 has             *)
(* g(1 - z) = g(z1), and two different p-th roots of unity are at that       *)
(* distance; an inertia element t that fixes z0 moves (1 - z)/z1, an element *)
(* of absolute value 1, by less than 1, so g(z - t z) < g(z1) and t z = z.   *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_PTH_ROOTS_OF_UNITY = prove
 (`!p (c:C ring) h g e z0 t z.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\ (p - 1) divides e /\
        t IN group_carrier(galois_group(padic_number_field p,c) h) /\
        (!y. y IN ring_carrier c /\ g y <= &1
             ==> g(ring_sub c (t y) y) < &1) /\
        t z0 = z0 /\
        z IN ring_carrier c /\ ring_pow c z p = ring_1 c
        ==> t z = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  ASM_CASES_TAC `(t:C->C) z = z` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(z:C = ring_1 c)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((t:C->C)(ring_1 c) = ring_1 c)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(p - 1) divides e` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (ASSUME_TAC o SYM)) THEN
  SUBGOAL_THEN
   `((g:C->real) z0 pow k) pow (p - 1) = g(ring_of_num c p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:C. x IN ring_carrier c /\ ring_pow c x p = ring_1 c /\
          ~(x = ring_1 c)
          ==> (g:C->real)(ring_sub c (ring_1 c) x) = g z0 pow k`
  (LABEL_TAC "dist") THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `p:num`; `x:C`]
      NONARCHIMEDEAN_PRIME_ROOT_OF_UNITY_SUB_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC `p - 1` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SUB THEN
      ASM_REWRITE_TAC[RING_1];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) z IN ring_carrier c /\ ring_pow c (t z) p = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z:C`; `p:num`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c z (p - 1):C IN ring_carrier c /\
    ring_mul c z (ring_pow c z (p - 1)) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
      SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `a:C = ring_pow c z (p - 1)` THEN
  SUBGOAL_THEN `(g:C->real) z = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_ROOT_OF_UNITY THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `p:num`] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c ((t:C->C) z) a IN ring_carrier c /\
    ring_pow c (ring_mul c (t z) a) p = ring_1 c /\
    ~(ring_mul c (t z) a = ring_1 c) /\
    ring_sub c z (t z) =
    ring_mul c z (ring_sub c (ring_1 c) (ring_mul c (t z) a))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `(t:C->C) z`; `a:C`; `p:num`]
        RING_MUL_POW) THEN
      MP_TAC(ISPECL [`c:C ring`; `z:C`; `a:C`; `p:num`] RING_MUL_POW) THEN
      ASM_REWRITE_TAC[RING_POW_ONE] THEN
      MP_TAC(ISPECL [`c:C ring`; `a:C`; `p:num`] RING_POW) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`ring_pow c (a:C) p`,`b:C`) THEN
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:C ring`; `b:C`] RING_MUL_LID) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
      REFL_TAC;
      DISCH_TAC THEN UNDISCH_TAC `~((t:C->C) z = z)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r z a u:A.
          z IN ring_carrier r /\ a IN ring_carrier r /\
          u IN ring_carrier r /\
          ring_mul r z a = ring_1 r /\ ring_mul r u a = ring_1 r
          ==> u = z`) THEN
      MAP_EVERY EXISTS_TAC [`c:C ring`; `a:C`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(RING_RULE
       `!r z a u:A.
          z IN ring_carrier r /\ a IN ring_carrier r /\
          u IN ring_carrier r /\ ring_mul r z a = ring_1 r
          ==> ring_sub r z u =
              ring_mul r z (ring_sub r (ring_1 r) (ring_mul r u a))`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_sub c z (t z)) = g z0 pow k`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z:C`;
                   `ring_sub c (ring_1 c) (ring_mul c ((t:C->C) z) a)`]
      ABSOLUTE_VALUE_MUL) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
    USE_THEN "dist" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    lhand(concl th) = `ring_sub c z ((t:C->C) z)`)) THEN
  SUBGOAL_THEN
   `ring_pow c (z0:C) k IN ring_carrier c /\
    ~(ring_pow c (z0:C) k = ring_0 c) /\
    (g:C->real)(ring_pow c z0 k) = g z0 pow k /\
    (t:C->C)(ring_pow c z0 k) = ring_pow c z0 k /\
    ~((g:C->real) z0 pow k = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_POW_EQ_0];
      MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`z0:C`; `k:num`]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `z1:C = ring_pow c z0 k` THEN
  SUBGOAL_THEN
   `ring_inv c z1:C IN ring_carrier c /\
    (g:C->real)(ring_inv c z1) = inv(g z0 pow k) /\
    (t:C->C)(ring_inv c z1) = ring_inv c z1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_INV THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `z1:C`] ABSOLUTE_VALUE_INV) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `z1:C`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `i1:C = ring_inv c z1` THEN
  SUBGOAL_THEN `ring_sub c (ring_1 c) z:C IN ring_carrier c`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (ring_sub c (ring_1 c) z) i1:C IN ring_carrier c /\
    (g:C->real)(ring_mul c (ring_sub c (ring_1 c) z) i1) = &1 /\
    ring_sub c ((t:C->C)(ring_mul c (ring_sub c (ring_1 c) z) i1))
               (ring_mul c (ring_sub c (ring_1 c) z) i1) =
    ring_mul c (ring_sub c z (t z)) i1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                     `ring_sub c (ring_1 c) z:C`; `i1:C`]
        ABSOLUTE_VALUE_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "dist" (MP_TAC o SPEC `z:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_MUL_RINV THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(t:C->C)(ring_mul c (ring_sub c (ring_1 c) z) i1) =
        ring_mul c (ring_sub c (ring_1 c) (t z)) i1`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`ring_sub c (ring_1 c) z:C`; `i1:C`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
          RING_HOMOMORPHISM_SUB) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`ring_1 c:C`; `z:C`]) THEN
        ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(RING_RULE
         `!r z u i:A.
            z IN ring_carrier r /\ u IN ring_carrier r /\
            i IN ring_carrier r
            ==> ring_sub r (ring_mul r (ring_sub r (ring_1 r) u) i)
                           (ring_mul r (ring_sub r (ring_1 r) z) i) =
                ring_mul r (ring_sub r z u) i`) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `w:C = ring_mul c (ring_sub c (ring_1 c) z) i1` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:C` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun u -> u = `(t:C->C) y`)) (concl th))) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_sub c z ((t:C->C) z)`;
                 `i1:C`] ABSOLUTE_VALUE_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC `(g:C->real) z0 pow k` REAL_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A Frobenius element that fixes z0. A Frobenius lift f0 of Gal(c/Q_p)      *)
(* (PADIC_GALOIS_FROBENIUS_LIFT) maps z0 to a z0 with a^e = 1; an inertia    *)
(* element t with t z0 = a^(e-1) z0 exists since the tame character is       *)
(* onto, and t o f0 fixes z0 and still raises the roots of unity of order    *)
(* prime to p to the p-th power, hence acts as the p-th power map on the     *)
(* residue field (PADIC_FROBENIUS_LIFT_RESIDUE).                             *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_FROBENIUS = prove
 (`!p (c:C ring) h g e z0.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p
        ==> ?f. f IN group_carrier(galois_group(padic_number_field p,c) h) /\
                f z0 = z0 /\
                (!z n. z IN ring_carrier c /\ ~(p divides n) /\
                       ring_pow c z n = ring_1 c
                       ==> f z = ring_pow c z p) /\
                (!x. x IN ring_carrier c /\ g x <= &1
                     ==> g(ring_sub c (f x) (ring_pow c x p)) < &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`]
    PADIC_TAME_UNIFORMIZER_ABS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `finite_extension(padic_number_field p,padic_number_field p) I`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM THEN
    REWRITE_TAC[RING_ISOMORPHISM_I] THEN
    UNDISCH_TAC
     `field_extension(padic_number_field p,c)
       (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_RESIDUE_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `M0:((num->int->bool)#(num->int->bool)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`p:num`; `padic_number_field p`; `c:C ring`;
    `I:((num->int->bool)#(num->int->bool)->bool)->
       ((num->int->bool)#(num->int->bool)->bool)`;
    `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `M0:((num->int->bool)#(num->int->bool)->bool)->bool`]
   PADIC_GALOIS_FROBENIUS_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:C->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frob"))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `f0:C->C`]
    PADIC_TAME_CONJUGATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_pow c a (e - 1):C IN ring_carrier c /\
    ring_pow c (ring_pow c a (e - 1)) e = ring_1 c /\
    ring_mul c a (ring_pow c a (e - 1)) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `a:C`; `e - 1`; `e:num`] RING_POW_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      MP_TAC(ISPECL [`c:C ring`; `a:C`; `e:num`; `e - 1`] RING_POW_MUL) THEN
      ASM_REWRITE_TAC[RING_POW_ONE];
      REWRITE_TAC[GSYM(CONJUNCT2 ring_pow)] THEN
      SUBGOAL_THEN `SUC(e - 1) = e` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `b:C = ring_pow c a (e - 1)` THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`; `b:C`]
    PADIC_TAME_CHARACTER_ONTO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:C->C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (t:C->C) /\ ring_homomorphism(c,c) (f0:C->C)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `t:C->C`;
        `padic_number_field p`; `c:C ring`]
       GALOIS_GROUP_RING_HOMOMORPHISM);
      MP_TAC(ISPECL
       [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `f0:C->C`;
        `padic_number_field p`; `c:C ring`]
       GALOIS_GROUP_RING_HOMOMORPHISM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z n. z IN ring_carrier c /\ ~(p divides n) /\ ring_pow c z n = ring_1 c
          ==> (t:C->C) z = z`
  (LABEL_TAC "tfix") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `g:C->real`; `t:C->C`; `z:C`; `n:num`]
      PADIC_INERTIA_ROOT_OF_UNITY_FIXED) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z n. z IN ring_carrier c /\ ~(p divides n) /\ ring_pow c z n = ring_1 c
          ==> ((t:C->C) o (f0:C->C)) z = ring_pow c z p`
  (LABEL_TAC "ffrob") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `(f0:C->C) z = ring_pow c z p` SUBST1_TAC THENL
     [USE_THEN "frob" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tfix" MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:C ring`; `z:C`; `p:num`; `n:num`] RING_POW_POW) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      MP_TAC(ISPECL [`c:C ring`; `z:C`; `n:num`; `p:num`] RING_POW_MUL) THEN
      ASM_REWRITE_TAC[RING_POW_ONE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:C->C) o (f0:C->C) IN
    group_carrier(galois_group(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`galois_group(padic_number_field p,c)
        (h:((num->int->bool)#(num->int->bool)->bool)->C)`;
      `t:C->C`; `f0:C->C`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[el 3 (CONJUNCTS GALOIS_GROUP)];
    ALL_TAC] THEN
  EXISTS_TAC `(t:C->C) o (f0:C->C)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_THM] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`a:C`; `z0:C`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(t:C->C) a = a` SUBST1_TAC THENL
     [USE_THEN "tfix" MATCH_MP_TAC THEN EXISTS_TAC `e:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b z:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r a b = ring_1 r
        ==> ring_mul r a (ring_mul r b z) = z`) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    MATCH_MP_TAC PADIC_FROBENIUS_LIFT_RESIDUE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `y:C`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:C->C`; `y:C`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun u -> u = `(g:C->real)((s:C->C) x)`))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finite levels. A finite subset of c generates a finite extension of Q_p   *)
(* (PADIC_FINITE_SUBSET_FINITE_EXTENSION). For a finite set s the inertia    *)
(* elements that fix z0 act on N = M(s) through their values on s, which lie *)
(* in the finite orbits of the elements of s under Gal(c/Q_p): finitely many *)
(* of them represent the action (PADIC_TAME_LEVEL_FINITE_INDEX).             *)
(* ------------------------------------------------------------------------- *)

let PADIC_FINITE_SUBSET_FINITE_EXTENSION = prove
 (`!p (c:C ring) h s.
        prime p /\ algebraic_extension(padic_number_field p,c) h /\
        FINITE s /\ s SUBSET ring_carrier c
        ==> finite_extension
             (padic_number_field p,
              subfield_generated c
               (IMAGE h (ring_carrier(padic_number_field p)) UNION s)) h`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN
   `!x:C. x IN s
          ==> algebraic_over(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [algebraic_extension]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `padic_number_field p`; `c:C ring`; `s:C->bool`]
   FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `padic_number_field p`; `c:C ring`; `s:C->bool`]
   FIELD_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[]);;

let PADIC_TAME_LEVEL_FINITE_INDEX = prove
 (`!p (c:C ring) h g e z0 s.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        FINITE s /\ s SUBSET ring_carrier c
        ==> ?R. FINITE R /\
                (!r. r IN R
                     ==> r IN group_carrier
                               (galois_group(padic_number_field p,c) h) /\
                         (!y. y IN ring_carrier c /\ g y <= &1
                              ==> g(ring_sub c (r y) y) < &1) /\
                         r z0 = z0) /\
                !t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    t z0 = z0
                    ==> ?r. r IN R /\
                            !x. x IN ring_carrier c /\
                                (!u. u IN group_carrier
                                       (galois_group
                                         (padic_number_field p,c) h) /\
                                     (!y. y IN ring_carrier c /\ g y <= &1
                                          ==> g(ring_sub c (u y) y) < &1) /\
                                     u z0 = z0 /\
                                     (!x. x IN s ==> u x = x)
                                     ==> u x = x)
                                ==> t x = r x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `hh = {t:C->C | t IN group_carrier
                         (galois_group(padic_number_field p,c)
                           (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  (!y. y IN ring_carrier c /\ g y <= &1
                       ==> g(ring_sub c (t y) y) < &1) /\
                  t z0 = z0}` THEN
  ABBREV_TAC
   `ph = \(t:C->C) (x:C). if x IN s then t x else ring_0 c` THEN
  SUBGOAL_THEN `FINITE(IMAGE (ph:(C->C)->C->C) hh)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{f:C->C | IMAGE f s SUBSET
                UNIONS (IMAGE (\x. {u x | u IN group_carrier
                        (galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C))}) s) /\
                {x | ~(f x = (\x. ring_0 c) x)} SUBSET s}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICTED_FUNSPACE THEN
      ASM_REWRITE_TAC[FINITE_UNIONS] THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      MATCH_MP_TAC GALOIS_GROUP_ORBIT_FINITE THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `t:C->C` THEN EXPAND_TAC "hh" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN EXPAND_TAC "ph" THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
        ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
        EXISTS_TAC `x:C` THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `t:C->C` THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `x:C` THEN ASM_CASES_TAC `(x:C) IN s` THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:(C->C)->bool. u = IMAGE (ph:(C->C)->C->C) hh`;
    `ph:(C->C)->C->C`; `hh:(C->C)->bool`] EXISTS_FINITE_SUBSET_IMAGE) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [EXISTS_TAC `IMAGE (ph:(C->C)->C->C) hh` THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `R:(C->C)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!r:C->C. r IN R
             ==> r IN group_carrier(galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                 (!y. y IN ring_carrier c /\ g y <= &1
                      ==> g(ring_sub c (r y) y) < &1) /\
                 r z0 = z0`
  (LABEL_TAC "rr") THENL
   [X_GEN_TAC `r:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(r:C->C) IN hh` MP_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      EXPAND_TAC "hh" THEN REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "rr" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:C->C) IN hh` ASSUME_TAC THENL
   [EXPAND_TAC "hh" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:(C->C)->C->C) t IN IMAGE ph R` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `r:C->C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pheq") ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "rr" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(r:C->C) IN R`))) THEN
  SUBGOAL_THEN `!x:C. x IN s ==> (t:C->C) x = r x` ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "pheq" (MP_TAC o C AP_THM `x:C`) THEN
    EXPAND_TAC "ph" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(c,c) (t:C->C) /\ ring_homomorphism(c,c) (r:C->C)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `t:C->C`;
        `padic_number_field p`; `c:C ring`]
       GALOIS_GROUP_RING_HOMOMORPHISM);
      MP_TAC(ISPECL
       [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `r:C->C`;
        `padic_number_field p`; `c:C ring`]
       GALOIS_GROUP_RING_HOMOMORPHISM)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `x:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `e:num`; `z0:C`; `s:C->bool`;
    `{x:C | x IN ring_carrier c /\ g x <= &1 /\
            !t. t IN group_carrier
                      (galois_group(padic_number_field p,c)
                        (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1)
                ==> t x = x}`; `x:C`]
   PADIC_TAME_LEVEL_FIXED_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SPEC_TAC(`x:C`,`x:C`) THEN
  MATCH_MP_TAC RING_HOMOMORPHISMS_EQ_FROM_SUBFIELD_GENERATED THEN
  EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C` THEN
  REWRITE_TAC[IN_UNION; IN_INSERT; IN_ELIM_THM] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS `y:C` THEN CONJ_TAC THENL
     [ALL_TAC; CONV_TAC SYM_CONV] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A fixed unit ball with a discrete set of absolute values is a discrete    *)
(* valuation ring; some fixed th is a uniformizer, every nonzero element of  *)
(* the ball is a power of th times a unit, the ideals (th^m) are the balls   *)
(* g <= g(th)^m, and the absolute values of the fixed elements are the       *)
(* integral powers of g(th) (FIXED_UNIT_BALL_DISCRETE_DVR).                  *)
(* REAL_POW_RATIO_LE_1 is the cancellation used to pass from u q^a = q^b     *)
(* with u <= 1 to u = q^(b-a).                                               *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_RATIO_LE_1 = prove
 (`!q u a b. &0 < q /\ q < &1 /\ u <= &1 /\ u * q pow a = q pow b
             ==> a <= b /\ u = q pow (b - a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q pow a /\ ~(q pow a = &0)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> &0 < x /\ ~(x = &0)`) THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`q:real`; `b:num`; `a:num`] REAL_POW_LE_LT_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `q pow b`)) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_FIELD
     `!r. ~(r = &0) /\ u * r = v * r ==> u = v`) THEN
    EXISTS_TAC `q pow a` THEN
    ASM_REWRITE_TAC[GSYM REAL_POW_ADD] THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let FIXED_UNIT_BALL_DISCRETE_DVR = prove
 (`!(c:C ring) g G q0 d O.
        field c /\ nonarchimedean_absolute_value c g /\
        (!t. t IN G ==> ring_homomorphism(c,c) t) /\
        q0 IN ring_carrier c /\ (!t. t IN G ==> t q0 = q0) /\
        &0 < g q0 /\ g q0 < &1 /\ ~(d = 0) /\
        (!z. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
             (!t. t IN G ==> t z = z)
             ==> ?m. g z pow d = g q0 pow m) /\
        O = {x | x IN ring_carrier c /\ g x <= &1 /\
                 !t. t IN G ==> t x = x}
        ==> O subring_of c /\ DVR(subring_generated c O) /\
            (!x. x IN O
                 ==> (ring_unit (subring_generated c O) x <=> g x = &1)) /\
            ?th. th IN O /\ ~(th = ring_0 c) /\ g th < &1 /\
                 ring_irreducible (subring_generated c O) th /\
                 (!x. x IN O /\ ~(x = ring_0 c)
                      ==> ?n w. w IN O /\ g w = &1 /\
                                x = ring_mul c (ring_pow c th n) w) /\
                 (!x m. x IN O
                        ==> (x IN ideal_generated (subring_generated c O)
                                    {ring_pow c th m} <=>
                             g x <= g th pow m)) /\
                 (!y. y IN ring_carrier c /\ ~(y = ring_0 c) /\
                      (!t. t IN G ==> t y = y)
                      ==> ?n:int. g y = g th zpow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `(!x:C. x IN O
           ==> x IN ring_carrier c /\ g x <= &1 /\
               !t. t IN G ==> t x = x) /\
    (!x:C. x IN ring_carrier c /\ g x <= &1 /\ (!t. t IN G ==> t x = x)
           ==> x IN O)`
  (CONJUNCTS_THEN2 (LABEL_TAC "o1") (LABEL_TAC "o2")) THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `G:(C->C)->bool`; `q0:C`; `d:num`]
    FIXED_UNIT_BALL_DISCRETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "thfix") (LABEL_TAC "dec0")))))) THEN
  MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `G:(C->C)->bool`; `th:C`;
                 `O:C->bool`] FIXED_UNIT_BALL_DVR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "units") (K ALL_TAC)))))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `th:C` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c (O:C->bool)) = O /\
    ring_mul (subring_generated c O) = ring_mul c`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow c (th:C) n IN ring_carrier c /\
        ~(ring_pow c th n = ring_0 c) /\
        (g:C->real)(ring_pow c th n) = g th pow n /\
        &0 < g th pow n /\ ring_pow c th n IN O /\
        (!t. t IN G ==> t(ring_pow c th n) = ring_pow c th n)`
  (LABEL_TAC "pw") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `&0 < (g:C->real) th` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[FIELD_POW_EQ_0];
      MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_POW) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    USE_THEN "o1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:C) IN O`))) THEN
    USE_THEN "dec0" (MP_TAC o SPEC `x:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `w:C` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "o2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    USE_THEN "pw" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `ring_pow c (th:C) n`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`ring_pow c (th:C) n`; `w:C`]) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`x:C`; `m:num`] THEN DISCH_TAC THEN
    USE_THEN "o1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:C) IN O`))) THEN
    USE_THEN "pw" (STRIP_ASSUME_TAC o SPEC `m:num`) THEN
    ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
      USE_THEN "o1" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C) IN O`))) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      DISCH_TAC THEN
      EXISTS_TAC `ring_div c x (ring_pow c th m):C` THEN CONJ_TAC THENL
       [USE_THEN "o2" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_DIV; ABSOLUTE_VALUE_DIV; REAL_LE_LDIV_EQ;
                     REAL_MUL_LID] THEN
        X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
          FIELD_HOMOMORPHISM_DIV) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[ring_div] THEN CONV_TAC SYM_CONV THEN
        TRANS_TAC EQ_TRANS
         `ring_mul c x (ring_mul c (ring_pow c th m)
                         (ring_inv c (ring_pow c th m))):C` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MUL_AC; RING_INV];
          ASM_SIMP_TAC[FIELD_MUL_RINV; RING_MUL_RID]]]];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    DISJ_CASES_TAC(REAL_ARITH `(g:C->real) y <= &1 \/ &1 < g y`) THENL
     [USE_THEN "dec0" (MP_TAC o SPEC `y:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
        STRIP_ASSUME_TAC)) THEN
      USE_THEN "pw" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      EXISTS_TAC `&n:int` THEN REWRITE_TAC[REAL_ZPOW_NUM] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `y:C`)) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_MUL_RID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_inv c y:C IN ring_carrier c /\ ~(ring_inv c y:C = ring_0 c) /\
      (g:C->real)(ring_inv c y) = inv(g y) /\
      (!t. t IN G ==> t(ring_inv c y:C) = ring_inv c y)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; ABSOLUTE_VALUE_INV] THEN
      X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "dec0" (MP_TAC o SPEC `ring_inv c y:C`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "pw" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    EXISTS_TAC `-- &n:int` THEN
    REWRITE_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `(g:C->real)(ring_inv c y)`)) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `ring_inv c y:C`)) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; REAL_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* If the absolute values of the base field are powers of q with integral    *)
(* exponents, then in a finite extension of degree n the n!-th powers of     *)
(* the absolute values are such powers too.                                  *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_FACT = prove
 (`!(k:A ring) (l:B ring) h g q w.
        finite_extension(k,l) h /\ nonarchimedean_absolute_value l g /\
        (!a. a IN ring_carrier k /\ ~(a = ring_0 k)
             ==> ?i j. g(h a) * q pow i = q pow j) /\
        w IN ring_carrier l /\ ~(w = ring_0 l)
        ==> ?x y. g w pow (FACT(extension_degree(k,l) h)) * q pow x =
                  q pow y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "base") STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `g:B->real`;
    `extension_degree(k:A ring,l:B ring) h`; `w:B`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_POW) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `a:A`
   (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC))) THEN
  USE_THEN "base" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num` ASSUME_TAC)) THEN
  USE_THEN "base" (MP_TAC o SPEC `b:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i':num` (X_CHOOSE_THEN `j':num` ASSUME_TAC)) THEN
  MP_TAC(SPECL [`extension_degree(k:A ring,l:B ring) h`; `e:num`]
    DIVIDES_FACT) THEN
  ASM_REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  MAP_EVERY EXISTS_TAC [`(j' + i) * m:num`; `(j + i') * m:num`] THEN
  REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_POW_ADD] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && type_of(lhand(concl th)) = `:real`))) THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The integers of a subfield kf of c that is finite over Q_p. kf is the     *)
(* fixed field of Gal(c/kf), its absolute values are discrete (the values of *)
(* Q_p are powers of g(p)), so its unit ball Ok is a discrete valuation      *)
(* ring with a uniformizer th, p is a unit times a power of th, and the      *)
(* ideals (th^m) are the balls. Ok is the integral closure of Z_p in kf, so  *)
(* it is complete for its maximal ideal (th)                                 *)
(* (PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA).                            *)
(* ------------------------------------------------------------------------- *)

let PADIC_FINITE_SUBFIELD_INTEGERS = prove
 (`!p (c:C ring) h g kf Ok.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        kf subfield_of c /\
        IMAGE h (ring_carrier(padic_number_field p)) SUBSET kf /\
        finite_extension(padic_number_field p,subfield_generated c kf) h /\
        Ok = {x | x IN kf /\ g x <= &1}
        ==> Ok subring_of c /\
            DVR(subring_generated c Ok) /\
            (!x. x IN Ok
                 ==> (ring_unit (subring_generated c Ok) x <=> g x = &1)) /\
            ?th ee u.
                th IN Ok /\ ~(th = ring_0 c) /\ g th < &1 /\ ~(ee = 0) /\
                ring_unit (subring_generated c Ok) u /\
                ring_of_num c p = ring_mul c u (ring_pow c th ee) /\
                adically_complete (subring_generated c Ok)
                  (ideal_generated (subring_generated c Ok) {th}) /\
                (!x m. x IN Ok
                       ==> (x IN ideal_generated (subring_generated c Ok)
                                   {ring_pow c th m} <=>
                            g x <= g th pow m)) /\
                (!x. x IN kf /\ ~(x = ring_0 c)
                     ==> ?n:int. g x = g th zpow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x:C. x IN Ok ==> x IN kf /\ g x <= &1) /\
    (!x:C. x IN kf /\ g x <= &1 ==> x IN Ok)`
  (CONJUNCTS_THEN2 (LABEL_TAC "ok1") (LABEL_TAC "ok2")) THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `Ok:C->bool`)) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(kf:C->bool) SUBSET ring_carrier c /\ kf subring_of c /\
    subfield_generated c kf = subring_generated c kf /\
    ring_carrier(subring_generated c kf) = kf`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET; SUBFIELD_IMP_SUBRING_OF;
                 CARRIER_SUBRING_GENERATED_SUBRING] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBRING_EQ_SUBFIELD_GENERATED THEN
    UNDISCH_TAC `(kf:C->bool) subfield_of c` THEN SIMP_TAC[subfield_of];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `subfield_generated c (kf:C->bool)`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC) THEN
  ABBREV_TAC `lk = subring_generated c (kf:C->bool)` THEN
  SUBGOAL_THEN
   `nonarchimedean_absolute_value lk (g:C->real) /\
    ring_0 lk = ring_0 (c:C ring)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lk" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED THEN
    EXISTS_TAC `ring_carrier(c:C ring)` THEN
    SIMP_TAC[SUBRING_GENERATED_REFL; SUBSET_REFL] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `nonarchimedean_absolute_value c (g:C->real)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `gk = {t:C->C | t IN group_carrier
                         (galois_group(padic_number_field p,c)
                           (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
                  !a. a IN kf ==> t a = a}` THEN
  SUBGOAL_THEN
   `!x:C. x IN ring_carrier c ==> ((!t. t IN gk ==> t x = x) <=> x IN kf)`
  (LABEL_TAC "fix") THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `kf:C->bool`; `x:C`] PADIC_GALOIS_STABILIZER_FIXED_FIELD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "gk" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
            (ring_carrier(padic_number_field p)) UNION kf = kf`
    SUBST1_TAC THENL
     [REWRITE_TAC[SET_RULE `(s:C->bool) UNION t = t <=> s SUBSET t`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t:C->C. t IN gk ==> ring_homomorphism(c,c) t) /\
    (!t:C->C a. t IN gk /\ a IN ring_carrier(padic_number_field p)
                ==> t((h:((num->int->bool)#(num->int->bool)->bool)->C) a) =
                    h a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gk" THEN REWRITE_TAC[IN_ELIM_THM; IN_GALOIS_GROUP] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(padic_number_field p) /\
        ~(a = ring_0(padic_number_field p))
        ==> ?i j. (g:C->real)
                   ((h:((num->int->bool)#(num->int->bool)->bool)->C) a) *
                  g(ring_of_num c p) pow i = g(ring_of_num c p) pow j`
  (LABEL_TAC "base") THENL
   [X_GEN_TAC `a:(num->int->bool)#(num->int->bool)->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC PADIC_INERTIA_FIXED_VALUE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`padic_number_field p`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `a:(num->int->bool)#(num->int->bool)->bool`]
       RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC
       `field_extension(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
      SIMP_TAC[field_extension];
      X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `dq = FACT(extension_degree(padic_number_field p,lk:C ring)
               (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
  SUBGOAL_THEN
   `!z:C. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
          (!t. t IN gk ==> t z = z)
          ==> ?m. g z pow dq = g(ring_of_num c p) pow m`
  (LABEL_TAC "disc") THENL
   [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:C) IN kf` ASSUME_TAC THENL
     [USE_THEN "fix" (fun th ->
        REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(z:C) IN ring_carrier c`))]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`padic_number_field p`; `lk:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `(g:C->real)(ring_of_num c p)`; `z:C`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_FACT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:num` (X_CHOOSE_THEN `y1:num` ASSUME_TAC)) THEN
    EXISTS_TAC `y1 - x1:num` THEN
    MP_TAC(SPECL [`(g:C->real)(ring_of_num c p)`; `(g:C->real) z pow dq`;
                  `x1:num`; `y1:num`] REAL_POW_RATIO_LE_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`; `gk:(C->C)->bool`; `ring_of_num c p:C`;
    `dq:num`; `Ok:C->bool`] FIXED_UNIT_BALL_DISCRETE_DVR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "dq" THEN REWRITE_TAC[FACT_NZ];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
      EQ_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "ok1" (fun ok ->
          STRIP_ASSUME_TAC(MATCH_MP ok (ASSUME `(x:C) IN Ok`))) THEN
        SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
         [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "fix" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`)]) THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN USE_THEN "ok2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "fix" (fun th -> REWRITE_TAC
         [GSYM(MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`))]) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "units") MP_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `th:C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dec")
   (CONJUNCTS_THEN2 (LABEL_TAC "balls") (LABEL_TAC "vals")))))))) THEN
  USE_THEN "units" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `ring_of_num c p:C IN Ok` ASSUME_TAC THENL
   [USE_THEN "ok2" MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MP_TAC(ISPECL [`lk:C ring`; `p:num`] RING_OF_NUM) THEN
    EXPAND_TAC "lk" THEN REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dec" (MP_TAC o SPEC `ring_of_num c p:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:num` (X_CHOOSE_THEN `u:C`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`th:C`; `ee:num`; `u:C`] THEN
  USE_THEN "ok1" (fun ok ->
    STRIP_ASSUME_TAC(MATCH_MP ok (ASSUME `(th:C) IN Ok`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP ok (ASSUME `(u:C) IN Ok`))) THEN
  SUBGOAL_THEN `(th:C) IN ring_carrier c /\ (u:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (g:C->real) th` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `c:C ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "units" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(u:C) IN Ok`)]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `ring_of_num c p:C = ring_mul c (ring_pow c th 0) u` THEN
    REWRITE_TAC[ring_pow] THEN
    MP_TAC(ISPECL [`c:C ring`; `u:C`] RING_MUL_LID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `(g:C->real)(ring_of_num c p) < &1` THEN
    ASM_REWRITE_TAC[REAL_LT_REFL];
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    X_GEN_TAC `x:C` THEN STRIP_TAC THEN
    USE_THEN "vals" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "fix" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`)]) THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `padic_number_field p`; `lk:C ring`] FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `gb:num->C`) THEN
  MP_TAC(ISPECL
   [`p:num`; `lk:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `extension_degree(padic_number_field p,lk:C ring)
      (h:((num->int->bool)#(num->int->bool)->bool)->C)`; `gb:num->C`]
   PADIC_FINITE_EXTENSION_RAMIFICATION_INERTIA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated lk
     {x:C | integral_element (padic_integer_ring p,lk)
             ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
              padic_integer_inclusion p) x} =
    subring_generated c Ok`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `{x:C | integral_element (padic_integer_ring p,lk)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) x} = Ok`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
      EXPAND_TAC "lk" THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `c:C ring`;
        `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p`; `kf:C->bool`; `x:C`]
       INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
        ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
        FIRST_ASSUM(ASSUME_TAC o MATCH_MP
          RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
          EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
          X_GEN_TAC `y:num->int->bool` THEN DISCH_TAC THEN
          FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET] o
            check (fun th ->
              can (find_term is_abs) (concl th) = false &&
              free_in `kf:C->bool` (concl th) &&
              free_in `h:((num->int->bool)#(num->int->bool)->bool)->C`
                      (concl th))) THEN
          MATCH_MP_TAC FUN_IN_IMAGE THEN
          MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_CASES_TAC `(x:C) IN kf` THENL
       [ALL_TAC;
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        USE_THEN "ok1" (MP_TAC o C MATCH_MP (ASSUME `(x:C) IN Ok`)) THEN
        ASM_REWRITE_TAC[]] THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if can (find_term (fun u ->
                  is_const u && fst(dest_const u) = "integral_element"))
               (concl th)
        then REWRITE_TAC
              [GSYM(MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`))]
        else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THENL
       [DISCH_TAC THEN USE_THEN "ok2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        USE_THEN "ok1" (MP_TAC o C MATCH_MP (ASSUME `(x:C) IN Ok`)) THEN
        SIMP_TAC[]];
      EXPAND_TAC "lk" THEN
      MP_TAC(ISPECL [`c:C ring`; `kf:C->bool`; `Ok:C->bool`]
        SUBRING_GENERATED_SUBRING_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_INTER] THEN X_GEN_TAC `x:C` THEN
      EQ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ok1" (MP_TAC o C MATCH_MP (ASSUME `(x:C) IN Ok`)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `mm:C->bool` (X_CHOOSE_THEN `eq1:num`
   (X_CHOOSE_THEN `f1:num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))))) THEN
  SUBGOAL_THEN
   `mm = ideal_generated (subring_generated c Ok) {th:C}`
   (fun th -> SUBST_ALL_TAC th THEN FIRST_ASSUM ACCEPT_TAC) THEN
  MP_TAC(ISPECL [`subring_generated c (Ok:C->bool)`; `mm:C->bool`]
    LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `DVR(subring_generated c (Ok:C->bool))` THEN
    SIMP_TAC[DVR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c (Ok:C->bool)) = Ok`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
  ASM_CASES_TAC `(x:C) IN Ok` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated c (Ok:C->bool)`; `{th:C}`]
      IDEAL_GENERATED_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "units" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(x:C) IN Ok`)]) THEN
  USE_THEN "balls" (fun th ->
    MP_TAC(MATCH_MP (SPECL [`x:C`; `1`] th) (ASSUME `(x:C) IN Ok`))) THEN
  MP_TAC(ISPECL [`c:C ring`; `th:C`] RING_POW_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ok1" (fun ok ->
    STRIP_ASSUME_TAC(MATCH_MP ok (ASSUME `(x:C) IN Ok`))) THEN
  EQ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:C = ring_0 c` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_0 THEN ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "dec" (MP_TAC o SPEC `x:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:C`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(g:C->real) x = g th pow n` ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
      USE_THEN "ok1" (MP_TAC o C MATCH_MP (ASSUME `(w:C) IN Ok`)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_pow c (th:C) n IN ring_carrier c` ASSUME_TAC THENL
     [MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `ring_pow c (th:C) n`; `w:C`]
      ABSOLUTE_VALUE_MUL) THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `th:C`; `n:num`]
      ABSOLUTE_VALUE_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `x:C`
      then REWRITE_TAC[SYM th] else NO_TAC) THEN
    REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(g:C->real) th`; `n:num`; `1`] REAL_POW_LE_LT_1) THEN
  ASM_REWRITE_TAC[REAL_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `~((g:C->real) x = &1)` THEN
  ASM_REWRITE_TAC[real_pow]);;

(* ------------------------------------------------------------------------- *)
(* Free bases of algebras: the structure map only matters on the base ring,  *)
(* and an algebra with a free basis is a finite algebra.                     *)
(* ------------------------------------------------------------------------- *)

let FREE_BASIS_EQ_MAP = prove
 (`!(k:A ring) (l:B ring) h h' n g.
        (!x. x IN ring_carrier k ==> h x = h' x)
        ==> (free_basis (k,l) h n g <=> free_basis (k,l) h' n g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[free_basis] THEN
  SUBGOAL_THEN
   `!c:num->A.
        (!i. i < n ==> c i IN ring_carrier k)
        ==> ring_sum l {i | i < n}
                     (\i. ring_mul l ((h:A->B) (c i)) ((g:num->B) i)) =
            ring_sum l {i | i < n} (\i. ring_mul l (h' (c i)) (g i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(b <=> b') /\ (c <=> c') ==> (a /\ b /\ c <=> a /\ b' /\ c')`) THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC;
    AP_TERM_TAC THEN ABS_TAC] THEN
  ASM_CASES_TAC `!i. i < n ==> (c:num->A) i IN ring_carrier k` THEN
  ASM_SIMP_TAC[]);;

let FREE_BASIS_IMP_FINITE_ALGEBRA = prove
 (`!(k:A ring) (l:B ring) h n g.
        ring_homomorphism(k,l) h /\ free_basis (k,l) h n g
        ==> finite_algebra (k,l) h`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[FINITE_ALGEBRA_RING_SPAN] THEN
  EXISTS_TAC `IMAGE (g:num->B) {i | i < n}` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [free_basis]) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[RING_SPAN_SUBSET] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_SPAN_SUM THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(c:num->A) i IN ring_carrier k /\ (g:num->B) i IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SPAN_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The integral closure of a principal ideal domain in a finite extension of *)
(* its field of fractions, for subfields kq <= ll of one field c of          *)
(* characteristic zero: if rr is a subring of c whose fractions fill kq, the *)
(* elements of ll integral over rr are free over rr, of rank the degree of   *)
(* ll over kq (INTEGRAL_CLOSURE_FREE_BASIS for the map of the fraction field *)
(* of rr onto kq).                                                           *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_CLOSURE_FREE_BASIS_SUBFIELDS = prove
 (`!(c:C ring) rr kq ll.
        field c /\ ring_char c = 0 /\
        rr subring_of c /\ PID(subring_generated c rr) /\
        kq subfield_of c /\ ll subfield_of c /\
        rr SUBSET kq /\ kq SUBSET ll /\
        (!y. y IN kq
             ==> ?a b. a IN rr /\ b IN rr /\ ~(b = ring_0 c) /\
                       ring_mul c b y = a) /\
        finite_extension
          (subfield_generated c kq,subfield_generated c ll) I
        ==> ~(extension_degree
               (subfield_generated c kq,subfield_generated c ll) I = 0) /\
            ?w. free_basis
                 (subring_generated c rr,
                  subring_generated c
                   {x | x IN ll /\
                        integral_element (subring_generated c rr,c) I x})
                 I
                 (extension_degree
                   (subfield_generated c kq,subfield_generated c ll) I) w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC th THEN LABEL_TAC "fracs" (el 8 (CONJUNCTS th))) THEN
  ABBREV_TAC
   `n = extension_degree
         (subfield_generated c kq,subfield_generated c ll) (I:C->C)` THEN
  SUBGOAL_THEN
   `(!x:C. x IN rr ==> x IN kq) /\ (!x:C. x IN kq ==> x IN ll) /\
    (!x:C. x IN rr ==> x IN ll) /\ (!x:C. x IN ll ==> x IN ring_carrier c) /\
    (!x:C. x IN kq ==> x IN ring_carrier c) /\
    (!x:C. x IN rr ==> x IN ring_carrier c)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `ll:C->bool`] SUBFIELD_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(rr:C->bool) SUBSET kq` THEN
    UNDISCH_TAC `(kq:C->bool) SUBSET ll` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c rr) = (rr:C->bool) /\
    ring_carrier(subfield_generated c kq) = (kq:C->bool) /\
    ring_carrier(subring_generated c ll) = (ll:C->bool) /\
    ll subring_of c /\ kq subring_of c /\
    subfield_generated c ll = subring_generated c (ll:C->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                 SUBFIELD_IMP_SUBRING_OF] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBRING_EQ_SUBFIELD_GENERATED THEN
    UNDISCH_TAC `(ll:C->bool) subfield_of c` THEN SIMP_TAC[subfield_of];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `subfield_generated c (ll:C->bool)`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) else NO_TAC) THEN
  SUBGOAL_THEN
   `integral_domain(subring_generated c (rr:C->bool)) /\
    field(subring_generated c (ll:C->bool)) /\
    field(subfield_generated c (kq:C->bool)) /\
    integral_domain (c:C ring) /\ ~(ring_1 c:C = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_INTEGRAL_DOMAIN; FIELD_SUBFIELD_GENERATED;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `(ll:C->bool) subfield_of c` THEN SIMP_TAC[subfield_of];
      UNDISCH_TAC `field (c:C ring)` THEN SIMP_TAC[field]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (rr:C->bool),c) (I:C->C) /\
    ring_homomorphism
     (subring_generated c (rr:C->bool),subring_generated c (ll:C->bool))
     (I:C->C)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBRING_EQ_GEN] THEN
    SUBGOAL_THEN
     `ring_homomorphism (subring_generated c (rr:C->bool),c) (I:C->C)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
      ASM_REWRITE_TAC[IMAGE_I; SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC
   `frc = ring_fractionate (subring_generated c (rr:C->bool))
                          {a | ring_regular (subring_generated c rr) a}` THEN
  MP_TAC(ISPEC `subring_generated c (rr:C->bool)`
    FIELD_OF_FRACTIONS_FRACTION_RING) THEN
  ASM_REWRITE_TAC[field_of_fractions; CONJUNCT2 SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "frac"))) THEN
  MP_TAC(ISPECL
   [`subring_generated c (rr:C->bool)`; `subring_generated c (ll:C->bool)`;
    `I:C->C`] FRACTION_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN
    MP_TAC(ISPECL [`subring_generated c (rr:C->bool)`; `x:C`]
      INTEGRAL_DOMAIN_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`subring_generated c (ll:C->bool)`; `(I:C->C) x`]
      FIELD_UNIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[I_THM; CONJUNCT2 SUBRING_GENERATED] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `hf:(C#C->bool)->C`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hf"))) THEN
  SUBGOAL_THEN
   `ring_monomorphism
     (fraction_ring (subring_generated c (rr:C->bool)),
      subring_generated c (ll:C->bool)) (hf:(C#C->bool)->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`fraction_ring (subring_generated c (rr:C->bool))`;
      `subring_generated c (ll:C->bool)`; `hf:(C#C->bool)->C`]
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(MP_TAC o SPEC
     `ring_1 (fraction_ring (subring_generated c (rr:C->bool)))`) THEN
    REWRITE_TAC[RING_1] THEN
    MP_TAC(ISPECL
     [`fraction_ring (subring_generated c (rr:C->bool))`;
      `subring_generated c (ll:C->bool)`; `hf:(C#C->bool)->C`]
     RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a q. a IN rr /\
          q IN ring_carrier(fraction_ring (subring_generated c (rr:C->bool)))
          ==> (hf:(C#C->bool)->C) q IN ll /\
              hf(ring_mul (fraction_ring (subring_generated c rr))
                          ((frc:C->C#C->bool) a) q) =
              ring_mul c a (hf q) /\
              frc a IN ring_carrier(fraction_ring (subring_generated c rr))`
  (LABEL_TAC "hfmul") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(frc:C->C#C->bool) a IN
      ring_carrier(fraction_ring (subring_generated c (rr:C->bool)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated c (rr:C->bool)` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`fraction_ring (subring_generated c (rr:C->bool))`;
        `subring_generated c (ll:C->bool)`; `hf:(C#C->bool)->C`;
        `q:C#C->bool`] RING_HOMOMORPHISM_IN_CARRIER) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`fraction_ring (subring_generated c (rr:C->bool))`;
        `subring_generated c (ll:C->bool)`; `hf:(C#C->bool)->C`]
       RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(frc:C->C#C->bool) a`; `q:C#C->bool`]) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "hf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (hf:(C#C->bool)->C)
          (ring_carrier(fraction_ring (subring_generated c (rr:C->bool)))) =
    kq`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `q:C#C->bool` THEN DISCH_TAC THEN
      USE_THEN "frac" (MP_TAC o SPEC `q:C#C->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C`
        STRIP_ASSUME_TAC)) THEN
      USE_THEN "hfmul" (MP_TAC o SPECL [`b:C`; `q:C#C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "hf" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(a:C) IN rr`)]) THEN
      STRIP_TAC THEN
      UNDISCH_TAC `field(subfield_generated c (kq:C->bool))` THEN
      REWRITE_TAC[field] THEN
      DISCH_THEN(MP_TAC o SPEC `b:C` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED] THEN
      ANTS_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b':C` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(hf:(C#C->bool)->C) q = ring_mul c b' a` SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `!r b b' x a:A.
            b IN ring_carrier r /\ b' IN ring_carrier r /\
            x IN ring_carrier r /\ a IN ring_carrier r /\
            ring_mul r b b' = ring_1 r /\ a = ring_mul r b x
            ==> x = ring_mul r b' a`) THEN
        EXISTS_TAC `b:C` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "fracs" (MP_TAC o SPEC `y:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `b:C`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(frc:C->C#C->bool) a IN
        ring_carrier(fraction_ring (subring_generated c (rr:C->bool))) /\
        frc b IN ring_carrier(fraction_ring (subring_generated c rr)) /\
        ~(frc b = ring_0 (fraction_ring (subring_generated c rr)))`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL
         [`subring_generated c (rr:C->bool)`;
          `fraction_ring (subring_generated c (rr:C->bool))`;
          `frc:C->C#C->bool`; `b:C`] RING_MONOMORPHISM_EQ_0) THEN
        ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
        DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `subring_generated c (rr:C->bool)` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC
       `field(fraction_ring (subring_generated c (rr:C->bool)))` THEN
      REWRITE_TAC[field] THEN
      DISCH_THEN(MP_TAC o SPEC `(frc:C->C#C->bool) b` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:C#C->bool` STRIP_ASSUME_TAC) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC
       `ring_mul (fraction_ring (subring_generated c (rr:C->bool)))
                 ((frc:C->C#C->bool) a) v` THEN
      CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]] THEN
      USE_THEN "hfmul" (MP_TAC o SPECL [`b:C`; `v:C#C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`fraction_ring (subring_generated c (rr:C->bool))`;
        `subring_generated c (ll:C->bool)`; `hf:(C#C->bool)->C`]
       RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
      USE_THEN "hfmul" (MP_TAC o SPECL [`a:C`; `v:C#C->bool`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MATCH_MP_TAC(RING_RULE
       `!r b v y a:A.
          b IN ring_carrier r /\ v IN ring_carrier r /\
          y IN ring_carrier r /\ a IN ring_carrier r /\
          ring_1 r = ring_mul r b v /\ ring_mul r b y = a
          ==> y = ring_mul r a v`) THEN
      EXISTS_TAC `b:C` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:C->C`; `subfield_generated c (kq:C->bool)`;
    `subring_generated c (ll:C->bool)`] FINITE_EXTENSION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `gb:num->C`) THEN
  MP_TAC(ISPECL
   [`hf:(C#C->bool)->C`; `I:C->C`;
    `fraction_ring (subring_generated c (rr:C->bool))`;
    `subfield_generated c (kq:C->bool)`;
    `subring_generated c (ll:C->bool)`; `n:num`; `gb:num->C`]
   FREE_BASIS_EQ_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I] THEN
    UNDISCH_TAC
     `finite_extension
       (subfield_generated c (kq:C->bool),subring_generated c (ll:C->bool))
       (I:C->C)` THEN
    SIMP_TAC[finite_extension; field_extension];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:C->C`; `subfield_generated c (kq:C->bool)`;
      `subring_generated c (ll:C->bool)`] EXTENSION_DEGREE_EQ_0) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_of_num (fraction_ring (subring_generated c (rr:C->bool))) n =
      ring_0 (fraction_ring (subring_generated c rr)))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `hf:(C#C->bool)->C`) THEN
    MP_TAC(ISPECL
     [`fraction_ring (subring_generated c (rr:C->bool))`;
      `subring_generated c (ll:C->bool)`; `hf:(C#C->bool)->C`]
     RING_HOMOMORPHISM_RING_OF_NUM) THEN
    MP_TAC(ISPECL
     [`fraction_ring (subring_generated c (rr:C->bool))`;
      `subring_generated c (ll:C->bool)`; `hf:(C#C->bool)->C`]
     RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED;
                CONJUNCT2 SUBRING_GENERATED] THEN
    REWRITE_TAC[RING_OF_NUM_EQ_0] THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`subring_generated c (rr:C->bool)`; `subring_generated c (ll:C->bool)`;
    `hf:(C#C->bool)->C`; `n:num`; `gb:num->C`]
   INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num->C` (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC `w:num->C` THEN
  MP_TAC(ISPECL
   [`subring_generated c (rr:C->bool)`;
    `subring_generated c
      {x:C | x IN ll /\
             integral_element (subring_generated c rr,c) I x}`;
    `(hf:(C#C->bool)->C) o (frc:C->C#C->bool)`; `I:C->C`; `n:num`;
    `w:num->C`] FREE_BASIS_EQ_MAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM; I_THM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `{x:C | integral_element
            (subring_generated c rr,subring_generated c ll)
            ((hf:(C#C->bool)->C) o (frc:C->C#C->bool)) x} =
    ll INTER {x | integral_element (subring_generated c rr,c) I x}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    MP_TAC(ISPECL
     [`subring_generated c (rr:C->bool)`; `subring_generated c (ll:C->bool)`;
      `(hf:(C#C->bool)->C) o (frc:C->C#C->bool)`; `I:C->C`; `x:C`]
     INTEGRAL_ELEMENT_EQ_MAP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM; I_THM]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`subring_generated c (rr:C->bool)`; `c:C ring`; `I:C->C`;
      `ll:C->bool`; `x:C`] INTEGRAL_ELEMENT_SUBRING_GENERATED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IMAGE_I; SUBSET]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJ_ACI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subring_generated c
      {x:C | x IN ll /\ integral_element (subring_generated c rr,c) I x} =
    subring_generated (subring_generated c ll)
      {x:C | integral_element
              (subring_generated c rr,subring_generated c ll)
              ((hf:(C#C->bool)->C) o (frc:C->C#C->bool)) x}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`c:C ring`; `ll:C->bool`;
      `ll INTER
       {x:C | integral_element (subring_generated c rr,c) I x}`]
     SUBRING_GENERATED_SUBRING_GENERATED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_OF_INTER THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN
    CONV_TAC TAUT;
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The level field N = M(s) of a finite set s. The set km of the elements    *)
(* fixed by the inertia elements that fix z0, and the set kn of those fixed  *)
(* by the inertia elements that fix z0 and s, are subfields of c containing  *)
(* the image of Q_p, and kn = km(s) is a finite extension of km, since the   *)
(* elements of s are algebraic over Q_p (PADIC_TAME_LEVEL_EXTENSION). So the *)
(* n!-th powers of the absolute values of kn, n = [kn:km], are powers of     *)
(* g(z0), the unit ball Os of kn is a discrete valuation ring, and it is the *)
(* integral closure in kn of the unit ball Om of km: a free Om-module of     *)
(* rank n by INTEGRAL_CLOSURE_FREE_BASIS_SUBFIELDS, with the same residues   *)
(* as Om, since every residue class of the unit ball of c contains 0 or a    *)
(* root of unity of order prime to p (PADIC_TAME_LEVEL_INTEGERS).            *)
(* ------------------------------------------------------------------------- *)

let PADIC_TAME_LEVEL_EXTENSION = prove
 (`!p (c:C ring) h g e z0 s km kn.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        FINITE s /\ s SUBSET ring_carrier c /\
        km = {x | x IN ring_carrier c /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x} /\
        kn = {x | x IN ring_carrier c /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0 /\ (!x. x IN s ==> t x = x)
                      ==> t x = x}
        ==> km subfield_of c /\ kn subfield_of c /\ km SUBSET kn /\
            IMAGE h (ring_carrier(padic_number_field p)) SUBSET km /\
            finite_extension
              (subfield_generated c km,subfield_generated c kn) I`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `ou = {x:C | x IN ring_carrier c /\ g x <= &1 /\
                !t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1)
                    ==> t x = x}` THEN
  SUBGOAL_THEN
   `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_carrier(padic_number_field p)) SUBSET km`
  ASSUME_TAC THENL
   [EXPAND_TAC "km" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:(num->int->bool)#(num->int->bool)->bool` THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `km = ring_carrier(subfield_generated c (z0 INSERT ou:C->bool)) /\
    kn = ring_carrier(subfield_generated c (s UNION z0 INSERT ou:C->bool))`
  (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THENL
   [CONJ_TAC THENL [EXPAND_TAC "km"; EXPAND_TAC "kn"] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    ASM_CASES_TAC `(x:C) IN ring_carrier c` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL
       [`p:num`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
        `e:num`; `z0:C`; `ou:C->bool`; `x:C`] PADIC_TAME_FIXED_FIELD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      MP_TAC(ISPECL [`c:C ring`; `z0 INSERT ou:C->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`p:num`; `c:C ring`;
        `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
        `e:num`; `z0:C`; `s:C->bool`; `ou:C->bool`; `x:C`]
       PADIC_TAME_LEVEL_FIXED_FIELD) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      MP_TAC(ISPECL [`c:C ring`; `s UNION z0 INSERT ou:C->bool`]
        RING_CARRIER_SUBFIELD_GENERATED_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `x:C`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `!x:C. x IN s
          ==> algebraic_over (subfield_generated c (z0 INSERT ou),c) I x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:((num->int->bool)#(num->int->bool)->bool)->C`; `I:C->C`;
      `padic_number_field p`; `subfield_generated c (z0 INSERT ou:C->bool)`;
      `c:C ring`; `x:C`] ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[I_O_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
        `padic_number_field p`; `c:C ring`;
        `ring_carrier(subfield_generated c (z0 INSERT ou:C->bool))`]
       FIELD_EXTENSION_INTO_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
      SIMP_TAC[field_extension];
      MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      MP_TAC(ISPECL [`c:C ring`; `z0 INSERT ou:C->bool`]
        FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[field_extension];
      UNDISCH_TAC
       `algebraic_extension(padic_number_field p,c)
         (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
      REWRITE_TAC[algebraic_extension] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      UNDISCH_TAC `(s:C->bool) SUBSET ring_carrier c` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:C->C`; `subfield_generated c (z0 INSERT ou:C->bool)`; `c:C ring`;
    `s:C->bool`] FINITE_FINITELY_GENERATED_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL
   [`I:C->C`; `subfield_generated c (z0 INSERT ou:C->bool)`; `c:C ring`;
    `s:C->bool`] FIELD_ALGEBRAIC_EXTENSION) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; IMAGE_I] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP SUBRING_EQ_SUBFIELD_GENERATED) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_UNION_LEFT] THEN
  SUBST1_TAC(SET_RULE
   `(z0 INSERT ou) UNION s = s UNION (z0 INSERT ou:C->bool)`) THEN
  REWRITE_TAC[]);;

let PADIC_TAME_LEVEL_INTEGERS = prove
 (`!p (c:C ring) h g e z0 s Om Os.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier c
             ==> (g x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) x)) /\
        ~(p divides e) /\ z0 IN ring_carrier c /\
        ring_pow c z0 e = ring_of_num c p /\
        FINITE s /\ s SUBSET ring_carrier c /\
        Om = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0
                      ==> t x = x} /\
        Os = {x | x IN ring_carrier c /\ g x <= &1 /\
                  !t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0 /\ (!x. x IN s ==> t x = x)
                      ==> t x = x}
        ==> Os subring_of c /\ Om SUBSET Os /\
            DVR(subring_generated c Os) /\
            (!x. x IN Os
                 ==> (ring_unit (subring_generated c Os) x <=> g x = &1)) /\
            (?th. th IN Os /\ ~(th = ring_0 c) /\ g th < &1 /\
                  ring_irreducible (subring_generated c Os) th /\
                  !x. x IN Os /\ ~(x = ring_0 c)
                      ==> ?n w. w IN Os /\ g w = &1 /\
                                x = ring_mul c (ring_pow c th n) w) /\
            (?d b. ~(d = 0) /\
                   free_basis (subring_generated c Om,subring_generated c Os)
                              I d b) /\
            finite_algebra (subring_generated c Om,subring_generated c Os) I /\
            ring_monomorphism
              (subring_generated c Om,subring_generated c Os) I /\
            (!x. x IN ring_carrier(subring_generated c Os)
                 ==> ?a. a IN ring_carrier(subring_generated c Om) /\
                         ~ring_unit (subring_generated c Os)
                           (ring_sub (subring_generated c Os) x (I a))) /\
            (!y. y IN ring_carrier c /\
                 (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!y. y IN ring_carrier c /\ g y <= &1
                           ==> g(ring_sub c (t y) y) < &1) /\
                      t z0 = z0 /\ (!x. x IN s ==> t x = x)
                      ==> t y = y)
                 ==> ?n. ring_mul c (ring_pow c z0 n) y IN Os)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_var(lhand(concl th))))) THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`; `e:num`; `z0:C`] PADIC_TAME_UNIFORMIZER_ABS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC
   `ou = {x:C | x IN ring_carrier c /\ g x <= &1 /\
                !t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1)
                    ==> t x = x}` THEN
  ABBREV_TAC
   `km = {x:C | x IN ring_carrier c /\
                !t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    t z0 = z0
                    ==> t x = x}` THEN
  ABBREV_TAC
   `kn = {x:C | x IN ring_carrier c /\
                !t. t IN group_carrier
                          (galois_group(padic_number_field p,c) h) /\
                    (!y. y IN ring_carrier c /\ g y <= &1
                         ==> g(ring_sub c (t y) y) < &1) /\
                    t z0 = z0 /\ (!x. x IN s ==> t x = x)
                    ==> t x = x}` THEN
  ABBREV_TAC
   `gs = {t:C->C | t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0 /\ (!x. x IN s ==> t x = x)}` THEN
  SUBGOAL_THEN
   `(!x:C. x IN Om ==> x IN km /\ g x <= &1) /\
    (!x:C. x IN km /\ g x <= &1 ==> x IN Om) /\
    (!x:C. x IN Os ==> x IN kn /\ g x <= &1) /\
    (!x:C. x IN kn /\ g x <= &1 ==> x IN Os)`
  (CONJUNCTS_THEN2 (LABEL_TAC "om1") (CONJUNCTS_THEN2 (LABEL_TAC "om2")
    (CONJUNCTS_THEN2 (LABEL_TAC "os1") (LABEL_TAC "os2")))) THENL
   [MAP_EVERY EXPAND_TAC ["Om"; "Os"; "km"; "kn"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C. x IN km
           ==> x IN ring_carrier c /\
               !t. t IN group_carrier
                         (galois_group(padic_number_field p,c) h) /\
                   (!y. y IN ring_carrier c /\ g y <= &1
                        ==> g(ring_sub c (t y) y) < &1) /\
                   t z0 = z0
                   ==> t x = x) /\
    (!x:C. x IN ring_carrier c /\
           (!t. t IN group_carrier
                      (galois_group(padic_number_field p,c) h) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                t z0 = z0
                ==> t x = x)
           ==> x IN km) /\
    (!x:C. x IN ring_carrier c /\
           (!t. t IN group_carrier
                      (galois_group(padic_number_field p,c) h) /\
                (!y. y IN ring_carrier c /\ g y <= &1
                     ==> g(ring_sub c (t y) y) < &1) /\
                t z0 = z0 /\ (!x. x IN s ==> t x = x)
                ==> t x = x)
           ==> x IN kn)`
  (CONJUNCTS_THEN2 (LABEL_TAC "km1") (CONJUNCTS_THEN2 (LABEL_TAC "km2")
    (LABEL_TAC "kn2"))) THENL
   [MAP_EVERY EXPAND_TAC ["km"; "kn"] THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t:C->C. t IN gs ==> ring_homomorphism(c,c) t) /\
    (!t:C->C. t IN gs ==> t z0 = z0) /\
    (!x:C. x IN ring_carrier c
           ==> ((!t. t IN gs ==> t x = x) <=> x IN kn))`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "fix"))) THENL
   [MAP_EVERY EXPAND_TAC ["gs"; "kn"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN REWRITE_TAC[IN_GALOIS_GROUP] THEN
      STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_automorphism]) THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      SIMP_TAC[];
      X_GEN_TAC `x:C` THEN DISCH_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `e:num`; `z0:C`; `s:C->bool`; `km:C->bool`; `kn:C->bool`]
   PADIC_TAME_LEVEL_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `g:C->real`; `e:num`; `z0:C`; `ou:C->bool`; `Om:C->bool`]
   PADIC_TAME_INTEGERS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "omfrac")))))))) THEN
  SUBGOAL_THEN
   `(km:C->bool) SUBSET ring_carrier c /\ kn SUBSET ring_carrier c /\
    km subring_of c /\ kn subring_of c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET;
      MATCH_MP_TAC SUBFIELD_OF_IMP_SUBSET;
      MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF;
      MATCH_MP_TAC SUBFIELD_IMP_SUBRING_OF] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C. x IN km ==> x IN kn) /\ (!x:C. x IN kn ==> x IN ring_carrier c)`
  (CONJUNCTS_THEN2 (LABEL_TAC "kmn") (LABEL_TAC "knc")) THENL
   [UNDISCH_TAC `(km:C->bool) SUBSET kn` THEN
    UNDISCH_TAC `(kn:C->bool) SUBSET ring_carrier c` THEN
    REWRITE_TAC[SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subfield_generated c kn = subring_generated c (kn:C->bool) /\
    ring_carrier(subring_generated c kn) = kn /\
    ring_carrier(subfield_generated c km) = (km:C->bool)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUBRING_EQ_SUBFIELD_GENERATED THEN
      UNDISCH_TAC `(kn:C->bool) subfield_of c` THEN SIMP_TAC[subfield_of];
      MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `subfield_generated c (kn:C->bool)`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else NO_TAC) THEN
  SUBGOAL_THEN
   `nonarchimedean_absolute_value (subring_generated c (kn:C->bool))
                                  (g:C->real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBRING_GENERATED THEN
    EXISTS_TAC `ring_carrier(c:C ring)` THEN
    SIMP_TAC[SUBRING_GENERATED_REFL; SUBSET_REFL] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `nonarchimedean_absolute_value c (g:C->real)`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z0:C) IN km /\ z0 IN kn` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [USE_THEN "om1" (MP_TAC o C MATCH_MP (ASSUME `(z0:C) IN Om`)) THEN
      SIMP_TAC[];
      USE_THEN "kmn" MATCH_ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `dn = extension_degree
          (subfield_generated c (km:C->bool),subring_generated c (kn:C->bool))
          (I:C->C)` THEN
  SUBGOAL_THEN
   `!u:C. u IN km /\ ~(u = ring_0 c)
          ==> ?i j. g u * g z0 pow i = g z0 pow j`
  (LABEL_TAC "base") THENL
   [X_GEN_TAC `u:C` THEN STRIP_TAC THEN
    USE_THEN "km1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(u:C) IN km`))) THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `e:num`; `z0:C`; `u:C`] PADIC_TAME_VALUE_NAT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:C. z IN ring_carrier c /\ ~(z = ring_0 c) /\ g z <= &1 /\
          (!t. t IN gs ==> t z = z)
          ==> ?m. g z pow (FACT dn) = g z0 pow m`
  (LABEL_TAC "disc") THENL
   [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:C) IN kn` ASSUME_TAC THENL
     [USE_THEN "fix" (fun th ->
        REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(z:C) IN ring_carrier c`))]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subfield_generated c (km:C->bool)`;
      `subring_generated c (kn:C->bool)`; `I:C->C`; `g:C->real`;
      `(g:C->real) z0`; `z:C`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_FACT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[I_THM; CONJUNCT2 SUBFIELD_GENERATED;
                      CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:num` (X_CHOOSE_THEN `y1:num` ASSUME_TAC)) THEN
    EXISTS_TAC `y1 - x1:num` THEN
    MP_TAC(SPECL [`(g:C->real) z0`; `(g:C->real) z pow (FACT dn)`;
                  `x1:num`; `y1:num`] REAL_POW_RATIO_LE_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
      EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`c:C ring`; `g:C->real`; `gs:(C->C)->bool`; `z0:C`; `FACT dn`;
    `Os:C->bool`] FIXED_UNIT_BALL_DISCRETE_DVR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FACT_NZ] THEN MAP_EVERY EXPAND_TAC ["Os"; "gs"] THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "units") MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `th:C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dec")
   (K ALL_TAC))))))) THEN
  SUBGOAL_THEN `(Om:C->bool) SUBSET Os` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "om1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:C) IN Om`))) THEN
    USE_THEN "os2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "kmn" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c Om) = (Om:C->bool) /\
    ring_carrier(subring_generated c Os) = (Os:C->bool)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (subring_generated c (Om:C->bool),c) (I:C->C) /\
    ring_monomorphism
     (subring_generated c (Om:C->bool),subring_generated c (Os:C->bool))
     (I:C->C)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      MATCH_MP_TAC RING_MONOMORPHISM_INTO_SUBRING THEN
      ASM_REWRITE_TAC[IMAGE_I]] THEN
    REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (padic_integer_ring p,c)
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      padic_integer_inclusion p) /\
    IMAGE ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p)
          (ring_carrier(padic_integer_ring p)) SUBSET Om`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
    ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `y:num->int->bool` THEN DISCH_TAC THEN
      USE_THEN "om2" MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[o_THM] THEN
        UNDISCH_TAC
         `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                (ring_carrier(padic_number_field p)) SUBSET km` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN
         `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
           padic_integer_inclusion p) y IN ring_carrier c`
        ASSUME_TAC THENL
         [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
          EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        FIRST_ASSUM(fun th ->
          if can (find_term (fun u ->
                    is_const u && fst(dest_const u) = "integral_element"))
                 (concl th)
          then REWRITE_TAC[MATCH_MP th (ASSUME
           `((h:((num->int->bool)#(num->int->bool)->bool)->C) o
             padic_integer_inclusion p) y IN ring_carrier c`)]
          else NO_TAC) THEN
        MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `Om:C->bool`; `km:C->bool`; `kn:C->bool`]
    INTEGRAL_CLOSURE_FREE_BASIS_SUBFIELDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `DVR(subring_generated c (Om:C->bool))` THEN
      SIMP_TAC[DVR];
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
      USE_THEN "om1" (MP_TAC o C MATCH_MP (ASSUME `(x:C) IN Om`)) THEN
      SIMP_TAC[];
      X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      USE_THEN "km1" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:C) IN km`))) THEN
      USE_THEN "omfrac" (MP_TAC o SPEC `y:C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
      MAP_EVERY EXISTS_TAC
       [`ring_mul c (ring_pow c z0 n) y:C`; `ring_pow c z0 n:C`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`c:C ring`; `z0:C`; `n:num`] FIELD_POW_EQ_0) THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `w:num->C`)) THEN
  SUBGOAL_THEN
   `{x:C | x IN kn /\ integral_element (subring_generated c Om,c) I x} = Os`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:C` THEN
    EQ_TAC THENL
     [STRIP_TAC THEN USE_THEN "os2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`subring_generated c (Om:C->bool)`; `c:C ring`; `I:C->C`;
        `g:C->real`; `x:C`] NONARCHIMEDEAN_ABSOLUTE_VALUE_INTEGRAL) THEN
      ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      X_GEN_TAC `a:C` THEN DISCH_TAC THEN
      USE_THEN "om1" (MP_TAC o C MATCH_MP (ASSUME `(a:C) IN Om`)) THEN
      SIMP_TAC[];
      DISCH_TAC THEN
      USE_THEN "os1" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:C) IN Os`))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
       [USE_THEN "knc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`padic_integer_ring p`; `c:C ring`;
        `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         padic_integer_inclusion p`; `Om:C->bool`; `x:C`]
       INTEGRAL_ELEMENT_OVER_SUBRING) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(fun th ->
        if can (find_term (fun u ->
                  is_const u && fst(dest_const u) = "integral_element"))
               (concl th)
        then REWRITE_TAC
              [GSYM(MATCH_MP th (ASSUME `(x:C) IN ring_carrier c`))]
        else NO_TAC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `th:C` THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY EXISTS_TAC
     [`extension_degree
        (subfield_generated c (km:C->bool),subfield_generated c (kn:C->bool))
        (I:C->C)`; `w:num->C`] THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC FREE_BASIS_IMP_FINITE_ALGEBRA THEN
    MAP_EVERY EXISTS_TAC
     [`extension_degree
        (subfield_generated c (km:C->bool),subfield_generated c (kn:C->bool))
        (I:C->C)`; `w:num->C`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM; ALL_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[I_THM; RING_SUB_SUBRING_GENERATED] THEN
    X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    USE_THEN "os1" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:C) IN Os`))) THEN
    SUBGOAL_THEN `(x:C) IN ring_carrier c` ASSUME_TAC THENL
     [USE_THEN "knc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `x:C`] PADIC_UNIT_BALL_RESIDUE_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]) THEN
    DISCH_THEN(X_CHOOSE_THEN `z:C` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "zc") ASSUME_TAC))) THEN
    SUBGOAL_THEN `(z:C) IN Om` ASSUME_TAC THENL
     [USE_THEN "zc" (DISJ_CASES_THEN2 SUBST1_TAC
       (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THENL
       [MATCH_MP_TAC IN_SUBRING_0 THEN ASM_REWRITE_TAC[];
        USE_THEN "om2" MATCH_MP_TAC THEN CONJ_TAC THENL
         [USE_THEN "km2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
          MP_TAC(ISPECL
           [`p:num`; `c:C ring`;
            `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
            `t:C->C`] PADIC_INERTIA_EQ_FIXES_ROOTS_OF_UNITY) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `n:num` THEN
          ASM_REWRITE_TAC[];
          MATCH_MP_TAC REAL_EQ_IMP_LE THEN
          MATCH_MP_TAC ABSOLUTE_VALUE_ROOT_OF_UNITY THEN
          MAP_EVERY EXISTS_TAC [`c:C ring`; `n:num`] THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC `~(p divides 0)` THEN REWRITE_TAC[DIVIDES_0]]];
      ALL_TAC] THEN
    EXISTS_TAC `z:C` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_sub c x z:C IN Os` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(Om:C->bool) SUBSET Os` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "units" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `ring_sub c x z:C IN Os`)]) THEN
    UNDISCH_TAC `(g:C->real)(ring_sub c x z) < &1` THEN REAL_ARITH_TAC;
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `e:num`; `z0:C`; `y:C`] PADIC_TAME_DENOMINATOR) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    USE_THEN "os2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC[];
      USE_THEN "kn2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

the_interface := padic_tame_level_saved_interface;;
type_invention_error := padic_tame_level_saved_tie;;
