(* ========================================================================= *)
(* Local fields: the Kummer inertia statement. Let c be an algebraically     *)
(* closed field,                                                             *)
(* algebraic over Q_p along h, and g a nonarchimedean absolute value on c    *)
(* whose unit ball is the integral closure of Z_p. Such a g exists: take the *)
(* g of PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE                             *)
(* (FLT/localfield_absval.ml). The inertia elements are the t in Gal(c/Q_p)  *)
(* with g(t z - z) < 1 whenever g z <= 1. Let the u_i (i < n) be units,      *)
(* g(u_i) = 1, fixed by every inertia element, with p-th roots b_i, and let  *)
(* x be a nonzero element of Q_p whose valuation is not divisible by p. Then *)
(* every p-th root y of h(x) is moved by an inertia element that fixes the   *)
(* p-th roots of unity and every b_i                                         *)
(* (PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA).                                 *)
(*                                                                           *)
(* Section 1 has the field theory: Kummer descent by p-th roots, the degree  *)
(* of a primitive p-th root of unity, a degree criterion for simple          *)
(* extensions, and an algebraic closure of the prime field. Section 2 has    *)
(* nonarchimedean absolute values and their value groups in finite           *)
(* extensions. Section 3 treats the inertia group I of c over Q_p: it is     *)
(* closed in the Krull topology, and its fixed field has the value group of  *)
(* Q_p, by Krasner's lemma and the inertia groups of Qbar. Section 4 proves  *)
(* the theorem, first for the g normalized by g(h x) = p^-v(x).              *)
(* ========================================================================= *)

needs "FLT/localfield_l2g.ml";;

(* ------------------------------------------------------------------------- *)
(* Field theory. In a field with exactly p p-th roots of unity, p prime,     *)
(* every one is a power of any one other than 1                              *)
(* (FIELD_ROOTS_OF_UNITY_PRIME_GENERATOR). If c is Galois over kk, kk        *)
(* contains the p-th roots of unity, the b_i^p and y^p are in kk, and y is   *)
(* in kk(b_0, ..., b_(n-1)), then y = w b_0^a_0 ... b_(n-1)^a_(n-1) with w   *)
(* in kk (KUMMER_ROOT_DESCENT): for one root b, an s in Gal(c/kk) with       *)
(* s b = zeta b, zeta /= 1, has s y = zeta^a y, and w = y / b^a is fixed by  *)
(* every power of s, hence by all of Gal(c/kk), which agrees with a power of *)
(* s on kk(b) (KUMMER_ROOT_DESCENT_STEP). Adjoining a primitive p-th root of *)
(* unity has degree at most p - 1, as it is a root of cyclotomic_poly        *)
(* (EXTENSION_DEGREE_PRIME_ROOT_OF_UNITY_LE). If x is in K(y) and y is a     *)
(* root of a nonzero polynomial over K of degree at most [K(x):K], then y is *)
(* in K(x), by the tower law (SIMPLE_EXTENSION_ROOT_DEGREE_LE). The prime    *)
(* field of any field has an algebraic closure on the type C#num             *)
(* (ALGEBRAIC_CLOSURE_PRIME_SUBFIELD_EXISTS).                                *)
(* ------------------------------------------------------------------------- *)

let FIELD_ROOTS_OF_UNITY_PRIME_GENERATOR = prove
 (`!(r:A ring) p z x.
        field r /\ prime p /\
        {x | x IN ring_carrier r /\ ring_pow r x p = ring_1 r} HAS_SIZE p /\
        z IN ring_carrier r /\ ring_pow r z p = ring_1 r /\ ~(z = ring_1 r) /\
        x IN ring_carrier r /\ ring_pow r x p = ring_1 r
        ==> ?a. a < p /\ x = ring_pow r z a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_order r (z:A) = p` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_order r (z:A) divides p` MP_TAC THENL
     [ASM_MESON_TAC[RING_POW_EQ_1]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [prime]) THEN
    DISCH_THEN(fun th -> DISCH_THEN(DISJ_CASES_TAC o MATCH_MP th)) THEN
    ASM_SMT_TAC[RING_ORDER_EQ_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_regular r (z:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_REGULAR] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_pow r (ring_0 r:A) p = ring_1 r` THEN
    ASM_REWRITE_TAC[RING_POW_ZERO] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_pow r (z:A)) {a | a < p} =
    {x | x IN ring_carrier r /\ ring_pow r x p = ring_1 r}`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE] o
      check (fun th -> is_binary "HAS_SIZE" (concl th))) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `a:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_POW] THEN
      ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      MATCH_MP_TAC HAS_SIZE_CARD THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      UNDISCH_TAC `ring_pow r (z:A) i = ring_pow r z j` THEN
      ASM_SIMP_TAC[RING_POW_EQ] THEN ASM_MESON_TAC[CONG; MOD_LT]];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

let KUMMER_ROOT_DESCENT_STEP = prove
 (`!(c:C ring) kk p b y.
        kk subfield_of c /\ galois_extension(subfield_generated c kk,c) I /\
        prime p /\
        {z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} HAS_SIZE p /\
        {z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} SUBSET kk /\
        b IN ring_carrier c /\ ring_pow c b p IN kk /\
        y IN ring_carrier(subfield_generated c (b INSERT kk)) /\
        ring_pow c y p IN kk
        ==> ?w a. w IN kk /\ y = ring_mul c w (ring_pow c b a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_NORMAL_EXTENSION; NORMAL_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kk:C->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c ((b:C) INSERT kk)) subfield_of c /\
    b IN ring_carrier(subfield_generated c (b INSERT kk)) /\
    kk SUBSET ring_carrier(subfield_generated c (b INSERT kk)) /\
    (y:C) IN ring_carrier c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[];
      REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN ASM SET_TAC[];
      ASM_MESON_TAC[SUBFIELD_OF_IMP_SUBSET; SUBFIELD_SUBFIELD_GENERATED;
                    SUBSET]];
    ALL_TAC] THEN
  ABBREV_TAC `l = ring_carrier(subfield_generated c ((b:C) INSERT kk))` THEN
  (* the trivial cases b IN kk and y = 0 *)
  ASM_CASES_TAC `(b:C) IN kk` THENL
   [SUBGOAL_THEN `(y:C) IN kk` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:C) IN l` THEN EXPAND_TAC "l" THEN
      SUBGOAL_THEN `(b:C) INSERT kk = kk` SUBST1_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`y:C`; `0`] THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_RID];
    ALL_TAC] THEN
  ASM_CASES_TAC `y:C = ring_0 c` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 c:C`; `0`] THEN
    ASM_SIMP_TAC[IN_SUBFIELD_0; RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b:C = ring_0 c)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SUBFIELD_0]; ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(subfield_generated c kk,c) (I:C->C)` THEN
  (* elements of G are automorphisms fixing kk, and kk is their fixed field *)
  SUBGOAL_THEN
   `(!f. f IN group_carrier G ==> ring_homomorphism(c,c) (f:C->C)) /\
    (!f x. f IN group_carrier G /\ x IN ring_carrier c
           ==> (f:C->C) x IN ring_carrier c) /\
    (!f x. f IN group_carrier G /\ x IN kk ==> (f:C->C) x = x) /\
    (!x. x IN ring_carrier c /\ (!f. f IN group_carrier G ==> f x = x)
         ==> (x:C) IN kk) /\
    group_mul G = ((o):(C->C)->(C->C)->(C->C)) /\ group_id G = (I:C->C)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GALOIS_GROUP_RING_HOMOMORPHISM];
      MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER];
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`I:C->C`; `f:C->C`; `subfield_generated c (kk:C->bool)`;
                     `c:C ring`; `x:C`] GALOIS_GROUP_FIXES) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; I_THM];
      MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (kk:C->bool)`;
                     `c:C ring`] FIXED_FIELD_GALOIS_GROUP) THEN
      ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I] THEN
      REWRITE_TAC[fixed_field; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[GALOIS_GROUP];
      REWRITE_TAC[GALOIS_GROUP]];
    ALL_TAC] THEN
  (* for f in G and a p-th root z of an element of kk, f z / z is in mu_p *)
  SUBGOAL_THEN
   `!f z. f IN group_carrier G /\ z IN ring_carrier c /\ ~(z = ring_0 c) /\
          ring_pow c z p IN kk
          ==> ?u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c /\
                  (f:C->C) z = ring_mul c u z`
  (LABEL_TAC "rt") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c,c) (f:C->C)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `ring_mul c ((f:C->C) z) (ring_inv c z)` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; GSYM RING_MUL_ASSOC; FIELD_MUL_LINV;
                 RING_MUL_RID; RING_MUL_POW] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th)]) o
      check (fun th -> concl th = `ring_homomorphism(c,c) (f:C->C)`)) THEN
    ASM_SIMP_TAC[GSYM RING_INV_POW] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `?s. s IN group_carrier G /\ ~((s:C->C) b = b)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(c,c) (s:C->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* zt = s(b)/b is a p-th root of unity other than 1, and lies in kk *)
  USE_THEN "rt" (MP_TAC o SPECL [`s:C->C`; `b:C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zt:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `~(zt = ring_1 c) /\ (zt:C) IN kk /\ ~(zt = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((s:C->C) b = b)` THEN ASM_SIMP_TAC[RING_MUL_LID];
      UNDISCH_TAC
       `{z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} SUBSET
        (kk:C->bool)` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_pow c (ring_0 c:C) p = ring_1 c` THEN
      ASM_SIMP_TAC[RING_POW_ZERO] THEN ASM_SMT_TAC[FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN ring_carrier c /\ ring_pow c u p = ring_1 c
        ==> ?j. j < p /\ u = ring_pow c (zt:C) j`
  (LABEL_TAC "gen") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC FIELD_ROOTS_OF_UNITY_PRIME_GENERATOR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* s(y) = zt^a y, and w = y / b^a is fixed by s *)
  SUBGOAL_THEN `?a. (s:C->C) y = ring_mul c (ring_pow c zt a) y`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "rt" (MP_TAC o SPECL [`s:C->C`; `y:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC) THEN
    USE_THEN "gen" (MP_TAC o SPEC `u:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul c (y:C) (ring_inv c (ring_pow c b a)) IN ring_carrier c /\
    ring_mul c y (ring_inv c (ring_pow c b a)) IN l /\
    ring_mul c (ring_mul c y (ring_inv c (ring_pow c b a))) (ring_pow c b a) =
    y`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_POW];
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN
      ASM_SIMP_TAC[IN_SUBFIELD_INV; IN_SUBFIELD_POW];
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_POW; RING_INV] THEN
      ASM_SIMP_TAC[FIELD_MUL_LINV; RING_POW; FIELD_POW_EQ_0; RING_MUL_RID]];
    ALL_TAC] THEN
  ABBREV_TAC `w = ring_mul c (y:C) (ring_inv c (ring_pow c b a))` THEN
  SUBGOAL_THEN `(s:C->C) w = w` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`c:C ring`; `ring_mul c (ring_pow c zt a) (ring_pow c b a):C`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_MUL; RING_POW;
                 INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_POW_EQ_0] THEN
    SUBGOAL_THEN
     `ring_mul c ((s:C->C) w)
       (ring_mul c (ring_pow c zt a) (ring_pow c b a)) =
      ring_mul c (ring_pow c zt a) (ring_mul c w (ring_pow c b a))`
    MP_TAC THENL
     [SUBGOAL_THEN
       `ring_mul c (ring_pow c zt a) (ring_pow c b a) =
        (s:C->C) (ring_pow c b a)`
      SUBST1_TAC THENL
       [FIRST_ASSUM((fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) o
          check (fun th -> concl th = `ring_homomorphism(c,c) (s:C->C)`)) THEN
        ASM_SIMP_TAC[RING_MUL_POW];
        ALL_TAC] THEN
      FIRST_ASSUM((fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL th); RING_POW]) o
        check (fun th -> concl th = `ring_homomorphism(c,c) (s:C->C)`));
      MATCH_MP_TAC(RING_RULE
       `ring_mul r sw (ring_mul r z bt) = ring_mul r z (ring_mul r w bt)
        ==> ring_mul r (ring_mul r z bt) sw =
            ring_mul r (ring_mul r z bt) (w:B)`)
      THEN ASM_SIMP_TAC[RING_POW]];
    ALL_TAC] THEN
  (* every f in G agrees with a power of s on b and kk, hence on w *)
  SUBGOAL_THEN
   `!j. group_pow G s j IN group_carrier G /\
        group_pow G (s:C->C) j b = ring_mul c (ring_pow c zt j) b /\
        group_pow G s j w = w`
  (LABEL_TAC "pow") THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[GROUP_POW; group_pow; I_THM; o_THM] THENL
     [ASM_SIMP_TAC[ring_pow; RING_MUL_LID]; ALL_TAC] THEN
    FIRST_ASSUM((fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_POW]) o
      check (fun th -> concl th = `ring_homomorphism(c,c) (s:C->C)`)) THEN
    ASM_SIMP_TAC[IN_SUBFIELD_POW; ring_pow] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r zj (ring_mul r z b) = ring_mul r (ring_mul r z zj) (b:B)`)
    THEN ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f. f IN group_carrier G ==> (f:C->C) w = w` ASSUME_TAC THENL
   [X_GEN_TAC `f:C->C` THEN DISCH_TAC THEN
    REMOVE_THEN "rt" (MP_TAC o SPECL [`f:C->C`; `b:C`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "gen" (MP_TAC o SPEC `u:C`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "pow" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
    SUBGOAL_THEN
     `l SUBSET {x | x IN ring_carrier c /\
                    (f:C->C) x = group_pow G s j x}`
    MP_TAC THENL
     [EXPAND_TAC "l" THEN MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_INSERT; IN_ELIM_THM] THEN
        X_GEN_TAC `x:C` THEN
        DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
         [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[] THEN ASM SET_TAC[]];
        MATCH_MP_TAC SUBFIELD_OF_HOMOMORPHIC_EQUALITIES THEN
        EXISTS_TAC `c:C ring` THEN ASM_SIMP_TAC[ETA_AX]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:C`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:C`; `a:num`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let RING_PRODUCT_NUMSEG_LT_SUC = prove
 (`!(r:A ring) f n.
        f n IN ring_carrier r
        ==> ring_product r {i | i < SUC n} f =
            ring_mul r (f n) (ring_product r {i | i < n} f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
                 LT_REFL]]);;

let KUMMER_ROOT_DESCENT = prove
 (`!(c:C ring) kk p (b:num->C) n y.
        kk subfield_of c /\ galois_extension(subfield_generated c kk,c) I /\
        prime p /\
        {z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} HAS_SIZE p /\
        {z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} SUBSET kk /\
        (!i. i < n ==> b i IN ring_carrier c /\ ring_pow c (b i) p IN kk) /\
        y IN
        ring_carrier(subfield_generated c (kk UNION IMAGE b {i | i < n})) /\
        ring_pow c y p IN kk
        ==> ?w a. w IN kk /\
                  y = ring_mul c w
                       (ring_product c {i | i < n}
                         (\i. ring_pow c (b i) (a i)))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; IMAGE_CLAUSES; UNION_EMPTY;
                RING_PRODUCT_CLAUSES] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `y:C` THEN
    SUBGOAL_THEN `(y:C) IN kk` ASSUME_TAC THENL
     [ASM_MESON_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
    ASM_MESON_TAC[RING_MUL_RID; SUBFIELD_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "ih") THEN X_GEN_TAC `y:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bh")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_IMP_NORMAL_EXTENSION; NORMAL_IMP_FIELD_EXTENSION;
                  field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `(kk:C->bool) SUBSET ring_carrier c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(kk:C->bool) UNION IMAGE (b:num->C) {i | i < n} SUBSET ring_carrier c`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNION_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "bh" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c
     ((kk:C->bool) UNION IMAGE (b:num->C) {i | i < n})) subfield_of c /\
    kk SUBSET
    ring_carrier(subfield_generated c (kk UNION IMAGE b {i | i < n}))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    REWRITE_TAC[SUBSET] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_UNION];
    ALL_TAC] THEN
  ABBREV_TAC
   `K0 = ring_carrier(subfield_generated c
          ((kk:C->bool) UNION IMAGE (b:num->C) {i | i < n}))` THEN
  SUBGOAL_THEN `galois_extension(subfield_generated c K0,c) (I:C->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:C`,`:A`] GALOIS_EXTENSION_SUBFIELD_GENERATED)
    THEN MAP_EVERY EXISTS_TAC
     [`I:C->C`; `subfield_generated c (kk:C->bool)`] THEN
    ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:C) IN ring_carrier(subfield_generated c ((b:num->C) n INSERT K0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN REWRITE_TAC[SUBFIELD_GENERATED_INSERT] THEN
    SUBGOAL_THEN
     `(b:num->C) n INSERT (kk UNION IMAGE b {i | i < n}) =
      kk UNION IMAGE b {i | i < SUC n}`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_INSERT; IN_UNION; IN_IMAGE; IN_ELIM_THM;
                LT] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:num->C) n IN ring_carrier c /\ ring_pow c (b n) p IN kk`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "bh" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  (* if b n is already in K0, the induction hypothesis applies to y *)
  ASM_CASES_TAC `(b:num->C) n IN K0` THENL
   [SUBGOAL_THEN `(y:C) IN K0` ASSUME_TAC THENL
     [UNDISCH_TAC
       `(y:C) IN ring_carrier(subfield_generated c ((b:num->C) n INSERT K0))`
      THEN SUBGOAL_THEN `(b:num->C) n INSERT K0 = K0` SUBST1_TAC THENL
       [MATCH_MP_TAC(SET_RULE `(x:C) IN s ==> x INSERT s = s`) THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC `y:C`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "bh" MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:C` (X_CHOOSE_THEN `a:num->num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`w:C`; `\i:num. if i = n then 0 else (a:num->num) i`] THEN
    ASM_SIMP_TAC[RING_PRODUCT_NUMSEG_LT_SUC; RING_POW] THEN
    REWRITE_TAC[ring_pow] THEN
    SUBGOAL_THEN
     `ring_product c {i | i < n}
       (\i. ring_pow c ((b:num->C) i) (if i = n then 0 else a i)) =
      ring_product c {i | i < n} (\i. ring_pow c (b i) (a i))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN
      SIMP_TAC[IN_ELIM_THM; LT_REFL; ARITH_RULE `i < n ==> ~(i:num = n)`];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_PRODUCT];
    ALL_TAC] THEN
  (* otherwise y = v b(n)^e with v in K0, and v^p is in kk *)
  ASM_CASES_TAC `y:C = ring_0 c` THENL
   [MAP_EVERY EXISTS_TAC [`ring_0 c:C`; `\i:num. 0`] THEN
    ASM_SIMP_TAC[IN_SUBFIELD_0; RING_MUL_LZERO; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} SUBSET K0 /\
    ring_pow c ((b:num->C) n) p IN K0 /\ ring_pow c (y:C) p IN K0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(kk:C->bool) SUBSET K0` THEN
    UNDISCH_TAC
     `{z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} SUBSET
      (kk:C->bool)` THEN
    UNDISCH_TAC `ring_pow c ((b:num->C) n) p IN kk` THEN
    UNDISCH_TAC `ring_pow c (y:C) p IN kk` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `K0:C->bool`; `p:num`; `(b:num->C) n`; `y:C`]
    KUMMER_ROOT_DESCENT_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:C` (X_CHOOSE_THEN `e:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(v:C) IN ring_carrier c` ASSUME_TAC THENL
   [UNDISCH_TAC `(v:C) IN K0` THEN
    MP_TAC(ISPECL [`c:C ring`; `K0:C->bool`] SUBFIELD_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v:C = ring_0 c) /\ ~((b:num->C) n = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [UNDISCH_TAC `y = ring_mul c (ring_0 c) (ring_pow c ((b:num->C) n) e)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW];
      UNDISCH_TAC `~(ring_0 c IN (K0:C->bool))` THEN
      ASM_SIMP_TAC[IN_SUBFIELD_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (v:C) p IN kk` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_pow c (v:C) p =
      ring_mul c (ring_pow c y p)
       (ring_inv c (ring_pow c (ring_pow c ((b:num->C) n) p) e))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_pow c (ring_pow c ((b:num->C) n) p) e =
        ring_pow c (ring_pow c (b n) e) p`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `y = ring_mul c (v:C) (ring_pow c ((b:num->C) n) e)` THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_MUL_POW; RING_POW] THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
       `ring_mul r x i = ring_1 r
        ==> v = ring_mul r (ring_mul r v x) (i:B)`)) THEN
      ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_MUL_RINV; FIELD_POW_EQ_0];
      MATCH_MP_TAC IN_SUBFIELD_MUL THEN
      ASM_SIMP_TAC[IN_SUBFIELD_INV; IN_SUBFIELD_POW]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC `v:C`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "bh" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` (X_CHOOSE_THEN `a:num->num`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`w:C`; `\i:num. if i = n then (e:num) else (a:num->num) i`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_PRODUCT_NUMSEG_LT_SUC; RING_POW] THEN
  SUBGOAL_THEN
   `ring_product c {i | i < n}
     (\i. ring_pow c ((b:num->C) i) (if i = n then e else a i)) =
    ring_product c {i | i < n} (\i. ring_pow c (b i) (a i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; LT_REFL; ARITH_RULE `i < n ==> ~(i:num = n)`];
    ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r (ring_mul r w q) bt = ring_mul r w (ring_mul r bt (q:B))`) THEN
  ASM_SIMP_TAC[RING_POW; RING_PRODUCT] THEN
  UNDISCH_TAC `(w:C) IN kk` THEN
  UNDISCH_TAC `(kk:C->bool) SUBSET ring_carrier c` THEN SET_TAC[]);;

let EXTENSION_DEGREE_PRIME_ROOT_OF_UNITY_LE = prove
 (`!(c:C ring) s z p.
        field c /\ s subfield_of c /\ prime p /\
        z IN ring_carrier c /\ ring_order c z = p
        ==> finite_extension
             (subfield_generated c s,subring_generated c (z INSERT s)) I /\
            extension_degree
             (subfield_generated c s,subring_generated c (z INSERT s)) I
            <= p - 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subfield_generated c s,c) (I:C->C) /\
    ring_homomorphism(subfield_generated c s,c) (I:C->C) /\
    field(subfield_generated c (s:C->bool)) /\
    IMAGE (I:C->C) (ring_carrier(subfield_generated c s)) = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
                 IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over(subfield_generated c s,c) (I:C->C) z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAIC_OVER_ROOT_OF_UNITY THEN EXISTS_TAC `p:num` THEN
    ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (s:C->bool)`; `c:C ring`;
                 `z:C`] FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated c (s:C->bool)`; `c:C ring`;
                 `z:C`] EXTENSION_DEGREE_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`subfield_generated c (s:C->bool)`; `p:num`]
    CYCLOTOMIC_POLY_DEG) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL; PHI_PRIME] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN
  ASM_REWRITE_TAC[CYCLOTOMIC_POLY_IN_CARRIER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; CYCLOTOMIC_POLY_IN_CARRIER;
                 CYCLOTOMIC_POLY_MONIC; FIELD_IMP_NONTRIVIAL_RING];
    ASM_SIMP_TAC[POLY_EXTEND_EVALUATE] THEN REWRITE_TAC[GSYM poly_eval] THEN
    MP_TAC(ISPECL [`subfield_generated c (s:C->bool)`; `c:C ring`; `I:C->C`;
                   `p:num`] CYCLOTOMIC_POLY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC CYCLOTOMIC_POLY_ROOT THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN]]);;

let SIMPLE_EXTENSION_ROOT_DEGREE_LE = prove
 (`!(c:C ring) s x y q.
        field c /\ s subfield_of c /\ x IN ring_carrier c /\
        algebraic_over(subring_generated c s,c) I x /\
        q IN ring_carrier(poly_ring (subring_generated c s) (:1)) /\
        ~(q = poly_0(subring_generated c s)) /\
        y IN ring_carrier c /\ poly_eval c q y = ring_0 c /\
        poly_deg (subring_generated c s) q <=
        extension_degree(subring_generated c s,
                         subring_generated c (x INSERT s)) I /\
        x IN ring_carrier(subfield_generated c (y INSERT s))
        ==> y IN ring_carrier(subfield_generated c (x INSERT s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subfield_of]) THEN
  SUBGOAL_THEN
   `(s:C->bool) SUBSET ring_carrier c /\
    ring_carrier(subring_generated c s) = s /\
    field_extension(subring_generated c s,c) (I:C->C) /\
    ring_homomorphism(subring_generated c s,c) (I:C->C) /\
    IMAGE (I:C->C) (ring_carrier(subring_generated c s)) = s`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IMAGE_I;
                 FIELD_EXTENSION_SUBRING_GENERATED; SUBFIELD_OF_IMP_SUBSET] THEN
    MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_SUBRING_GENERATED;
                 CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_extend (subring_generated c s,c) (I:C->C) (\v. y)
     (q:(1->num)->C) = ring_0 c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_EXTEND_EVALUATE; I_O_ID] THEN
    REWRITE_TAC[GSYM poly_eval] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `algebraic_over(subring_generated c s,c) (I:C->C) y`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebraic_over; CONJUNCT2 POLY_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `q:(1->num)->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subring_generated c (s:C->bool)`; `c:C ring`;
                 `x:C`] FIELD_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `subring_generated c (s:C->bool)`; `c:C ring`;
                 `y:C`] FIELD_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `subring_generated c (s:C->bool)`; `c:C ring`;
                 `y:C`] FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
  MP_TAC(ISPECL [`I:C->C`; `subring_generated c (s:C->bool)`; `c:C ring`;
                 `y:C`] EXTENSION_DEGREE_SIMPLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `extension_degree(subring_generated c s,
                     subring_generated c ((y:C) INSERT s)) (I:C->C) <=
    extension_degree(subring_generated c s,
                     subring_generated c ((x:C) INSERT s)) I`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `poly_deg (subring_generated c s) (q:(1->num)->C)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MINIMAL_POLYNOMIAL_DEG_LE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((x:C) INSERT s) SUBSET ring_carrier(subring_generated c (y INSERT s))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:C ring`; `(y:C) INSERT s`]
      SUBRING_EQ_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET] THEN REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field_extension(subring_generated c ((x:C) INSERT s),
                    subring_generated c ((y:C) INSERT s)) (I:C->C)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension; ring_monomorphism; I_THM] THEN
    MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `(x:C) INSERT s`;
                   `ring_carrier(subring_generated c ((y:C) INSERT s))`;
                   `I:C->C`] RING_HOMOMORPHISM_BETWEEN_SUBRINGS) THEN
    ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBRING_GENERATED;
                    RING_HOMOMORPHISM_I; IMAGE_I] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_extension(subring_generated c (s:C->bool),
                     subring_generated c ((x:C) INSERT s)) (I:C->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:C->C`; `subring_generated c (s:C->bool)`; `c:C ring`;
                   `x:C`] FINITE_SIMPLE_ALGEBRAIC_EXTENSION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `I:C->C`; `subring_generated c (s:C->bool)`;
                 `subring_generated c ((x:C) INSERT s)`;
                 `subring_generated c ((y:C) INSERT s)`]
    EXTENSION_DEGREE_TOWER_LAW) THEN
  MP_TAC(ISPECL [`I:C->C`; `I:C->C`; `subring_generated c (s:C->bool)`;
                 `subring_generated c ((x:C) INSERT s)`;
                 `subring_generated c ((y:C) INSERT s)`]
    EXTENSION_DEGREE_EQ_TOWER) THEN
  MP_TAC(ISPECL [`I:C->C`; `subring_generated c (s:C->bool)`;
                 `subring_generated c ((y:C) INSERT s)`]
    EXTENSION_DEGREE_EQ_0) THEN
  ASM_SIMP_TAC[I_O_ID; FINITE_IMP_FIELD_EXTENSION] THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC
   `dl = poly_deg (subring_generated c (s:C->bool))
          (minimal_polynomial (subring_generated c s,c) (I:C->C) y)` THEN
  ABBREV_TAC
   `dm = extension_degree(subring_generated c (s:C->bool),
                          subring_generated c ((x:C) INSERT s)) (I:C->C)` THEN
  ABBREV_TAC
   `dml = extension_degree(subring_generated c ((x:C) INSERT s),
                           subring_generated c ((y:C) INSERT s)) (I:C->C)` THEN
  SUBGOAL_THEN `dl:num <= dm` ASSUME_TAC THENL
   [UNDISCH_TAC
     `extension_degree(subring_generated c (s:C->bool),
                       subring_generated c ((y:C) INSERT s)) (I:C->C) <=
      dm` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `dm:num = dl` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(dml = 0)` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(dl = 0)` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [ARITH_RULE `dm = dm * 1`] THEN
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated c ((x:C) INSERT s)) =
    ring_carrier(subring_generated c ((y:C) INSERT s))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_iff(concl th))) THEN
    REWRITE_TAC[IMAGE_I; ASSUME `dm:num = dl`];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `!s t. s SUBSET t /\ (y:C) IN s ==> y IN t`) THEN
  EXISTS_TAC `ring_carrier(subring_generated c ((x:C) INSERT s))` THEN
  REWRITE_TAC[SUBRING_SUBSET_SUBFIELD_GENERATED] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
  ASM_REWRITE_TAC[IN_INSERT]);;

let ALGEBRAIC_CLOSURE_PRIME_SUBFIELD_EXISTS = prove
 (`!c:C ring.
        field c
        ==> ?k:(C#num)ring.
                ring_char k = ring_char c /\ algebraically_closed_field k /\
                algebraic_extension(subfield_generated k {},k) I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `subfield_generated c {}:C ring`
    ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(C#num)ring` (X_CHOOSE_THEN `f:C->C#num`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `k:(C#num)ring` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (f:C->C#num) (ring_carrier(subfield_generated c {})) =
    ring_carrier(subfield_generated k {})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated c {}:C ring`; `k:(C#num)ring`;
                   `f:C->C#num`] PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[algebraic_extension] THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED;
               ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
  X_GEN_TAC `x:C#num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:C->C#num`; `subfield_generated c {}:C ring`;
                 `k:(C#num)ring`; `x:C#num`] ALGEBRAIC_OVER_RANGE) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SMT_TAC[algebraic_extension]);;

(* ------------------------------------------------------------------------- *)
(* Absolute values. A finite sum is nonzero when some term is nonzero and    *)
(* the nonzero terms have pairwise distinct absolute values: the largest     *)
(* term dominates (NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT). Hence   *)
(* in a field extension of degree at most n, some g(w)^e g(b) = g(a) with    *)
(* 1 <= e <= n and a, b nonzero in the base field, from a linear dependence  *)
(* of 1, w, ..., w^n (NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_POW).   *)
(* Two absolute values with the same unit ball agree on which values are < 1 *)
(* and = 1, since f x < 1 exactly when x = 0 or f(x^-1) > 1                  *)
(* (ABSOLUTE_VALUE_SAME_UNIT_BALL; REAL_PRODUCT_ONE_LT).                     *)
(* ------------------------------------------------------------------------- *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT = prove
 (`!(k:A ring) f s (a:K->A).
        field k /\ nonarchimedean_absolute_value k f /\ FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier k) /\
        (!i j. i IN s /\ j IN s /\ ~(i = j) /\ ~(a i = ring_0 k)
               ==> ~(f(a i) = f(a j))) /\
        (?i. i IN s /\ ~(a i = ring_0 k))
        ==> ~(ring_sum k s a = ring_0 k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dist") MP_TAC))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `i1:K` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  (* a term of maximal absolute value *)
  MP_TAC(ISPEC `IMAGE (\i. (f:A->real)((a:K->A) i)) s` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `i1:K` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i0:K` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    fst(dest_const(rator(lhs(concl th)))) = "sup")) THEN
  SUBGOAL_THEN `&0 < (f:A->real)((a:K->A) i0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(f:A->real)((a:K->A) i1)` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < (x:real)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real)(ring_0 k) = &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~((a:K->A) i0 = ring_0 k)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < (f:A->real)((a:K->A) i0)` THEN
    ASM_REWRITE_TAC[REAL_LT_REFL];
    ALL_TAC] THEN
  (* every other term is strictly smaller *)
  SUBGOAL_THEN
   `!i. i IN s DELETE i0 ==> (f:A->real)((a:K->A) i) < f(a i0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_DELETE] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[REAL_LT_LE] THEN ASM_SIMP_TAC[] THEN
    USE_THEN "dist" (MP_TAC o SPECL [`i0:K`; `i:K`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->real)(ring_sum k (s DELETE i0) (a:K->A)) < f(a i0)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `s DELETE (i0:K) = {}` THENL
     [ASM_REWRITE_TAC[RING_SUM_CLAUSES]; ALL_TAC] THEN
    MP_TAC(ISPEC `IMAGE (\i. (f:A->real)((a:K->A) i)) (s DELETE i0)`
      SUP_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; IMAGE_EQ_EMPTY] THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i2:K` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_comb(lhs(concl th)) &&
      fst(dest_const(rator(lhs(concl th)))) = "sup")) THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `(f:A->real)((a:K->A) i2)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
    ASM_REWRITE_TAC[FINITE_DELETE] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(i2:K) IN s DELETE i0` THEN REWRITE_TAC[IN_DELETE] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `i:K` THEN DISCH_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `(i:K) IN s DELETE i0` THEN REWRITE_TAC[IN_DELETE] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k s (a:K->A) = ring_add k (a i0) (ring_sum k (s DELETE i0) a)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `s = (i0:K) INSERT (s DELETE i0)` MP_TAC THENL
     [MATCH_MP_TAC(SET_RULE `(x:K) IN s ==> s = x INSERT (s DELETE x)`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN
    ASM_SIMP_TAC[RING_SUM_CLAUSES; FINITE_DELETE; IN_DELETE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(a:K->A) i0`;
                 `ring_sum k (s DELETE i0) (a:K->A)`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT) THEN
  ASM_SIMP_TAC[RING_SUM; RING_0] THEN ASM_REAL_ARITH_TAC);;

let NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_POW = prove
 (`!(k:A ring) (l:B ring) h g n w.
        finite_extension(k,l) h /\ extension_degree(k,l) h <= n /\
        nonarchimedean_absolute_value l g /\
        w IN ring_carrier l /\ ~(w = ring_0 l)
        ==> ?e a b. 1 <= e /\ e <= n /\
                    a IN ring_carrier k /\ ~(a = ring_0 k) /\
                    b IN ring_carrier k /\ ~(b = ring_0 k) /\
                    g w pow e * g(h b) = g(h a)`,
  let lemma = prove
   (`!l x y:B. field l /\ x IN ring_carrier l /\ y IN ring_carrier l /\
               ~(x = ring_0 l) /\ ring_mul l x y = x
               ==> y = ring_1 l`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `x:B`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_1; RING_MUL_RID]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  SUBGOAL_THEN
   `!i. ring_pow l (w:B) i IN ring_carrier l /\ ~(ring_pow l w i = ring_0 l)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier l /\ y IN ring_carrier l /\ (g:B->real) x = g y
          ==> (x = ring_0 l <=> y = ring_0 l)`
  (LABEL_TAC "zeq") THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC
     `!x. x IN ring_carrier l
          ==> &0 <= (g:B->real) x /\ (g x = &0 <=> x = ring_0 l)` THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `x:B` th) THEN MP_TAC(SPEC `y:B` th)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  (* two powers coincide: some w^e = 1 *)
  ASM_CASES_TAC
   `?i j. i < j /\ j <= n /\ ring_pow l (w:B) i = ring_pow l w j` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    SUBGOAL_THEN
     `ring_pow l (w:B) j = ring_mul l (ring_pow l w i) (ring_pow l w (j - i))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      DISCH_THEN(ASSUME_TAC o SYM)] THEN
    SUBGOAL_THEN `ring_pow l (w:B) (j - i) = ring_1 l` ASSUME_TAC THENL
     [MATCH_MP_TAC lemma THEN EXISTS_TAC `ring_pow l (w:B) i` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B->real) w pow (j - i) = &1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `g:B->real`; `w:B`; `j - i:num`]
        ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`j - i:num`; `ring_1 k:A`; `ring_1 k:A`] THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; REAL_MUL_LID] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* otherwise 1, w, ..., w^n are n + 1 dependent elements *)
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `!i j. i <= n /\ j <= n /\ ring_pow l (w:B) i = ring_pow l w j ==> i = j`
  (LABEL_TAC "inj") THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `!i j. ~(i < j /\ j <= n /\ ring_pow l (w:B) i = ring_pow l w j)` THEN
    DISCH_THEN(fun th -> MP_TAC(SPECL [`i:num`; `j:num`] th) THEN
                         MP_TAC(SPECL [`j:num`; `i:num`] th)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `S = IMAGE (\i. ring_pow l (w:B) i) {i:num | i <= n}` THEN
  SUBGOAL_THEN `(S:B->bool) HAS_SIZE n + 1` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LE; IN_ELIM_THM] THEN BETA_TAC THEN
    USE_THEN "inj" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
  SUBGOAL_THEN `(S:B->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_dependent (k,l) (h:A->B) S` MP_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `S:B->bool`]
      RING_INDEPENDENT_CARD_LE_EXTENSION_DEGREE) THEN
    ASM_REWRITE_TAC[ring_independent] THEN
    MATCH_MP_TAC(TAUT `~r ==> (~d ==> r) ==> d`) THEN
    UNDISCH_TAC `(S:B->bool) HAS_SIZE n + 1` THEN
    SIMP_TAC[HAS_SIZE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DEPENDENT_FINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:B->A` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `ring_sum l {i:num | i <= n}
     (\i. ring_mul l (h((d:B->A)(ring_pow l w i))) (ring_pow l (w:B) i)) =
    ring_0 l`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
     (fun th -> is_eq(concl th) && rand(concl th) = `ring_0 l:B`)) THEN
    EXPAND_TAC "S" THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN BETA_TAC THEN
      USE_THEN "inj" MATCH_ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= n
        ==> (d:B->A)(ring_pow l w i) IN ring_carrier k /\
            h(d(ring_pow l w i)) IN ring_carrier l /\
            ring_mul l (h(d(ring_pow l w i))) (ring_pow l (w:B) i) IN
            ring_carrier l /\
            (ring_mul l (h(d(ring_pow l w i))) (ring_pow l (w:B) i) =
             ring_0 l <=> d(ring_pow l w i) = ring_0 k)`
  (LABEL_TAC "terms") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d:B->A)(ring_pow l w i) IN ring_carrier k` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(h:A->B)((d:B->A)(ring_pow l w i)) IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i j. i <= n /\ j <= n /\ ~(i = j) /\
          ~(ring_mul l (h((d:B->A)(ring_pow l w i))) (ring_pow l (w:B) i) =
            ring_0 l) /\
          (g:B->real)(ring_mul l (h(d(ring_pow l w i))) (ring_pow l w i)) =
          g(ring_mul l (h(d(ring_pow l w j))) (ring_pow l w j))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `g:B->real`; `{i:num | i <= n}`;
      `\i. ring_mul l (h((d:B->A)(ring_pow l w i))) (ring_pow l (w:B) i)`]
     NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_DISTINCT) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LE; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      UNDISCH_TAC `(x0:B) IN S` THEN EXPAND_TAC "S" THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `i0:num` THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((d:B->A)(ring_pow l w i) = ring_0 k) /\
    ~((d:B->A)(ring_pow l w j) = ring_0 k) /\
    (g:B->real)(h((d:B->A)(ring_pow l w i))) * g w pow i =
    g(h(d(ring_pow l w j))) * g w pow j`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "terms" (MP_TAC o SPEC `i:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    USE_THEN "terms" (MP_TAC o SPEC `j:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `~(ring_mul l (h((d:B->A)(ring_pow l w i))) (ring_pow l (w:B) i) =
          ring_0 l)` THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> ~p ==> ~q`) THEN
      USE_THEN "zeq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC
       `(g:B->real)(ring_mul l (h((d:B->A)(ring_pow l w i)))
          (ring_pow l (w:B) i)) =
        g(ring_mul l (h(d(ring_pow l w j))) (ring_pow l w j))` THEN
      ASM_SIMP_TAC[RING_POW; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((g:B->real) w = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ARITH_RULE `~(i:num = j) ==> i < j \/ j < i`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`j - i:num`; `(d:B->A)(ring_pow l w i)`; `(d:B->A)(ring_pow l w j)`] THEN
    SUBGOAL_THEN `(g:B->real) w pow j = g w pow i * g w pow (j - i)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC];
    MAP_EVERY EXISTS_TAC
     [`i - j:num`; `(d:B->A)(ring_pow l w j)`; `(d:B->A)(ring_pow l w i)`] THEN
    SUBGOAL_THEN `(g:B->real) w pow i = g w pow j * g w pow (i - j)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC]] THEN
  ASM_SIMP_TAC[] THEN
  (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  UNDISCH_TAC
   `(g:B->real)(h((d:B->A)(ring_pow l w i))) * g w pow i =
    g(h(d(ring_pow l w j))) * g w pow j` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(g:B->real) w`; `i:num`] REAL_POW_EQ_0) THEN
  MP_TAC(SPECL [`(g:B->real) w`; `j:num`] REAL_POW_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD);;

let REAL_PRODUCT_ONE_LT = prove
 (`!a b:real. &0 <= a /\ &0 <= b /\ a * b = &1 ==> (a < &1 <=> &1 < b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`a:real`; `b:real`; `&1:real`] REAL_LE_LMUL);
    MP_TAC(SPECL [`&1:real`; `a:real`; `b:real`] REAL_LE_RMUL)] THEN
  ASM_REAL_ARITH_TAC);;

let ABSOLUTE_VALUE_SAME_UNIT_BALL = prove
 (`!(k:A ring) f g.
        field k /\ absolute_value k f /\ absolute_value k g /\
        (!x. x IN ring_carrier k ==> (f x <= &1 <=> g x <= &1))
        ==> !x. x IN ring_carrier k
                ==> (f x < &1 <=> g x < &1) /\ (f x = &1 <=> g x = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!h. absolute_value k (h:A->real)
        ==> (h x < &1 <=> x = ring_0 k \/ ~(h(ring_inv k x) <= &1))`
  ASSUME_TAC THENL
   [X_GEN_TAC `h:A->real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `h:A->real`] ABSOLUTE_VALUE_1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
    ASM_CASES_TAC `x:A = ring_0 k` THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(h:A->real)(ring_0 k) = &0` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_0]; REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_PRODUCT_ONE_LT THEN
    ASM_SIMP_TAC[RING_INV] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
      (fun th -> concl th = `(h:A->real)(ring_1 k) = &1`)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `ring_inv k x:A`] o check
      (fun th -> can (find_term ((=) `ring_mul:A ring->A->A->A`))
                     (concl th))) THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) x < &1 <=> (g:A->real) x < &1` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `absolute_value k (f:A->real)`)]) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `absolute_value k (g:A->real)`)]) THEN
    ASM_CASES_TAC `x:A = ring_0 k` THEN ASM_SIMP_TAC[RING_INV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `((a:real) <= &1 <=> (b:real) <= &1) /\ (a < &1 <=> b < &1)
    ==> (a = &1 <=> b = &1)`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inertia group I of c over Q_p, for the normalized absolute value g    *)
(* with g(h x) = p^-v(x), which is Galois invariant. A pointwise condition   *)
(* on the values t(z) defines a closed set of the pointwise topology         *)
(* (CLOSED_IN_POINTWISE_TOPOLOGY_PREDICATE), so I is a closed subgroup of    *)
(* the Krull topology and is the Galois group of its fixed field             *)
(* (PADIC_ALGEBRAIC_CLOSURE_INERTIA_CLOSED, by                               *)
(* CLOSED_IN_KRULL_TOPOLOGY_SUBGROUP of FLT/infgalois.ml). Approximating     *)
(* the minimal polynomial of x closely enough, as in                         *)
(* PADIC_ALGEBRAIC_CLOSURE_KRASNER of FLT/localfield_l2g.ml, gives an        *)
(* algebraic number e(y) within eps of x with Q_p(e(y)) = Q_p(x), by         *)
(* Krasner's lemma and the degree criterion                                  *)
(* (PADIC_ALGEBRAIC_CLOSURE_APPROX). For z fixed by I, g(z - e(y)) < g(z)    *)
(* gives g(e(y)) = g(z), and y is fixed by the inertia group of the place of *)
(* Qbar, which is the restriction of I                                       *)
(* (LOCAL_GALOIS_TO_GLOBAL_INERTIA_SURJECTIVE). So y = p^j u with u a unit   *)
(* of the place (QBAR_INERTIA_GROUP_FIXED_UNIT of FLT/qbar.ml), and          *)
(* g(z) = g(h(p^j)); the case g(z) > 1 follows by inverses                   *)
(* (PADIC_ALGEBRAIC_CLOSURE_INERTIA_FIXED_VALUE).                            *)
(* ------------------------------------------------------------------------- *)

let CLOSED_IN_POINTWISE_TOPOLOGY_PREDICATE = prove
 (`!(s:(A->B)->bool) t (P:A->B->bool).
        closed_in (pointwise_topology s)
                  {g | g IN s /\ !x. x IN t ==> P x (g x)}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[closed_in; TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s DIFF {g | g IN s /\ !x. x IN t ==> P x (g x)} =
    UNIONS {{g:A->B | g IN s /\ g x = y} | x IN t /\ ~(P x y)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNIONS; EXISTS_IN_GSPEC;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    MATCH_MP_TAC OPEN_IN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    REWRITE_TAC[OPEN_IN_POINTWISE_TOPOLOGY_POINT]]);;

let PADIC_ALGEBRAIC_CLOSURE_INERTIA_CLOSED = prove
 (`!p (c:C ring) h g.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!s z. s IN group_carrier(galois_group(padic_number_field p,c) h) /\
               z IN ring_carrier c
               ==> g(s z) = g z)
        ==> {t | t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                 !z. z IN ring_carrier c /\ g z <= &1
                     ==> g(ring_sub c (t z) z) < &1}
            subgroup_of galois_group(padic_number_field p,c) h /\
            group_carrier
             (galois_group
               (subfield_generated c
                 (fixed_field c
                   {t | t IN group_carrier
                              (galois_group(padic_number_field p,c) h) /\
                        !z. z IN ring_carrier c /\ g z <= &1
                            ==> g(ring_sub c (t z) z) < &1}),c) I) =
            {t | t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                 !z. z IN ring_carrier c /\ g z <= &1
                     ==> g(ring_sub c (t z) z) < &1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\
    galois_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; galois_extension;
                 ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  ABBREV_TAC `G = galois_group(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [NONARCHIMEDEAN_ABSOLUTE_VALUE]) THEN
  SUBGOAL_THEN `(g:C->real)(ring_0 c) = &0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN group_carrier G ==> ring_homomorphism(c,c) (t:C->C)) /\
    (!t x. t IN group_carrier G /\ x IN ring_carrier c
           ==> (t:C->C) x IN ring_carrier c) /\
    (!t. t IN group_carrier G ==> (t:C->C) permutes ring_carrier c) /\
    group_id G = (I:C->C) /\ group_mul G = (o) /\ group_inv G = inverse`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
              RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  ABBREV_TAC
   `I0 = {t | t IN group_carrier G /\
              !z. z IN ring_carrier c /\ (g:C->real) z <= &1
                  ==> g(ring_sub c (t z) z) < &1}` THEN
  SUBGOAL_THEN `I0 subgroup_of (G:(C->C)group)` ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL] THEN
    ASM_REWRITE_TAC[I_THM; o_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_REFL; REAL_LT_01];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      X_GEN_TAC `z:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(inverse t:C->C) z IN ring_carrier c /\ (t:C->C)(inverse t z) = z /\
        ring_homomorphism(c,c) t`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[PERMUTES_INVERSES; PERMUTES_INVERSE; PERMUTES_IN_IMAGE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(g:C->real)(ring_sub c ((inverse t:C->C) z) z) =
        g(ring_sub c (t z) z)`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `(g:C->real)((t:C->C)(ring_sub c ((inverse t:C->C) z) z))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
        FIRST_ASSUM((fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]) o
          check (fun th -> concl th = `ring_homomorphism(c,c) (t:C->C)`)) THEN
        TRANS_TAC EQ_TRANS
         `(g:C->real)(ring_neg c (ring_sub c ((t:C->C) z) z))` THEN
        CONJ_TAC THENL
         [AP_TERM_TAC THEN ASM_SIMP_TAC[RING_NEG_SUB];
          MATCH_MP_TAC ABSOLUTE_VALUE_NEG THEN ASM_SIMP_TAC[RING_SUB]];
        ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
      X_GEN_TAC `z:C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(t:C->C) z IN ring_carrier c /\ (g:C->real)(t z) <= &1`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub c ((s:C->C)((t:C->C) z)) z =
        ring_add c (ring_sub c (s(t z)) (t z)) (ring_sub c (t z) z)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r a z = ring_add r (ring_sub r a b) (ring_sub r b (z:B))`)
        THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC
       `max ((g:C->real)(ring_sub c ((s:C->C)((t:C->C) z)) (t z)))
            (g(ring_sub c (t z) z))` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
      REWRITE_TAC[REAL_MAX_LT] THEN CONJ_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `closed_in (krull_topology(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) I0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[krull_topology] THEN EXPAND_TAC "I0" THEN
    MP_TAC(ISPECL [`group_carrier(G:(C->C)group)`;
                   `{z | z IN ring_carrier c /\ (g:C->real) z <= &1}`;
                   `\z w:C. (g:C->real)(ring_sub c w z) < &1`]
      CLOSED_IN_POINTWISE_TOPOLOGY_PREDICATE) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `I0:(C->C)->bool`]
    CLOSED_IN_KRULL_TOPOLOGY_SUBGROUP) THEN
  ASM_REWRITE_TAC[]);;

let PADIC_ALGEBRAIC_CLOSURE_APPROX = prove
 (`!p (c:C ring) h (k:A ring) e g x eps.
        ring_char k = 0 /\ algebraically_closed_field k /\
        prime p /\ algebraic_extension(padic_number_field p,c) h /\
        algebraically_closed_field c /\ ring_monomorphism(k,c) e /\
        nonarchimedean_absolute_value c g /\
        (!z. z IN ring_carrier(padic_number_field p)
             ==> g(h z) =
                 if z = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) z)) /\
        x IN ring_carrier c /\ &0 < eps
        ==> ?y. y IN ring_carrier k /\ g(ring_sub c x (e y)) < eps /\
                e y IN ring_carrier
                        (subfield_generated c
                          (x INSERT
                           IMAGE h (ring_carrier(padic_number_field p)))) /\
                x IN ring_carrier
                      (subfield_generated c
                        (e y INSERT
                         IMAGE h (ring_carrier(padic_number_field p))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `field(k:A ring) /\ field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h /\
    ring_monomorphism(padic_number_field p,c) h /\
    ring_homomorphism(k,c) (e:A->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                  FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g'. nonarchimedean_absolute_value c g' /\
         (!z. z IN ring_carrier(padic_number_field p)
              ==> g'((h:((num->int->bool)#(num->int->bool)->bool)->C) z) =
                  (g:C->real)(h z))
         ==> !z. z IN ring_carrier c ==> g' z = g z`
  (LABEL_TAC "uniq") THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:C->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "uniq0"))))) THEN
    X_GEN_TAC `g':C->real` THEN STRIP_TAC THEN
    REMOVE_THEN "uniq0" (fun th ->
      MP_TAC(SPEC `g:C->real` th) THEN MP_TAC(SPEC `g':C->real` th)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y. s IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          y IN ring_carrier c
          ==> (g:C->real)(s y) = g y`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `y:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_number_field p`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `s:C->C`] UNIQUE_ABSOLUTE_VALUE_ISOMETRY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "uniq" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `algebraic_over(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C) x`
  ASSUME_TAC THENL [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
  ABBREV_TAC
   `minp = minimal_polynomial(padic_number_field p,c)
          (h:((num->int->bool)#(num->int->bool)->bool)->C) x` THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `x:C`]
    MINIMAL_POLYNOMIAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool) m IN
        ring_carrier(padic_number_field p)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(minp:(1->num)->(num->int->bool)#(num->int->bool)->bool) IN
      ring_carrier(poly_ring (padic_number_field p) (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval c ((h:((num->int->bool)#(num->int->bool)->bool)->C) o minp) x =
    ring_0 c`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `I:C->C`; `padic_number_field p`; `c:C ring`;
                   `c:C ring`; `x:C`]
      MINIMAL_POLYNOMIAL_VANISHES_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_O_ID; I_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(monic c ((h:((num->int->bool)#(num->int->bool)->bool)->C) o minp) /\
     poly_deg c (h o minp) = poly_deg (padic_number_field p) minp) /\
    h o minp IN ring_carrier(poly_ring c (:1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MONIC_HOMOMORPHIC_IMAGE THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `padic_number_field p` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool) = poly_0 c)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; RING_POLYNOMIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?delta. &0 < delta /\ delta <= eps /\
            !y. y IN ring_carrier c /\
                poly_eval c
                 ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                  (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool)) y =
                ring_0 c /\ ~(y = x)
                ==> delta <= (g:C->real)(ring_sub c y x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`c:C ring`; `g:C->real`;
      `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
       (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool)`; `x:C`]
     ABSOLUTE_VALUE_POLY_ROOTS_SEPARATED) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d0 eps:real` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = poly_deg (padic_number_field p)
         (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool)` THEN
  SUBGOAL_THEN
   `?N. inv(&p) pow N * max (&1) ((g:C->real) x) pow d < delta pow d`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < max (&1) ((g:C->real) x) pow d` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`inv(&p:real)`; `delta pow d / max (&1) ((g:C->real) x) pow d`]
     REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_LT] THEN
      MATCH_MP_TAC REAL_INV_LT_1 THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `c:C ring`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
    `k:A ring`; `e:A->C`; `g:C->real`;
    `minp:(1->num)->(num->int->bool)#(num->int->bool)->bool`; `N:num`]
   PADIC_EMBEDDING_APPROXIMATE_MONIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(1->num)->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "coeffs")))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:(1->num)->A`]
    ALGEBRAICALLY_CLOSED_FIELD_SPLITS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; RING_POLYNOMIAL];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `a:num->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))))) THEN
  SUBGOAL_THEN `u = ring_1(k:A ring)` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC MONIC_SPLIT_LEADING_COEFF THEN
    MAP_EVERY EXISTS_TAC [`a:num->A`; `d:num`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= d ==> (e:A->C)((a:num->A) i) IN ring_carrier c`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier c
        ==> poly_eval c ((e:A->C) o P) z =
            ring_product c (1..d) (\i. ring_sub c z (e((a:num->A) i)))`
  (LABEL_TAC "eval") THENL
   [X_GEN_TAC `z:C` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th ->
      if rhs(concl th) = `P:(1->num)->A` then SUBST1_TAC(SYM th)
      else failwith "") THEN
    MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `ring_1 k:A`;
                   `a:num->A`; `d:num`] POLY_PRODUCT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
     (ASSUME `ring_homomorphism(k:A ring,c:C ring) e`)] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`c:C ring`; `ring_1 c:C`; `\i. (e:A->C)((a:num->A) i)`; `d:num`;
      `z:C`] POLY_EVAL_SPLIT)) THEN
    ASM_SIMP_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(poly_eval c ((e:A->C) o P) x) =
    product (1..d) (\i. g(ring_sub c x (e((a:num->A) i))))`
  ASSUME_TAC THENL
   [USE_THEN "eval" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL
     [`c:C ring`; `g:C->real`;
      `\i. ring_sub c x ((e:A->C)((a:num->A) i))`; `1..d`]
     ABSOLUTE_VALUE_RING_PRODUCT)) THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL; FINITE_NUMSEG; IN_NUMSEG; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->C) o P IN ring_carrier(poly_ring c (:1)) /\
    poly_deg c ((e:A->C) o P) = d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN
      EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[POLY_DEG_MONOMORPHIC_IMAGE; RING_POLYNOMIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial c ((e:A->C) o (P:(1->num)->A)) /\
    ring_polynomial c
     ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
      (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(poly_eval c ((e:A->C) o P) x) < delta pow d`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `poly_eval c ((e:A->C) o P) x =
      poly_eval c (poly_sub c (e o P)
       ((h:((num->int->bool)#(num->int->bool)->bool)->C) o minp)) x`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[POLY_EVAL_SUB; RING_SUB_RZERO; POLY_EVAL; RING_PRODUCT];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `inv(&p) pow N * max (&1) ((g:C->real) x) pow d` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     `inv(&p) pow N *
      max (&1) ((g:C->real) x) pow
      (poly_deg c (poly_sub c ((e:A->C) o (P:(1->num)->A))
        ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
         (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_POLY_EVAL_LE THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
        MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_POW_LE THEN
        REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
        X_GEN_TAC `i:num` THEN
        USE_THEN "coeffs" (MP_TAC o SPEC `i:num`) THEN
        REWRITE_TAC[COEFF_POLY_SUB; COEFF_COMPOSE]];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE THEN
        REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
        MATCH_MP_TAC REAL_POW_MONO THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC
         `MAX (poly_deg c ((e:A->C) o (P:(1->num)->A)))
              (poly_deg c
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool)))`
        THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC POLY_DEG_SUB_LE THEN ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[] THEN ARITH_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?i. 1 <= i /\ i <= d /\
        (g:C->real)(ring_sub c x (e((a:num->A) i))) < delta`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(ASSUME_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM; REAL_NOT_LT]) THEN
    SUBGOAL_THEN
     `delta pow d <= (g:C->real)(poly_eval c ((e:A->C) o P) x)`
    MP_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    ASM_REWRITE_TAC[GSYM PRODUCT_CONST_NUMSEG_1] THEN
    MATCH_MP_TAC PRODUCT_LE_NUMSEG THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check
     (fun th -> is_forall(concl th) &&
                is_disj(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN ring_carrier
          (subfield_generated c
            ((e:A->C)((a:num->A) i) INSERT
             IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                   (ring_carrier(padic_number_field p))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`padic_number_field p`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`; `g:C->real`;
      `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
             (ring_carrier(padic_number_field p))`;
      `x:C`; `(e:A->C)((a:num->A) i)`] KRASNER_LEMMA) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUBSET_REFL] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE]; ALL_TAC] THEN
    X_GEN_TAC `s:C->C` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(c:C ring,c) s` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z. z IN ring_carrier(padic_number_field p)
          ==> (s:C->C)
               ((h:((num->int->bool)#(num->int->bool)->bool)->C) z) = h z`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:(num->int->bool)#(num->int->bool)->bool` THEN
      DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:C->C) x IN ring_carrier c /\
      poly_eval c ((h:((num->int->bool)#(num->int->bool)->bool)->C) o minp)
       (s x) = ring_0 c`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`c:C ring`; `c:C ring`; `x:C`; `s:C->C`;
        `(h:((num->int->bool)#(num->int->bool)->bool)->C) o
         (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool)`]
       POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(s:C->C) o
        ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
         (minp:(1->num)->(num->int->bool)#(num->int->bool)->bool)) = h o minp`
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN REWRITE_TAC[o_THM] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `delta:real` THEN
    CONJ_TAC THENL
     [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                   `ring_sub c x ((e:A->C)((a:num->A) i))`]
      ABSOLUTE_VALUE_NEG) THEN
    ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_eval c ((e:A->C) o P) (e((a:num->A) i)) = ring_0 c`
  ASSUME_TAC THENL
   [USE_THEN "eval" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:num` THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_SUB_REFL];
    ALL_TAC] THEN
  EXISTS_TAC `(a:num->A) i` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[REAL_LTE_TRANS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* the degree argument: [Q_p(e y):Q_p] <= d = [Q_p(x):Q_p] *)
  ABBREV_TAC
   `kq = IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
               (ring_carrier(padic_number_field p))` THEN
  SUBGOAL_THEN `(kq:C->bool) subfield_of c` ASSUME_TAC THENL
   [EXPAND_TAC "kq" THEN ASM_SMT_TAC[RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated c kq) = (kq:C->bool)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBRING_GENERATED_SUBRING; subfield_of];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->C)((a:num->A) i) IN ring_carrier c /\
    algebraic_over(subring_generated c kq,c) (I:C->C) x`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `x:C`]
      ALGEBRAIC_OVER_RANGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:A->C) o (P:(1->num)->A) IN
    ring_carrier(poly_ring (subring_generated c kq) (:1))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN
    MATCH_MP_TAC RING_POLYNOMIAL_SUBRING_COEFF THEN
    ASM_REWRITE_TAC[COEFF_COMPOSE] THEN X_GEN_TAC `j:num` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `kq:C->bool` &&
      is_comb(lhs(concl th)) && is_comb(rator(lhs(concl th))) &&
      rator(rator(lhs(concl th))) =
      `IMAGE:(((num->int->bool)#(num->int->bool)->bool)->C)->
             (((num->int->bool)#(num->int->bool)->bool)->bool)->C->bool`)) THEN
    MATCH_MP_TAC PADIC_EMBEDDING_PRIME_SUBFIELD_IN_IMAGE THEN
    MAP_EVERY EXISTS_TAC [`c:C ring`; `k:A ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((e:A->C) o (P:(1->num)->A) = poly_0(subring_generated c kq))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MONIC_IMP_NONZERO THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL; FIELD_IMP_NONTRIVIAL_RING;
                 FIELD_SUBFIELD_GENERATED] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[monic; POLY_DEG_SUBRING_GENERATED;
                  CONJUNCT2 SUBRING_GENERATED] THEN
      REWRITE_TAC[GSYM monic] THEN
      MP_TAC(ISPECL [`k:A ring`; `c:C ring`; `e:A->C`; `P:(1->num)->A`]
        MONIC_HOMOMORPHIC_IMAGE) THEN
      ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN
      ASM_SMT_TAC[subfield_of]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deg (subring_generated c kq) ((e:A->C) o (P:(1->num)->A)) <=
    extension_degree(subring_generated c kq,
                     subring_generated c (x INSERT kq)) (I:C->C)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`I:C->C`; `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `subring_generated c (kq:C->bool)`; `padic_number_field p`;
      `subring_generated c (x INSERT kq:C->bool)`]
     EXTENSION_DEGREE_EQ_IMAGE) THEN
    ASM_REWRITE_TAC[IMAGE_I] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `x:C`]
      EXTENSION_DEGREE_SIMPLE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[POLY_DEG_SUBRING_GENERATED; LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC SIMPLE_EXTENSION_ROOT_DEGREE_LE THEN
  EXISTS_TAC `(e:A->C) o (P:(1->num)->A)` THEN
  ASM_REWRITE_TAC[]);;

let PADIC_ALGEBRAIC_CLOSURE_INERTIA_FIXED_VALUE = prove
 (`!p (c:C ring) h g z.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> g(h x) =
                 if x = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) x)) /\
        z IN ring_carrier c /\ ~(z = ring_0 c) /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t z = z)
        ==> ?q. q IN ring_carrier(padic_number_field p) /\
                ~(q = ring_0(padic_number_field p)) /\
                g z = g(h q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "zfix") THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h /\
    ring_monomorphism(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c
        ==> &0 <= (g:C->real) x /\ (g x = &0 <=> x = ring_0 c)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier c /\ y IN ring_carrier c
          ==> (g:C->real)(ring_mul c x y) = g x * g y`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:C->real)(ring_1 c) = &1 /\ g(ring_0 c) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ABSOLUTE_VALUE_1;
                                  FIELD_NONTRIVIAL]; ASM_SIMP_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c
        ==> ((g:C->real) x <= &1 <=>
             integral_element (padic_integer_ring p,c)
              ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
               padic_integer_inclusion p) x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`]
      PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `g0:C->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `g:C->real`))))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  (* the case g w <= 1, by the global inertia group *)
  SUBGOAL_THEN
   `!w. w IN ring_carrier c /\ ~(w = ring_0 c) /\ (g:C->real) w <= &1 /\
        (!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
             (!y. y IN ring_carrier c /\ g y <= &1
                  ==> g(ring_sub c (t y) y) < &1)
             ==> t w = w)
        ==> ?q. q IN ring_carrier(padic_number_field p) /\
                ~(q = ring_0(padic_number_field p)) /\
                g w = g((h:((num->int->bool)#(num->int->bool)->bool)->C) q)`
  (LABEL_TAC "le1") THENL
   [REMOVE_THEN "zfix" (K ALL_TAC) THEN
    X_GEN_TAC `w:C` THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "wfix") THEN
    MP_TAC(ISPEC `c:C ring` ALGEBRAIC_CLOSURE_PRIME_SUBFIELD_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:(C#num)ring` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `field(k:(C#num)ring) /\ ring_char k = 0 /\
      galois_extension(subfield_generated k {},k) I`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; galois_extension;
                   ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                   SEPARABLE_EXTENSION_CHAR0; RING_CHAR_SUBFIELD_GENERATED];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `k:(C#num)ring`] PADIC_EMBEDDING_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `e:C#num->C`) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
      check (fun th -> concl th = `ring_monomorphism(k,c) (e:C#num->C)`)) THEN
    ABBREV_TAC
     `v = {x | x IN ring_carrier k /\
               integral_element (padic_integer_ring p,c)
                ((h:((num->int->bool)#(num->int->bool)->bool)->C) o
                 padic_integer_inclusion p) ((e:C#num->C) x)}` THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `k:(C#num)ring`; `e:C#num->C`] PADIC_EMBEDDING_PLACE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_TAC `m:(C#num)->bool`) (MP_TAC o SPEC `m:(C#num)->bool`))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    (* an approximation e(y) of w lying in Q_p(w) *)
    SUBGOAL_THEN `&0 < (g:C->real) w` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `w:C` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `(&0):real`)) (concl th) &&
        not(can (find_term ((=) `ring_mul:C ring->C->C->C`)) (concl th)) &&
        can (find_term ((=) `ring_0:C ring->C`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`p:num`; `c:C ring`;
                   `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `k:(C#num)ring`; `e:C#num->C`; `g:C->real`; `w:C`;
                   `(g:C->real) w`] PADIC_ALGEBRAIC_CLOSURE_APPROX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C#num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(e:C#num->C) y IN ring_carrier c` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real)((e:C#num->C) y) = g w` ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(g:C->real)(ring_add c w (ring_sub c ((e:C#num->C) y) w))` THEN
      CONJ_TAC THENL
       [AP_TERM_TAC THEN
        MATCH_MP_TAC(RING_RULE `y = ring_add r w (ring_sub r y (w:B))`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT THEN
        ASM_SIMP_TAC[RING_SUB] THEN
        MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                       `ring_sub c w ((e:C#num->C) y)`] ABSOLUTE_VALUE_NEG) THEN
        ASM_SIMP_TAC[RING_SUB; RING_NEG_SUB]];
      ALL_TAC] THEN
    (* e(y) is fixed by the inertia group *)
    SUBGOAL_THEN
     `!t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
          (!y. y IN ring_carrier c /\ (g:C->real) y <= &1
               ==> g(ring_sub c (t y) y) < &1)
          ==> t((e:C#num->C) y) = e y`
    (LABEL_TAC "fixey") THENL
     [X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_homomorphism(c,c) (t:C->C) /\
        (!x. x IN ring_carrier(padic_number_field p)
             ==> t((h:((num->int->bool)#(num->int->bool)->bool)->C) x) =
                 h x)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC
         `t IN group_carrier(galois_group(padic_number_field p,c)
                (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
        REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
        MESON_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_carrier(subfield_generated c
          (w INSERT IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
                          (ring_carrier(padic_number_field p)))) SUBSET
        {x | x IN ring_carrier c /\ (t:C->C) x = I x}`
      MP_TAC THENL
       [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN CONJ_TAC THENL
         [REWRITE_TAC[INSERT_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                      I_THM] THEN
          ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
          MATCH_MP_TAC SUBFIELD_OF_HOMOMORPHIC_EQUALITIES THEN
          EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[RING_HOMOMORPHISM_I]];
        REWRITE_TAC[SUBSET; IN_ELIM_THM; I_THM] THEN
        DISCH_THEN(MP_TAC o SPEC `(e:C#num->C) y`) THEN ASM_SIMP_TAC[]];
      REMOVE_THEN "wfix" (K ALL_TAC)] THEN
    (* y is fixed by the global inertia group *)
    SUBGOAL_THEN
     `!s. s IN group_carrier
                (inertia_group(subfield_generated k {},k) I
                  (ring_of_integers k)
                  (m INTER ring_carrier(ring_of_integers k)))
          ==> s (y:C#num) = y`
    ASSUME_TAC THENL
     [X_GEN_TAC `s:C#num->C#num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`p:num`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `k:(C#num)ring`; `e:C#num->C`; `g:C->real`;
                     `m:(C#num)->bool`; `s:C#num->C#num`]
        LOCAL_GALOIS_TO_GLOBAL_INERTIA_SURJECTIVE) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:C->C` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "agree")))) THEN
      REMOVE_THEN "fixey" (MP_TAC o SPEC `t:C->C`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:(C#num)ring`; `c:C ring`; `e:C#num->C`; `t:C->C`]
        LOCAL_GALOIS_TO_GLOBAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC
         `t IN group_carrier(galois_group(padic_number_field p,c)
                (h:((num->int->bool)#(num->int->bool)->bool)->C))` THEN
        SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `y:C#num`)) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "agree" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(y:C#num) IN ring_carrier k`)]) THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`k:(C#num)ring`; `c:C ring`; `e:C#num->C`;
                     `(s:C#num->C#num) y`; `y:C#num`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      REMOVE_THEN "agree" (MP_TAC o SPEC `y:C#num`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `k:(C#num)ring` THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM o
        check (fun th ->
          can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "local_galois_to_global")) (concl th) &&
          not(is_forall(concl th))));
      ALL_TAC] THEN
    REMOVE_THEN "fixey" (K ALL_TAC) THEN
    (* y is a nonzero element of v, so y = p^j u with u a unit of v *)
    SUBGOAL_THEN `(y:C#num) IN v /\ ~(y = ring_0 k)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "v" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM((fun th -> MP_TAC(SPEC `(e:C#num->C) y` th)) o check
         (fun th -> is_forall(concl th) &&
                    can (find_term (fun t -> is_const t &&
                      fst(dest_const t) = "integral_element")) (concl th))) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `(g:C->real)((e:C#num->C)(ring_0 k)) = g w` THEN
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
         (ASSUME `ring_homomorphism(k,c) (e:C#num->C)`)] THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:(C#num)ring`; `p:num`; `v:(C#num)->bool`;
                   `m:(C#num)->bool`; `y:C#num`]
      QBAR_INERTIA_GROUP_FIXED_UNIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `u:C#num`
      STRIP_ASSUME_TAC)) THEN
    (* g(e u) = 1 *)
    SUBGOAL_THEN `(v:(C#num)->bool) subring_of k` ASSUME_TAC THENL
     [ASM_MESON_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(u:C#num) IN ring_carrier k /\ (e:C#num->C) u IN ring_carrier c /\
      (g:C->real)((e:C#num->C) u) = &1`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit (subring_generated k v) (u:C#num)` THEN
      ASM_SIMP_TAC[RING_UNIT_SUBRING_GENERATED] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(u:C#num) IN ring_carrier k /\ ring_inv k u IN ring_carrier k /\
        ring_mul k u (ring_inv k u) = ring_1 k`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL_RINV];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(e:C#num->C) u IN ring_carrier c /\ e(ring_inv k u) IN ring_carrier c /\
        (g:C->real)(e u) <= &1 /\ g(e(ring_inv k u)) <= &1 /\
        g(e u) * g(e(ring_inv k u)) = &1`
      STRIP_ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(e:C#num->C) u IN ring_carrier c /\ e(ring_inv k u) IN ring_carrier c`
        STRIP_ASSUME_TAC THENL
         [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN CONJ_TAC THENL
         [UNDISCH_TAC `(u:C#num) IN v` THEN EXPAND_TAC "v" THEN
          ASM_SIMP_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        CONJ_TAC THENL
         [UNDISCH_TAC `ring_inv k (u:C#num) IN v` THEN EXPAND_TAC "v" THEN
          ASM_SIMP_TAC[IN_ELIM_THM];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul c ((e:C#num->C) u) (e(ring_inv k u)) = ring_1 c`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism(k,c) (e:C#num->C)`))] THEN
          ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
            (ASSUME `ring_homomorphism(k,c) (e:C#num->C)`)];
          ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `(g:C->real)(ring_mul c ((e:C#num->C) u) (e(ring_inv k u)))` THEN
        CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            is_forall(concl th) &&
            can (find_term ((=) `ring_mul:C ring->C->C->C`)) (concl th) &&
            can (find_term ((=) `g:C->real`)) (concl th))) THEN
          ASM_REWRITE_TAC[];
          ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`(g:C->real)((e:C#num->C) u)`;
                     `(g:C->real)((e:C#num->C)(ring_inv k u))`]
        REAL_PRODUCT_ONE_LT) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `(g:C->real)((e:C#num->C) u) <= &1` THEN
      UNDISCH_TAC `(g:C->real)((e:C#num->C)(ring_inv k u)) <= &1` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    (* hence g w = g(p^j), and p^j comes from Q_p *)
    EXISTS_TAC
     `ring_pow (padic_number_field p) (ring_of_num (padic_number_field p) p)
               j` THEN
    SUBGOAL_THEN
     `~(ring_of_num (padic_number_field p) p = ring_0(padic_number_field p))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_OF_NUM_EQ_0; PADIC_NUMBER_FIELD_CHAR; DIVIDES_ZERO] THEN
      ASM_MESON_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_POW; RING_OF_NUM; FIELD_POW_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:((num->int->bool)#(num->int->bool)->bool)->C)
        (ring_pow (padic_number_field p) (ring_of_num (padic_number_field p) p)
                  j) =
      ring_pow c (ring_of_num c p) j`
    SUBST1_TAC THENL
     [SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(padic_number_field p,c)
                  (h:((num->int->bool)#(num->int->bool)->bool)->C)`);
               MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (ASSUME `ring_homomorphism(padic_number_field p,c)
                  (h:((num->int->bool)#(num->int->bool)->bool)->C)`);
               RING_OF_NUM];
      ALL_TAC] THEN
    UNDISCH_TAC `(g:C->real)((e:C#num->C) y) = g w` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `y:C#num`)) THEN
    SUBGOAL_THEN
     `(e:C#num->C)(ring_mul k (ring_pow k (ring_of_num k p) j) u) =
      ring_mul c (ring_pow c (ring_of_num c p) j) (e u)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism(k,c) (e:C#num->C)`);
                   MATCH_MP RING_HOMOMORPHISM_POW
        (ASSUME `ring_homomorphism(k,c) (e:C#num->C)`);
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (ASSUME `ring_homomorphism(k,c) (e:C#num->C)`);
                   RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM; REAL_MUL_RID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the case g z > 1, by passing to the inverse *)
  ASM_CASES_TAC `(g:C->real) z <= &1` THENL
   [USE_THEN "le1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv c z IN ring_carrier c /\ ~(ring_inv c z = ring_0 c) /\
    (g:C->real)(ring_inv c z) * g z = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
    TRANS_TAC EQ_TRANS `(g:C->real)(ring_mul c (ring_inv c z) z)` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_mul:C ring->C->C->C`)) (concl th) &&
        can (find_term ((=) `g:C->real`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_LINV]];
    ALL_TAC] THEN
  REMOVE_THEN "le1" (MP_TAC o SPEC `ring_inv c z:C`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`(g:C->real)(ring_inv c z)`; `(g:C->real) z`]
        REAL_PRODUCT_ONE_LT) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
      UNDISCH_TAC `~((g:C->real) z <= &1)` THEN REAL_ARITH_TAC;
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism(c,c) (t:C->C)` ASSUME_TAC THENL
       [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
      MP_TAC(ISPECL [`c:C ring`; `c:C ring`; `t:C->C`]
        FIELD_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_inv (padic_number_field p) q` THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP (MATCH_MP FIELD_HOMOMORPHISM_INV
   (CONJ (ASSUME `field(padic_number_field p)`)
         (ASSUME `ring_homomorphism(padic_number_field p,c)
                   (h:((num->int->bool)#(num->int->bool)->bool)->C)`)))
   (ASSUME `q IN ring_carrier(padic_number_field p)`)] THEN
  SUBGOAL_THEN
   `(h:((num->int->bool)#(num->int->bool)->bool)->C) q IN ring_carrier c /\
    ~(h q = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real)(ring_inv c ((h:((num->int->bool)#(num->int->bool)->bool)->C)
       q)) * g(h q) = &1`
  MP_TAC THENL
   [TRANS_TAC EQ_TRANS
     `(g:C->real)(ring_mul c (ring_inv c
        ((h:((num->int->bool)#(num->int->bool)->bool)->C) q)) (h q))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_mul:C ring->C->C->C`)) (concl th) &&
        can (find_term ((=) `g:C->real`)) (concl th))) THEN
      ASM_SIMP_TAC[RING_INV];
      ASM_SIMP_TAC[FIELD_MUL_LINV]];
    ALL_TAC] THEN
  UNDISCH_TAC `(g:C->real)(ring_inv c z) * g z = &1` THEN
  UNDISCH_TAC
   `(g:C->real)(ring_inv c z) =
    g((h:((num->int->bool)#(num->int->bool)->bool)->C) q)` THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The theorem, first for the normalized g                                   *)
(* (PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA_NORMALIZED), by contradiction.    *)
(* Let F be the fixed field of I and zeta a primitive p-th root of unity. If *)
(* every inertia element fixing the p-th roots of unity and the b_i fixes y, *)
(* then y is in F(zeta, b_0, ..., b_(n-1)) by the Galois correspondence, so  *)
(* y = w b_0^a_0 ... with w in F(zeta) by Kummer descent. As g(b_i) = 1,     *)
(* g(w)^p = g(h x), while g(w)^e is a quotient of values on F, hence of      *)
(* values on Q_p, for some 1 <= e <= p - 1; comparing valuations, p divides  *)
(* e v(x) and so v(x). A general g has the same unit ball as the normalized  *)
(* one, hence the same inertia elements and units                            *)
(* (PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA).                                 *)
(* ------------------------------------------------------------------------- *)

let PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA_NORMALIZED = prove
 (`!p (c:C ring) h g n (u:num->C) (b:num->C) x y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!z. z IN ring_carrier(padic_number_field p)
             ==> g(h z) =
                 if z = ring_0(padic_number_field p) then &0
                 else &p zpow
                      --(dedekind_valuation
                           (padic_integer_ring p,padic_number_field p)
                           (padic_integer_inclusion p)
                           (ideal_generated (padic_integer_ring p)
                             {padic_integer_map p (&p)}) z)) /\
        (!i. i < n
             ==> u i IN ring_carrier c /\ g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!z. z IN ring_carrier c /\ g z <= &1
                           ==> g(ring_sub c (t z) z) < &1)
                      ==> t(u i) = u i) /\
                 b i IN ring_carrier c /\ ring_pow c (b i) p = u i) /\
        x IN ring_carrier(padic_number_field p) /\
        ~(x = ring_0(padic_number_field p)) /\
        ~(&p divides
          dedekind_valuation (padic_integer_ring p,padic_number_field p)
           (padic_integer_inclusion p)
           (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
           x) /\
        y IN ring_carrier c /\ ring_pow c y p = h x
        ==> ?t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!z. z IN ring_carrier c /\ g z <= &1
                     ==> g(ring_sub c (t z) z) < &1) /\
                (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                     ==> t z = z) /\
                (!i. i < n ==> t(b i) = b i) /\ ~(t y = y)`,
  let lemma = prove
   (`!x m n. &1 < x ==> (x zpow m = x zpow n <=> m = n)`,
    REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
    MP_TAC(SPECL [`m:int`; `n:int`] INT_LT_TOTAL) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP REAL_ZPOW_MONO_LT o CONJ
     (ASSUME `&1 < (x:real)`)) THEN
    REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ field(padic_number_field p) /\
    field_extension(padic_number_field p,c)
      (h:((num->int->bool)#(num->int->bool)->bool)->C) /\
    ring_homomorphism(padic_number_field p,c) h /\
    ring_monomorphism(padic_number_field p,c) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_char(c:C ring) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPEC `p:num` PADIC_NUMBER_FIELD_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    EXISTS_TAC `h:((num->int->bool)#(num->int->bool)->bool)->C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(padic_number_field p,c)
     (h:((num->int->bool)#(num->int->bool)->bool)->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier c
        ==> &0 <= (g:C->real) x /\ (g x = &0 <=> x = ring_0 c)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier c /\ y IN ring_carrier c
          ==> (g:C->real)(ring_mul c x y) = g x * g y`
  (LABEL_TAC "gmul") THENL
   [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ &1 < (&p:real)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  (* g is invariant under Gal(c/Q_p) *)
  SUBGOAL_THEN
   `!s z. s IN group_carrier(galois_group(padic_number_field p,c)
                 (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
          z IN ring_carrier c
          ==> (g:C->real)(s z) = g z`
  ASSUME_TAC THENL
   [REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:C->C`; `z:C`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`padic_number_field p`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `g:C->real`; `s:C->C`] UNIQUE_ABSOLUTE_VALUE_ISOMETRY) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `g':C->real` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`p:num`; `c:C ring`;
                       `h:((num->int->bool)#(num->int->bool)->bool)->C`]
          PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `g0:C->real`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (K ALL_TAC) (fun th ->
              MP_TAC(SPEC `g:C->real` th) THEN
              MP_TAC(SPEC `g':C->real` th)))))) THEN
        ASM_SIMP_TAC[];
        ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM]];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* argue by contradiction *)
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "contra" o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(a /\ b /\ c /\ d /\ ~e) <=> a /\ b /\ c /\ d ==> e`]) THEN
  (* the inertia group I0 and its fixed field kf *)
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g:C->real`] PADIC_ALGEBRAIC_CLOSURE_INERTIA_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `I0 = {t | t IN group_carrier(galois_group(padic_number_field p,c)
                    (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
              !z. z IN ring_carrier c /\ (g:C->real) z <= &1
                  ==> g(ring_sub c (t z) z) < &1}` THEN
  SUBGOAL_THEN
   `!t. t IN I0 <=>
        t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C)) /\
        !z. z IN ring_carrier c /\ (g:C->real) z <= &1
            ==> g(ring_sub c (t z) z) < &1`
  (LABEL_TAC "I0") THENL
   [EXPAND_TAC "I0" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  STRIP_TAC THEN
  ABBREV_TAC `kf = fixed_field c (I0:(C->C)->bool)` THEN
  MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `padic_number_field p`; `c:C ring`; `I0:(C->C)->bool`]
    FIXED_FIELD_GALOIS_SUBSET) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN kf <=>
        z IN ring_carrier c /\ !t. t IN I0 ==> (t:C->C) z = z`
  (LABEL_TAC "kf") THENL
   [EXPAND_TAC "kf" THEN REWRITE_TAC[IN_FIXED_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(kf:C->bool) SUBSET ring_carrier c /\
    (!i. i < n ==> (u:num->C) i IN kf) /\
    (h:((num->int->bool)#(num->int->bool)->bool)->C) x IN kf`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "kf" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "I0" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `u:num->C`)) (concl th) &&
        can (find_term ((=) `b:num->C`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      UNDISCH_TAC
       `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
              (ring_carrier(padic_number_field p)) SUBSET kf` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* a primitive p-th root of unity zt, and kk = kf(zt) *)
  MP_TAC(ISPECL [`c:C ring`; `p:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ASM_MESON_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `zt:C`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `ring_pow c (zt:C) p = ring_1 c /\ ~(zt = ring_1 c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW_EQ_1; DIVIDES_REFL] THEN DISCH_TAC THEN
    UNDISCH_TAC `ring_order c (zt:C) = p` THEN
    ASM_REWRITE_TAC[RING_ORDER_1] THEN ASM_SMT_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `kf:C->bool`; `zt:C`; `p:num`]
    EXTENSION_DEGREE_PRIME_ROOT_OF_UNITY_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `kk = ring_carrier(subring_generated c ((zt:C) INSERT kf))` THEN
  SUBGOAL_THEN
   `(kk:C->bool) subfield_of c /\ kf SUBSET kk /\ (zt:C) IN kk /\
    {z | z IN ring_carrier c /\ ring_pow c z p = ring_1 c} SUBSET kk`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `field(subring_generated c ((zt:C) INSERT kf))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kk:C->bool) subfield_of c` ASSUME_TAC THENL
     [EXPAND_TAC "kk" THEN
      ASM_REWRITE_TAC[subfield_of; SUBRING_SUBRING_GENERATED;
                      SUBRING_GENERATED_BY_SUBRING_GENERATED];
      ALL_TAC] THEN
    SUBGOAL_THEN `(kf:C->bool) SUBSET kk /\ (zt:C) IN kk` STRIP_ASSUME_TAC
    THENL
     [EXPAND_TAC "kk" THEN REWRITE_TAC[SUBSET] THEN CONJ_TAC THENL
       [X_GEN_TAC `z:C` THEN DISCH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN
      ASM_REWRITE_TAC[IN_INSERT] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `z:C` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:C ring`; `p:num`; `zt:C`; `z:C`]
      FIELD_ROOTS_OF_UNITY_PRIME_GENERATOR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` (SUBST1_TAC o CONJUNCT2)) THEN
    ASM_SMT_TAC[IN_SUBFIELD_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(subfield_generated c kk,c) (I:C->C)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:(num->int->bool)#(num->int->bool)->bool`,`:A`]
      GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
    MAP_EVERY EXISTS_TAC
     [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `padic_number_field p`] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  (* y lies in the field generated by kk and the b i *)
  SUBGOAL_THEN
   `(y:C) IN ring_carrier
              (subfield_generated c (kk UNION IMAGE (b:num->C) {i | i < n}))`
  ASSUME_TAC THENL
   [ABBREV_TAC
     `mm = ring_carrier
            (subfield_generated c (kk UNION IMAGE (b:num->C) {i | i < n}))` THEN
    SUBGOAL_THEN `(mm:C->bool) subfield_of c /\ kk SUBSET mm /\
                  (!i. i < n ==> (b:num->C) i IN mm)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "mm" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUBFIELD_SUBFIELD_GENERATED THEN
        ASM_REWRITE_TAC[UNION_SUBSET] THEN
        CONJ_TAC THENL [ASM_SIMP_TAC[SUBFIELD_OF_IMP_SUBSET]; ALL_TAC] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `u:num->C`)) (concl th) &&
          can (find_term ((=) `b:num->C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[];
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        ASM_REWRITE_TAC[IN_UNION] THEN
        UNDISCH_TAC `(kk:C->bool) subfield_of c` THEN
        DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN
        MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
        REWRITE_TAC[IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
        CONJ_TAC THENL [ALL_TAC; DISJ2_TAC THEN EXISTS_TAC `i:num` THEN
                                 ASM_REWRITE_TAC[]] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `u:num->C`)) (concl th) &&
          can (find_term ((=) `b:num->C`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:((num->int->bool)#(num->int->bool)->bool)->C`;
                   `padic_number_field p`; `c:C ring`; `mm:C->bool`]
      FIXED_FIELD_GALOIS_GROUP_INTERMEDIATE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(SET_RULE
       `!s t u v:C->bool.
          s SUBSET t /\ t SUBSET u /\ u SUBSET v ==> s SUBSET v`) THEN
      MAP_EVERY EXISTS_TAC [`kf:C->bool`; `kk:C->bool`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[IN_FIXED_FIELD] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:C->C` THEN
    REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM;
                MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD
                 (ASSUME `(mm:C->bool) subfield_of c`)] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(t:C->C) IN I0` MP_TAC THENL
     [FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o check
       (fun th -> is_eq(concl th) && rand(concl th) = `I0:(C->C)->bool` &&
                  is_comb(lhs(concl th)) && is_const(rator(lhs(concl th))) &&
                  fst(dest_const(rator(lhs(concl th)))) = "group_carrier")) THEN
      REWRITE_TAC[GALOIS_GROUP; IN_ELIM_THM; I_THM;
                  MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD
                   (ASSUME `(kf:C->bool) subfield_of c`)] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:C` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `mm:C->bool`)) (concl th) &&
        can (find_term ((=) `t:C->C`)) (concl th))) THEN
      MATCH_MP_TAC(SET_RULE
       `!s t u (z:C). s SUBSET t /\ t SUBSET u /\ z IN s ==> z IN u`) THEN
      MAP_EVERY EXISTS_TAC [`kf:C->bool`; `kk:C->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "I0" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    USE_THEN "contra" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `mm:C->bool`)) (concl th) &&
        can (find_term ((=) `t:C->C`)) (concl th))) THEN
      MATCH_MP_TAC(SET_RULE
       `!s t u (z:C). s SUBSET t /\ t SUBSET u /\ z IN s ==> z IN u`) THEN
      MAP_EVERY EXISTS_TAC
       [`{z:C | z IN ring_carrier c /\ ring_pow c z p = ring_1 c}`;
        `kk:C->bool`] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `mm:C->bool`)) (concl th) &&
        can (find_term ((=) `t:C->C`)) (concl th))) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `mm:C->bool`)) (concl th) &&
        can (find_term ((=) `b:num->C`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Kummer descent: y = w * product of powers of the b i, w in kk *)
  MP_TAC(ISPECL [`c:C ring`; `kk:C->bool`; `p:num`; `b:num->C`; `n:num`;
                 `y:C`] KUMMER_ROOT_DESCENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `u:num->C`)) (concl th) &&
        can (find_term ((=) `b:num->C`)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(kf:C->bool) SUBSET kk` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `kf:C->bool`)) (concl th) &&
        can (find_term ((=) `u:num->C`)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(kf:C->bool) SUBSET kk` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` (X_CHOOSE_THEN `a:num->num`
    STRIP_ASSUME_TAC)) THEN
  (* g(b i) = 1, so g(y) = g(w), and g(w)^p = g(h x) *)
  REMOVE_THEN "contra" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!i. i < n ==> (b:num->C) i IN ring_carrier c /\ (g:C->real)(b i) = &1`
  (LABEL_TAC "gb") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `u:num->C`)) (concl th) &&
      can (find_term ((=) `b:num->C`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g:C->real)((b:num->C) i) pow p = &1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(b:num->C) i`; `p:num`]
        ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MP_TAC(SPECL [`(g:C->real)((b:num->C) i)`; `p:num`] REAL_POW_EQ_1_IMP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(b:num->C) i` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_0:C ring->C`)) (concl th) &&
      not(can (find_term ((=) `ring_mul:C ring->C->C->C`)) (concl th)) &&
      can (find_term ((=) `(&0):real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:C) IN ring_carrier c /\ ~(w = ring_0 c) /\
    (g:C->real) w pow p =
    g((h:((num->int->bool)#(num->int->bool)->bool)->C) x)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:C) IN ring_carrier c` ASSUME_TAC THENL
     [UNDISCH_TAC `(kk:C->bool) subfield_of c` THEN
      DISCH_THEN(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `pr = ring_product c {i:num | i < n}
            (\i. ring_pow c ((b:num->C) i) (a i))` THEN
    SUBGOAL_THEN `(pr:C) IN ring_carrier c /\ (g:C->real) pr = &1`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "pr" THEN REWRITE_TAC[RING_PRODUCT] THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`;
                     `\i. ring_pow c ((b:num->C) i) (a i)`; `{i:num | i < n}`]
        ABSOLUTE_VALUE_RING_PRODUCT) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FIELD_NONTRIVIAL; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
        X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_POW THEN
        USE_THEN "gb" (fun th -> MP_TAC(MP (SPEC `i:num` th)
          (ASSUME `i:num < n`))) THEN
        SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC PRODUCT_EQ_1 THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "gb" (fun th -> STRIP_ASSUME_TAC(MP (SPEC `i:num` th)
        (ASSUME `i:num < n`))) THEN
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `(b:num->C) i`;
                     `(a:num->num) i`] ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_POW_ONE; FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[REAL_POW_ONE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:C->real) y = g w` ASSUME_TAC THENL
     [USE_THEN "gmul" (fun th -> MP_TAC(MP (SPECL [`w:C`; `pr:C`] th)
        (CONJ (ASSUME `(w:C) IN ring_carrier c`)
              (ASSUME `(pr:C) IN ring_carrier c`)))) THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `y:C`)) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `(h:((num->int->bool)#(num->int->bool)->bool)->C) x = ring_0 c`
      MP_TAC THENL
       [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rhs(concl th) =
          `(h:((num->int->bool)#(num->int->bool)->bool)->C) x`)) THEN
        FIRST_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) && lhs(concl th) = `y:C`)) THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_POW_ZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`padic_number_field p`; `c:C ring`;
                     `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                     `x:(num->int->bool)#(num->int->bool)->bool`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      MP_TAC(ISPECL [`c:C ring`; `g:C->real`; `y:C`; `p:num`]
        ABSOLUTE_VALUE_POW) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  (* some power g(w)^e with 0 < e < p is a quotient of values on kf *)
  MP_TAC(ISPECL [`subfield_generated c (kf:C->bool)`;
                 `subring_generated c ((zt:C) INSERT kf)`; `I:C->C`;
                 `g:C->real`; `p - 1`; `w:C`]
    NONARCHIMEDEAN_ABSOLUTE_VALUE_FINITE_EXTENSION_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    UNDISCH_TAC `nonarchimedean_absolute_value c (g:C->real)` THEN
    REWRITE_TAC[NONARCHIMEDEAN_ABSOLUTE_VALUE; CONJUNCT2 SUBRING_GENERATED] THEN
    MP_TAC(ISPECL [`c:C ring`; `(zt:C) INSERT kf`]
      RING_CARRIER_SUBRING_GENERATED_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MATCH_MP CARRIER_SUBFIELD_GENERATED_SUBFIELD
               (ASSUME `(kf:C->bool) subfield_of c`);
              I_THM; CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `a1:C`
    (X_CHOOSE_THEN `a2:C` STRIP_ASSUME_TAC))) THEN
  (* the values on kf are values on Q_p *)
  SUBGOAL_THEN
   `!z. z IN kf /\ ~(z = ring_0 c)
        ==> ?q. q IN ring_carrier(padic_number_field p) /\
                ~(q = ring_0(padic_number_field p)) /\
                (g:C->real) z =
                g((h:((num->int->bool)#(num->int->bool)->bool)->C) q)`
  (LABEL_TAC "vq") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC PADIC_ALGEBRAIC_CLOSURE_INERTIA_FIXED_VALUE THEN
    EXISTS_TAC `c:C ring` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(kf:C->bool) SUBSET ring_carrier c` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    UNDISCH_TAC `(z:C) IN kf` THEN
    USE_THEN "kf" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    USE_THEN "I0" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "vq" (MP_TAC o SPEC `a1:C`) THEN
  REMOVE_THEN "vq" (MP_TAC o SPEC `a2:C`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q2:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `q1:(num->int->bool)#(num->int->bool)->bool`
    STRIP_ASSUME_TAC) THEN
  (* the valuation of x is divisible by p *)
  UNDISCH_TAC
   `~(&p divides
      dedekind_valuation (padic_integer_ring p,padic_number_field p)
       (padic_integer_inclusion p)
       (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
       x)` THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC
   `vl = dedekind_valuation (padic_integer_ring p,padic_number_field p)
          (padic_integer_inclusion p)
          (ideal_generated (padic_integer_ring p)
            {padic_integer_map p (&p)})` THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier(padic_number_field p) /\
        ~(z = ring_0(padic_number_field p))
        ==> (g:C->real)
             ((h:((num->int->bool)#(num->int->bool)->bool)->C) z) =
            &p zpow --(vl z)`
  (LABEL_TAC "nv") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `z:(num->int->bool)#(num->int->bool)->bool` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `vl:((num->int->bool)#(num->int->bool)->bool)
                           ->int`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g:C->real) w pow p =
    &p zpow --((vl:((num->int->bool)#(num->int->bool)->bool)->int) x) /\
    (g:C->real) w pow e = &p zpow (vl q2 - vl q1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "nv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `(g:C->real) w pow e * g a2 = g a1` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "nv" (fun th -> REWRITE_TAC[MP (SPEC
     `q1:(num->int->bool)#(num->int->bool)->bool` th)
      (CONJ (ASSUME `q1 IN ring_carrier(padic_number_field p)`)
            (ASSUME `~(q1 = ring_0(padic_number_field p))`))]) THEN
    USE_THEN "nv" (fun th -> REWRITE_TAC[MP (SPEC
     `q2:(num->int->bool)#(num->int->bool)->bool` th)
      (CONJ (ASSUME `q2 IN ring_carrier(padic_number_field p)`)
            (ASSUME `~(q2 = ring_0(padic_number_field p))`))]) THEN
    SUBGOAL_THEN
     `(vl:((num->int->bool)#(num->int->bool)->bool)->int) q2 - vl q1 =
      --(vl q1) - --(vl q2)`
    SUBST1_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[REAL_ZPOW_SUB; REAL_OF_NUM_EQ; ASSUME `~(p = 0)`] THEN
    SUBGOAL_THEN
     `~(&p zpow --((vl:((num->int->bool)#(num->int->bool)->bool)->int) q2) =
        &0)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_ZPOW_EQ_0; REAL_OF_NUM_EQ]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((vl:((num->int->bool)#(num->int->bool)->bool)->int) q2 - vl q1) * &p =
    --(vl x) * &e`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`&p:real`;
                  `((vl:((num->int->bool)#(num->int->bool)->bool)->int) q2 -
                    vl q1) * &p`;
                  `--((vl:((num->int->bool)#(num->int->bool)->bool)->int) x) *
                   &e`]
      lemma) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM REAL_ZPOW_ZPOW; REAL_ZPOW_NUM] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      concl th =
      `(g:C->real) w pow e =
       &p zpow ((vl:((num->int->bool)#(num->int->bool)->bool)->int) q2 -
                vl q1)`)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
      concl th =
      `(g:C->real) w pow p =
       &p zpow --((vl:((num->int->bool)#(num->int->bool)->bool)->int) x)`)) THEN
    REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&p:int`; `(vl:((num->int->bool)#(num->int->bool)->bool)
                  ->int) x`; `&e:int`] INT_PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[INT_PRIME] THEN ANTS_TAC THENL
   [REWRITE_TAC[int_divides] THEN
    EXISTS_TAC `(vl:((num->int->bool)#(num->int->bool)->bool)->int) q1 -
                vl q2` THEN
    UNDISCH_TAC
     `((vl:((num->int->bool)#(num->int->bool)->bool)->int) q2 - vl q1) * &p =
      --(vl x) * &e` THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
  REWRITE_TAC[GSYM num_divides] THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC);;

let PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA = prove
 (`!p (c:C ring) h g n (u:num->C) (b:num->C) x y.
        prime p /\ algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) h /\
        nonarchimedean_absolute_value c g /\
        (!z. z IN ring_carrier c
             ==> (g z <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (h o padic_integer_inclusion p) z)) /\
        (!i. i < n
             ==> u i IN ring_carrier c /\ g(u i) = &1 /\
                 (!t. t IN group_carrier
                            (galois_group(padic_number_field p,c) h) /\
                      (!z. z IN ring_carrier c /\ g z <= &1
                           ==> g(ring_sub c (t z) z) < &1)
                      ==> t(u i) = u i) /\
                 b i IN ring_carrier c /\ ring_pow c (b i) p = u i) /\
        x IN ring_carrier(padic_number_field p) /\
        ~(x = ring_0(padic_number_field p)) /\
        ~(&p divides
          dedekind_valuation (padic_integer_ring p,padic_number_field p)
           (padic_integer_inclusion p)
           (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
           x) /\
        y IN ring_carrier c /\ ring_pow c y p = h x
        ==> ?t. t IN group_carrier(galois_group(padic_number_field p,c) h) /\
                (!z. z IN ring_carrier c /\ g z <= &1
                     ==> g(ring_sub c (t z) z) < &1) /\
                (!z. z IN ring_carrier c /\ ring_pow c z p = ring_1 c
                     ==> t z = z) /\
                (!i. i < n ==> t(b i) = b i) /\ ~(t y = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ball") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `field(c:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`]
    PADIC_ALGEBRAIC_EXTENSION_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g0:C->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ball0") (K ALL_TAC))))) THEN
  (* g and g0 have the same unit ball, hence the same inertia condition *)
  SUBGOAL_THEN
   `!z. z IN ring_carrier c ==> ((g0:C->real) z <= &1 <=> (g:C->real) z <= &1)`
  ASSUME_TAC THENL
   [REMOVE_THEN "ball" (fun th -> REMOVE_THEN "ball0" (fun th0 ->
      SIMP_TAC[th; th0]));
    ALL_TAC] THEN
  REMOVE_THEN "ball" (K ALL_TAC) THEN REMOVE_THEN "ball0" (K ALL_TAC) THEN
  MP_TAC(ISPECL [`c:C ring`; `g0:C->real`; `g:C->real`]
    ABSOLUTE_VALUE_SAME_UNIT_BALL) THEN
  ASM_SIMP_TAC[NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_number_field p,c)
               (h:((num->int->bool)#(num->int->bool)->bool)->C))
        ==> ((!z. z IN ring_carrier c /\ (g0:C->real) z <= &1
                  ==> g0(ring_sub c (t z) z) < &1) <=>
             (!z. z IN ring_carrier c /\ (g:C->real) z <= &1
                  ==> g(ring_sub c (t z) z) < &1))`
  (LABEL_TAC "tr") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!z. z IN ring_carrier c ==> (t:C->C) z IN ring_carrier c`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM;
                    RING_HOMOMORPHISM_IN_CARRIER];
      ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[RING_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p:num`; `c:C ring`;
                 `h:((num->int->bool)#(num->int->bool)->bool)->C`;
                 `g0:C->real`; `n:num`; `u:num->C`; `b:num->C`;
                 `x:(num->int->bool)#(num->int->bool)->bool`; `y:C`]
    PADIC_ALGEBRAIC_CLOSURE_KUMMER_INERTIA_NORMALIZED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `u:num->C`)) (concl th) &&
      can (find_term ((=) `b:num->C`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "tr" (MP_TAC o SPEC `t:C->C`) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REMOVE_THEN "tr" (MP_TAC o SPEC `t:C->C`) THEN
    ASM_REWRITE_TAC[]]);;
