(* ========================================================================= *)
(* Case I of Fermat's Last Theorem for a regular prime p >= 5 (Kummer): no   *)
(* solution of x^p + y^p = w^p in integers with x coprime to y and to w and  *)
(* p not dividing x y w (CYCLOTOMIC_FIELD_FLT_CASE_I), stated for a          *)
(* cyclotomic field k = Q(z), z of order p, with p coprime to the class      *)
(* number of Z[z]. No new constant.                                          *)
(*                                                                           *)
(* Routes. The x + z^j y (j < p) are pairwise comaximal in Z[z]              *)
(* (CYCLOTOMIC_FIELD_LINEAR_FACTORS_COPRIME: p does not divide x + y,        *)
(* FLT_CASE_I_SUM_NOT_DIVIDES) with product w^p                              *)
(* (RING_PRODUCT_ADD_ROOTS_OF_UNITY), so x + z y = u a^p                     *)
(* (NUMBER_FIELD_COPRIME_MUL_POW of ANT/classgroup_group.ml,                 *)
(* CYCLOTOMIC_FIELD_CASE_I_FACTOR). Kummer's lemma on units and a^p = A mod  *)
(* p give x + z y = z^(2j) (x + z^(-1) y) mod p                              *)
(* (CYCLOTOMIC_FIELD_CASE_I_CONJUGATE), and the basis lemma, with an         *)
(* exponent in {2,3,4} missing from the four exponents, gives x = y mod p    *)
(* (CYCLOTOMIC_FIELD_CASE_I_BASIS, CYCLOTOMIC_FIELD_FLT_CASE_I_CONG). The    *)
(* same for (x,-w,-y) gives x = -w, so 3 x^p = x^p + y^p - w^p = 0 mod p.    *)
(*                                                                           *)
(* Uses: FLT/cyclotomic_kummer.ml, ANT/classgroup_group.ml,                  *)
(* ANT/ideal_arith.ml (COMAXIMAL_IDEAL_PRODUCT, IDEAL_PRODUCT_PRINCIPAL),    *)
(* Library/primitive.ml (INT_PRIME).                                         *)
(*                                                                           *)
(* Use: FLT for 5, 7, 11, 13, with Case II.                                  *)
(* ========================================================================= *)

needs "ANT/classgroup_group.ml";;
needs "ANT/ideal_arith.ml";;
needs "Library/primitive.ml";;
needs "FLT/cyclotomic_kummer.ml";;

(* ------------------------------------------------------------------------- *)
(* Comaximality of the linear factors.                                       *)
(* ------------------------------------------------------------------------- *)

(* For coprime x, y with p not dividing x + y, the x + z^i y (i < p) are    *)
(* pairwise comaximal in Z[z]: the ideal (x + z^i y, x + z^j y) contains    *)
(* z^j - z^i (Bezout on x, y), hence 1 - z, hence x + y and p, hence 1.     *)
let CYCLOTOMIC_FIELD_LINEAR_FACTORS_COPRIME_LT = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) i j.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        coprime(x,y) /\ ~(&p divides (x + y)) /\ i < j /\ j < p
        ==> ideal_generated (ring_of_integers k)
             {ring_add k (ring_of_int k x)
                (ring_mul k (ring_pow k z i) (ring_of_int k y)),
              ring_add k (ring_of_int k x)
                (ring_mul k (ring_pow k z j) (ring_of_int k y))} =
            ring_carrier(ring_of_integers k)`,
  let JMEM_TAC =
    REPEAT(FIRST_ASSUM ACCEPT_TAC ORELSE
           ((USE_THEN "addj" MATCH_MP_TAC ORELSE
             USE_THEN "subj" MATCH_MP_TAC ORELSE
             USE_THEN "mulj" MATCH_MP_TAC) THEN CONJ_TAC)) THEN
    ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_pow k (z:A) n IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `z:A`; `n:num`] RING_POW) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (ring_of_int k n:A) IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `n:int`] RING_OF_INT) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_add k (ring_of_int k x)
          (ring_mul k (ring_pow k (z:A) n) (ring_of_int k y)) IN
        ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `ring_add (ring_of_integers k) (ring_of_int k x)
        (ring_mul (ring_of_integers k) (ring_pow k (z:A) n)
           (ring_of_int k y)) IN
      ring_carrier(ring_of_integers k)`
    MP_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ring_of_int k x:A) IN ring_carrier(ring_of_integers k) /\
    (ring_of_int k y:A) IN ring_carrier(ring_of_integers k) /\
    ring_add k (ring_of_int k x)
      (ring_mul k (ring_pow k (z:A) i) (ring_of_int k y)) IN
    ring_carrier(ring_of_integers k) /\
    ring_add k (ring_of_int k x)
      (ring_mul k (ring_pow k (z:A) j) (ring_of_int k y)) IN
    ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `X = ring_of_int k x:A` THEN
  ABBREV_TAC `Y = ring_of_int k y:A` THEN
  ABBREV_TAC `ai = ring_add k X (ring_mul k (ring_pow k z i) Y):A` THEN
  ABBREV_TAC `aj = ring_add k X (ring_mul k (ring_pow k z j) Y):A` THEN
  ABBREV_TAC `J = ideal_generated (ring_of_integers k) {ai:A,aj}` THEN
  SUBGOAL_THEN
   `ring_ideal (ring_of_integers k) (J:A->bool) /\ (ai:A) IN J /\ aj IN J`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    CONJ_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_INSERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_IDEAL_EQ_CARRIER] THEN REWRITE_TAC[RING_OF_INTEGERS] THEN
  SUBGOAL_THEN `!a b:A. a IN J /\ b IN J ==> ring_add k a b IN J`
  (LABEL_TAC "addj") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_add (ring_of_integers k) a b IN (J:A->bool)` MP_TAC
    THENL [MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[];
           REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b:A. a IN J /\ b IN J ==> ring_sub k a b IN J`
  (LABEL_TAC "subj") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_sub (ring_of_integers k) a b IN (J:A->bool)` MP_TAC
    THENL [MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[];
           REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN ring_carrier(ring_of_integers k) /\ b IN J
            ==> ring_mul k a b IN J`
  (LABEL_TAC "mulj") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul (ring_of_integers k) a b IN (J:A->bool)` MP_TAC
    THENL [MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[];
           REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier(ring_of_integers k) ==> a IN ring_carrier k`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_COPRIME_BEZOUT] o check
   (fun th -> concl th = `coprime(x:int,y)`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_TAC `v:int`)) THEN
  SUBGOAL_THEN
   `ring_add k (ring_mul k X (ring_of_int k u))
               (ring_mul k Y (ring_of_int k v)) = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN
    REWRITE_TAC[GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_ADD] THEN
    ASM_REWRITE_TAC[RING_OF_INT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (ring_pow k z j) (ring_pow k (z:A) i) IN J`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_pow k z j) (ring_pow k (z:A) i) =
      ring_add k
       (ring_mul k (ring_of_int k u)
         (ring_sub k (ring_mul k (ring_pow k z j) ai)
                     (ring_mul k (ring_pow k z i) aj)))
       (ring_mul k (ring_of_int k v) (ring_sub k aj ai))`
    SUBST1_TAC THENL
     [UNDISCH_TAC
       `ring_add k (ring_mul k X (ring_of_int k u))
                   (ring_mul k Y (ring_of_int k v)) = ring_1 (k:A ring)` THEN
      MP_TAC(ISPECL [`k:A ring`; `u:int`] RING_OF_INT) THEN
      MP_TAC(ISPECL [`k:A ring`; `v:int`] RING_OF_INT) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `i:num`] RING_POW) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`] RING_POW) THEN
      SUBGOAL_THEN `(X:A) IN ring_carrier k /\ (Y:A) IN ring_carrier k`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["ai"; "aj"] THEN
      SPEC_TAC(`ring_pow k (z:A) j`,`zj:A`) THEN
      SPEC_TAC(`ring_pow k (z:A) i`,`zi:A`) THEN
      SPEC_TAC(`ring_of_int k u:A`,`uu:A`) THEN
      SPEC_TAC(`ring_of_int k v:A`,`vv:A`) THEN
      CONV_TAC RING_RULE;
      JMEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `i < p /\ 0 < j - i /\ j - i < p` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`i:num < j`; `j:num < p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub k (ring_pow k z (j - i)) (ring_1 k) IN (J:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_pow k z (j - i)) (ring_1 k) =
      ring_mul k (ring_pow k z (p - i))
        (ring_sub k (ring_pow k z j) (ring_pow k (z:A) i))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_mul k (ring_pow k z (p - i)) (ring_pow k z i) = ring_1 k /\
        ring_pow k z j =
        ring_mul k (ring_pow k z i) (ring_pow k (z:A) (j - i))`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
        ASM_SIMP_TAC[ARITH_RULE `(i:num) < p ==> p - i + i = p`;
                     ARITH_RULE `(i:num) < j ==> i + (j - i) = j`] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          concl th = `ring_order k (z:A) = p`)) THEN
        ASM_SIMP_TAC[RING_POW_RING_ORDER];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `i:num`] RING_POW) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `j - i:num`] RING_POW) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `p - i:num`] RING_POW) THEN
      MP_TAC(ISPECL [`k:A ring`; `z:A`; `j:num`] RING_POW) THEN
      ASM_REWRITE_TAC[] THEN
      SPEC_TAC(`ring_pow k (z:A) j`,`zj:A`) THEN
      SPEC_TAC(`ring_pow k (z:A) i`,`zi:A`) THEN
      SPEC_TAC(`ring_pow k (z:A) (j - i)`,`zd:A`) THEN
      SPEC_TAC(`ring_pow k (z:A) (p - i)`,`zq:A`) THEN
      REWRITE_TAC[IMP_CONJ] THEN CONV_TAC RING_RULE;
      JMEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers k) {ring_sub k (ring_1 k) z} SUBSET
    (J:A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
    MATCH_MP_TAC(SET_RULE `!x:A s t. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC
     `ideal_generated (ring_of_integers k)
        {ring_sub k (ring_pow k z (j - i)) (ring_1 (k:A ring))}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CYCLOTOMIC_FIELD_LAMBDA_IN_POW_SUB_1 THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      MAP_EVERY UNDISCH_TAC [`0 < (j:num) - i`; `(j:num) - i < p`] THEN
      ARITH_TAC;
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_add k X (Y:A) IN J` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_sub k (ring_pow k z i) (ring_1 k) IN (J:A->bool)`
    ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
        is_comb(concl th) && rand(concl th) = `J:A->bool`)) THEN
      MATCH_MP_TAC CYCLOTOMIC_FIELD_POW_SUB_1_IN_LAMBDA THEN
      EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add k X Y =
      ring_sub k ai
        (ring_mul k Y (ring_sub k (ring_pow k (z:A) i) (ring_1 k)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `z:A`; `i:num`] RING_POW) THEN
      SUBGOAL_THEN `(X:A) IN ring_carrier k /\ (Y:A) IN ring_carrier k`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "ai" THEN
      SPEC_TAC(`ring_pow k (z:A) i`,`zi:A`) THEN CONV_TAC RING_RULE;
      JMEM_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num k p:A IN J` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
      CYCLOTOMIC_FIELD_P_IDEAL_SUBSET_LAMBDA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(SET_RULE
     `!x:A s t u. x IN s /\ t SUBSET u ==> s SUBSET t ==> x IN u`) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `p:num`] RING_OF_NUM) THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x + y:int`; `&p:int`] INT_PRIME_COPRIME) THEN
  ASM_REWRITE_TAC[INT_PRIME; INT_COPRIME_BEZOUT] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int` (X_CHOOSE_TAC `t:int`)) THEN
  SUBGOAL_THEN
   `ring_1 k:A =
    ring_add k (ring_mul k (ring_of_int k s) (ring_of_num k p))
               (ring_mul k (ring_of_int k t) (ring_add k X Y))`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN
    REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_ADD;
                GSYM RING_OF_INT_MUL] THEN
    SUBGOAL_THEN `s * &p + t * (x + y):int = &1` SUBST1_TAC THENL
     [UNDISCH_TAC `&p * s + (x + y) * t:int = &1` THEN INT_ARITH_TAC;
      REWRITE_TAC[RING_OF_INT_1]];
    JMEM_TAC]);;

(* The same for any i <> j below p, in the comaximality form used by         *)
(* NUMBER_FIELD_COPRIME_MUL_POW.                                             *)
let CYCLOTOMIC_FIELD_LINEAR_FACTORS_COPRIME = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) i j.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\
        coprime(x,y) /\ ~(&p divides (x + y)) /\
        i < p /\ j < p /\ ~(i = j)
        ==> ring_setadd (ring_of_integers k)
             (ideal_generated (ring_of_integers k)
               {ring_add k (ring_of_int k x)
                  (ring_mul k (ring_pow k z i) (ring_of_int k y))})
             (ideal_generated (ring_of_integers k)
               {ring_add k (ring_of_int k x)
                  (ring_mul k (ring_pow k z j) (ring_of_int k y))}) =
            ring_carrier(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM IDEAL_GENERATED_UNION; SET_RULE
   `{a:A} UNION {b} = {a,b}`] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
   `~(i:num = j) ==> i < j \/ j < i`))
  THENL [ALL_TAC; ONCE_REWRITE_TAC[INSERT_COMM]] THEN
  MATCH_MP_TAC CYCLOTOMIC_FIELD_LINEAR_FACTORS_COPRIME_LT THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Case I.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* In Case I, p does not divide x + y: x + y divides x^p + y^p = w^p.       *)
let FLT_CASE_I_SUM_NOT_DIVIDES = prove
 (`!p (x:int) (y:int) (w:int).
        prime p /\ ODD p /\ x pow p + y pow p = w pow p /\ ~(&p divides w)
        ==> ~(&p divides (x + y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x + y) divides (x pow p + y pow p)` MP_TAC THENL
   [MP_TAC(SPECL [`x + y:int`; `p:num`; `x:int`; `--y:int`] INT_CONG_POW) THEN
    ANTS_TAC THENL [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    REWRITE_TAC[INT_POW_NEG; GSYM NOT_ODD; ASSUME `ODD p`] THEN
    CONV_TAC INTEGER_RULE;
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  UNDISCH_TAC `~(&p divides (w:int))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[INT_PRIME] THEN ASM_MESON_TAC[INT_DIVIDES_TRANS]);;

(* For p regular, x^p + y^p = w^p with coprime x, y and p not dividing     *)
(* x + y gives x + z y = u a^p: x + z y is comaximal with the product of    *)
(* the other x + z^j y (CYCLOTOMIC_FIELD_LINEAR_FACTORS_COPRIME), and the   *)
(* product of all of them is w^p (RING_PRODUCT_ADD_ROOTS_OF_UNITY).         *)
let CYCLOTOMIC_FIELD_CASE_I_FACTOR = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) (w:int).
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        coprime(p,class_number(ring_of_integers k)) /\
        coprime(x,y) /\ ~(&p divides (x + y)) /\
        x pow p + y pow p = w pow p
        ==> ?u a. ring_unit (ring_of_integers k) u /\
                  a IN ring_carrier(ring_of_integers k) /\
                  ring_add k (ring_of_int k x)
                             (ring_mul k z (ring_of_int k y)) =
                  ring_mul k u (ring_pow k a p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ ODD p /\ ~(p = 0) /\ 1 < p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[PRIME_ODD]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  ABBREV_TAC
   `f = \j. ring_add k (ring_of_int k x)
              (ring_mul k (ring_pow k z j) (ring_of_int k y)):A` THEN
  SUBGOAL_THEN `!j. (f:num->A) j IN ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_add (ring_of_integers k) (ring_of_int (ring_of_integers k) x)
        (ring_mul (ring_of_integers k) (ring_pow (ring_of_integers k) z j)
           (ring_of_int (ring_of_integers k) y)) IN
      ring_carrier(ring_of_integers k):A->bool`
    MP_TAC THENL
     [MATCH_MP_TAC RING_ADD THEN REWRITE_TAC[RING_OF_INT] THEN
      MATCH_MP_TAC RING_MUL THEN REWRITE_TAC[RING_OF_INT] THEN
      MATCH_MP_TAC RING_POW THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product k {j | j < p} (f:num->A) =
    ring_pow k (ring_of_int k w) p`
  ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `ring_of_int k x:A`;
                   `ring_of_int k y:A`] RING_PRODUCT_ADD_ROOTS_OF_UNITY) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM RING_OF_INT_POW; GSYM RING_OF_INT_ADD] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:num->A) 1 IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product k {j | j < p} (f:num->A) =
    ring_mul k (f 1) (ring_product k ({j | j < p} DELETE 1) f)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `{j:num | j < p} = 1 INSERT ({j | j < p} DELETE 1)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [MATCH_MP_TAC(SET_RULE `(a:num) IN s ==> s = a INSERT (s DELETE a)`) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; FINITE_DELETE; FINITE_NUMSEG_LT;
                   IN_DELETE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_setadd (ring_of_integers k)
      (ideal_generated (ring_of_integers k) {(f:num->A) 1})
      (ideal_generated (ring_of_integers k)
         {ring_product k ({j | j < p} DELETE 1) f}) =
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_product k ({j | j < p} DELETE 1) (f:num->A) =
      ring_product (ring_of_integers k) ({j | j < p} DELETE 1) f`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_RING_OF_INTEGERS THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ring_of_integers k:A ring`; `{j:num | j < p} DELETE 1`;
                   `f:num->A`] IDEAL_PRODUCT_PRINCIPAL) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; FINITE_NUMSEG_LT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC COMAXIMAL_IDEAL_PRODUCT THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; FINITE_DELETE;
                FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_DELETE; IN_ELIM_THM] THEN
    STRIP_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CYCLOTOMIC_FIELD_LINEAR_FACTORS_COPRIME THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(f:num->A) 1`;
                 `ring_product k ({j | j < p} DELETE 1) (f:num->A)`;
                 `ring_of_int k w:A`; `p:num`]
    NUMBER_FIELD_COPRIME_MUL_POW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `{j:num | j < p} DELETE 1`;
                     `f:num->A`] RING_PRODUCT) THEN
      MP_TAC(ISPECL [`k:A ring`; `{j:num | j < p} DELETE 1`; `f:num->A`]
        RING_PRODUCT_RING_OF_INTEGERS) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `w:int`] RING_OF_INT) THEN
      REWRITE_TAC[RING_OF_INTEGERS];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && is_comb(rand(concl th)) &&
        fst(strip_comb(rand(concl th))) = `ring_mul:A ring->A->A->A`)) THEN
      ASM_REWRITE_TAC[]];
    EXPAND_TAC "f" THEN ASM_SIMP_TAC[RING_POW_1]]);;

(* From x + z y = u a^p: with u = z^j v, v real (Kummer's unit lemma) and   *)
(* a^p = A mod p, conjugation gives x + z y = z^(2j) (x + z^(-1) y) mod p.  *)
let CYCLOTOMIC_FIELD_CASE_I_CONJUGATE = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) u a.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ ~(p = 2) /\
        ring_unit (ring_of_integers k) u /\
        a IN ring_carrier(ring_of_integers k) /\
        ring_add k (ring_of_int k x) (ring_mul k z (ring_of_int k y)) =
        ring_mul k u (ring_pow k a p)
        ==> ?s t. s < p /\ t < p /\ (t + 1 == s) (mod p) /\
                  ring_sub k
                   (ring_add k (ring_of_int k x)
                               (ring_mul k z (ring_of_int k y)))
                   (ring_add k (ring_mul k (ring_pow k z s) (ring_of_int k x))
                               (ring_mul k (ring_pow k z t) (ring_of_int k y)))
                  IN ideal_generated (ring_of_integers k) {ring_of_int k (&p)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLOTOMIC_ROOT_IN_RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`]
    CYCLOTOMIC_FIELD_INVERSION_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t))
   [RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
    RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_INT] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_ORDER_NONZERO_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `c:A->A`; `u:A`]
    CYCLOTOMIC_FIELD_UNIT_ROOT_TIMES_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `a:A`]
    CYCLOTOMIC_FIELD_POW_CONGRUENT_INTEGER) THEN
  ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM] THEN
  DISCH_THEN(X_CHOOSE_TAC `A:int`) THEN
  ABBREV_TAC `y0 = ring_pow k (z:A) (p - 1)` THEN
  SUBGOAL_THEN
   `ring_add k (ring_of_int k x) (ring_mul k y0 (ring_of_int k y)) =
    ring_mul k (ring_mul k (ring_pow k y0 j) v)
               (ring_pow k ((c:A->A) a) p)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `c:A->A` o check (fun th ->
      concl th =
      `ring_add k (ring_of_int k x) (ring_mul k z (ring_of_int k y)) =
       ring_mul k u (ring_pow k (a:A) p)`)) THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (v:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET];
        ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET;
                      SUBSET]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_INT; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (v:A) IN ring_carrier k /\
                (v:A) IN ring_carrier(ring_of_integers k) /\
                (y0:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_pow k z j) (ring_pow k y0 j) = ring_1 (k:A ring)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MUL_POW] THEN
    SUBGOAL_THEN `ring_mul k z (y0:A) = ring_1 k`
     (fun th -> REWRITE_TAC[th; RING_POW_ONE]) THEN
    EXPAND_TAC "y0" THEN ASM_SIMP_TAC[GSYM(CONJUNCT2 ring_pow);
      ARITH_RULE `~(p = 0) ==> SUC(p - 1) = p`] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `ring_order k (z:A) = p`)) THEN
    ASM_SIMP_TAC[RING_POW_RING_ORDER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k (ring_pow k ((c:A->A) a) p) (ring_of_int k A) IN
    ideal_generated (ring_of_integers k) {ring_of_int k (&p)}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub k (ring_pow k ((c:A->A) a) p) (ring_of_int k A) =
      c (ring_sub k (ring_pow k a p) (ring_of_int k A))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_POW; RING_OF_INT]; ALL_TAC] THEN
    MATCH_MP_TAC GALOIS_GROUP_IDEAL_INTEGER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`(2 * j) MOD p`; `((2 * j) MOD p + (p - 1)) MOD p`] THEN
  ABBREV_TAC `s = (2 * j) MOD p` THEN
  ABBREV_TAC `t = (s + (p - 1)) MOD p` THEN
  SUBGOAL_THEN `(s:num) < p /\ (t:num) < p` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "s"] THEN REWRITE_TAC[MOD_LT_EQ] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((t:num) + 1 == s) (mod p)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `((s:num) + (p - 1)) + 1` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONG_ADD THEN REWRITE_TAC[CONG_REFL] THEN
      EXPAND_TAC "t" THEN REWRITE_TAC[CONG_MOD];
      SUBGOAL_THEN `((s:num) + (p - 1)) + 1 = s + p` SUBST1_TAC THENL
       [UNDISCH_TAC `~(p = 0)` THEN ARITH_TAC; CONV_TAC NUMBER_RULE]];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `ring_pow k (z:A) s = ring_mul k (ring_pow k z j) (ring_pow k z j) /\
    ring_pow k (z:A) t = ring_mul k (ring_pow k z s) y0`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y0" THEN ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_EQ_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC `2 * j` THEN
      REWRITE_TAC[ARITH_RULE `2 * j = j + j`; CONG_REFL] THEN
      EXPAND_TAC "s" THEN REWRITE_TAC[ARITH_RULE `2 * j = j + j`; CONG_MOD];
      EXPAND_TAC "t" THEN REWRITE_TAC[CONG_MOD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:A->A) a IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub k
     (ring_mul k (ring_mul k (ring_pow k z j) v) (ring_pow k a p))
     (ring_add k (ring_mul k (ring_pow k z s) (ring_of_int k x))
                 (ring_mul k (ring_pow k z t) (ring_of_int k y))) =
    ring_mul (ring_of_integers k) (ring_mul k (ring_pow k (z:A) j) v)
     (ring_sub (ring_of_integers k)
        (ring_sub k (ring_pow k a p) (ring_of_int k A))
        (ring_sub k (ring_pow k ((c:A->A) a) p) (ring_of_int k A)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_INTEGERS] THEN
    UNDISCH_TAC
     `ring_add k (ring_of_int k x) (ring_mul k y0 (ring_of_int k y)) =
      ring_mul k (ring_mul k (ring_pow k y0 j) v)
                 (ring_pow k ((c:A->A) a) p)` THEN
    UNDISCH_TAC
     `ring_mul k (ring_pow k z j) (ring_pow k y0 j) = ring_1 (k:A ring)` THEN
    UNDISCH_TAC
     `ring_pow k (z:A) s = ring_mul k (ring_pow k z j) (ring_pow k z j)` THEN
    UNDISCH_TAC `ring_pow k (z:A) t = ring_mul k (ring_pow k z s) y0` THEN
    MAP_EVERY (fun t -> MP_TAC(ISPECL [`k:A ring`; t] RING_OF_INT))
     [`x:int`; `y:int`; `A:int`] THEN
    MAP_EVERY (fun (b,n) -> MP_TAC(ISPECL [`k:A ring`; b; n] RING_POW))
     [`z:A`,`j:num`; `z:A`,`s:num`; `z:A`,`t:num`; `y0:A`,`j:num`;
      `a:A`,`p:num`; `(c:A->A) a`,`p:num`] THEN
    REWRITE_TAC[ASSUME `(z:A) IN ring_carrier k`;
                ASSUME `(y0:A) IN ring_carrier k`;
                ASSUME `(a:A) IN ring_carrier k`;
                ASSUME `(c:A->A) a IN ring_carrier k`] THEN
    SPEC_TAC(`ring_pow k (z:A) j`,`zj:A`) THEN
    SPEC_TAC(`ring_pow k (z:A) s`,`zs:A`) THEN
    SPEC_TAC(`ring_pow k (z:A) t`,`zt:A`) THEN
    SPEC_TAC(`ring_pow k (y0:A) j`,`yj:A`) THEN
    SPEC_TAC(`ring_pow k (a:A) p`,`pp:A`) THEN
    SPEC_TAC(`ring_pow k ((c:A->A) a) p`,`cp:A`) THEN
    SPEC_TAC(`ring_of_int k x:A`,`xx:A`) THEN
    SPEC_TAC(`ring_of_int k y:A`,`yy:A`) THEN
    SPEC_TAC(`ring_of_int k A:A`,`aa:A`) THEN
    UNDISCH_TAC `(v:A) IN ring_carrier k` THEN
    UNDISCH_TAC `(y0:A) IN ring_carrier k` THEN
    SPEC_TAC(`v:A`,`vv:A`) THEN SPEC_TAC(`y0:A`,`w0:A`) THEN
    REWRITE_TAC[IMP_CONJ] THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (ring_of_integers k) (ring_pow (ring_of_integers k) z j) v IN
      ring_carrier(ring_of_integers k):A->bool`
    MP_TAC THENL
     [MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[RING_POW];
      REWRITE_TAC[RING_OF_INTEGERS]];
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]);;

(* The end of Kummer's Case I argument: if p >= 5 divides                    *)
(* x + z y - z^s x - z^t y in Z[z] with t + 1 = s mod p and p does not      *)
(* divide x or y, then p divides x - y; some exponent m in {2,3,4} misses   *)
(* {0,1,s,t}, so CYCLOTOMIC_FIELD_BASIS_CONGRUENT puts the coefficients of  *)
(* 1 and z in (p).                                                          *)
let CYCLOTOMIC_FIELD_CASE_I_BASIS = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) s t.
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ 5 <= p /\
        s < p /\ t < p /\ (t + 1 == s) (mod p) /\
        ~(&p divides x) /\ ~(&p divides y) /\
        ring_sub k
          (ring_add k (ring_of_int k x) (ring_mul k z (ring_of_int k y)))
          (ring_add k (ring_mul k (ring_pow k z s) (ring_of_int k x))
                      (ring_mul k (ring_pow k z t) (ring_of_int k y))) IN
        ideal_generated (ring_of_integers k) {ring_of_int k (&p)}
        ==> &p divides (x - y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ring_pow k (z:A) n IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  ABBREV_TAC
   `e = \i. ((if i = 0 then x else &0) + (if i = 1 then y else &0)) -
            (if i = s then x else &0) - (if i:num = t then y else &0):int`
  THEN
  SUBGOAL_THEN
   `!i j. i < p /\ j < p ==> ((e:num->int) i == e j) (mod &p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_FIELD_BASIS_CONGRUENT THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `z:A`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      is_comb(rand(concl th)) &&
      fst(strip_comb(rand(concl th))) =
      `ideal_generated:A ring->(A->bool)->A->bool`)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "e" THEN
    REWRITE_TAC[RING_OF_INT_ADD; RING_OF_INT_SUB] THEN
    ASM_SIMP_TAC[RING_ADD_RDISTRIB; RING_SUB_RDISTRIB; RING_OF_INT; RING_POW;
                 RING_ADD; RING_SUB] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SUB o
      lhand o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_ADD o
      lhand o lhand o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_OF_INT];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_POWERS_DELTA;
                 ARITH_RULE `5 <= p ==> 0 < p /\ 1 < p`] THEN
    ASM_SIMP_TAC[RING_POW_1; RING_POW_0; RING_MUL_RID; RING_OF_INT] THEN
    MP_TAC(ISPECL [`k:A ring`; `x:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `y:int`] RING_OF_INT) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `s:num`] RING_POW) THEN
    MP_TAC(ISPECL [`k:A ring`; `z:A`; `t:num`] RING_POW) THEN
    REWRITE_TAC[ASSUME `(z:A) IN ring_carrier k`] THEN
    UNDISCH_TAC `(z:A) IN ring_carrier k` THEN
    SPEC_TAC(`ring_pow k (z:A) s`,`zs:A`) THEN
    SPEC_TAC(`ring_pow k (z:A) t`,`zt:A`) THEN
    SPEC_TAC(`ring_of_int k x:A`,`xx:A`) THEN
    SPEC_TAC(`ring_of_int k y:A`,`yy:A`) THEN
    SPEC_TAC(`z:A`,`zz:A`) THEN CONV_TAC RING_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `?m. 2 <= m /\ m <= 4 /\ ~(m = s) /\ ~(m = t)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ARITH_RULE
     `(~(2 = s) /\ ~(2 = t)) \/ (~(3 = s) /\ ~(3 = t)) \/
      (~(4 = s) /\ ~(4 = t))`) THEN
    MESON_TAC[ARITH_RULE `2 <= 2 /\ 2 <= 4 /\ 2 <= 3 /\ 3 <= 4 /\ 4 <= 4`];
    ALL_TAC] THEN
  SUBGOAL_THEN `m < p /\ 0 < p /\ 1 < p /\ ~(m = 0) /\ ~(m = 1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`2 <= m`; `m <= 4`; `5 <= p`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:num->int) m = &0` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&p divides (e:num->int) 0 /\ &p divides e 1` MP_TAC THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`0`; `m:num`] th) THEN
      MP_TAC(SPECL [`1`; `m:num`] th)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(s = 0 /\ t = p - 1) \/ (~(s = 0) /\ t = s - 1)` MP_TAC THENL
   [ASM_CASES_TAC `(t:num) + 1 = p` THENL
     [DISJ1_TAC THEN
      SUBGOAL_THEN `s = 0` (fun th -> REWRITE_TAC[th]) THENL
       [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(t + 1 == s) (mod p)` THEN ASM_REWRITE_TAC[] THEN
        CONV_TAC NUMBER_RULE;
        UNDISCH_TAC `(t:num) + 1 = p` THEN ARITH_TAC];
      DISJ2_TAC THEN
      SUBGOAL_THEN `(t:num) + 1 = s` MP_TAC THENL
       [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `p:num` THEN
        ASM_REWRITE_TAC[] THEN
        MAP_EVERY UNDISCH_TAC [`(t:num) < p`; `~((t:num) + 1 = p)`] THEN
        ARITH_TAC;
        ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(0 = p - 1) /\ ~(1 = p - 1)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "e" THEN REWRITE_TAC[ARITH_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
   [REWRITE_TAC[INT_ADD_LID; INT_ADD_RID; INT_SUB_RZERO] THEN
    ASM_REWRITE_TAC[];
    ASM_CASES_TAC `s = 1` THEN ASM_REWRITE_TAC[ARITH_EQ] THENL
     [CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC[INT_ADD_RID; INT_SUB_RZERO] THEN SIMP_TAC[];
      SUBGOAL_THEN `~(0 = s - 1)` (fun th -> REWRITE_TAC[th]) THENL
       [MAP_EVERY UNDISCH_TAC [`~(s = 0)`; `~(s = 1)`] THEN ARITH_TAC;
        REWRITE_TAC[INT_ADD_RID; INT_SUB_RZERO] THEN ASM_REWRITE_TAC[]]]]);;

(* Case I gives x = y mod p (Kummer).                                        *)
let CYCLOTOMIC_FIELD_FLT_CASE_I_CONG = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) (w:int).
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ 5 <= p /\
        coprime(p,class_number(ring_of_integers k)) /\
        coprime(x,y) /\ ~(&p divides x) /\ ~(&p divides y) /\
        ~(&p divides w) /\ x pow p + y pow p = w pow p
        ==> &p divides (x - y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 2) /\ ODD p` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [UNDISCH_TAC `5 <= p` THEN ARITH_TAC; ASM_MESON_TAC[PRIME_ODD]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:int`; `y:int`; `w:int`]
    FLT_CASE_I_SUM_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:int`; `y:int`; `w:int`]
    CYCLOTOMIC_FIELD_CASE_I_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:int`; `y:int`; `u:A`; `a:A`]
    CYCLOTOMIC_FIELD_CASE_I_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (X_CHOOSE_THEN `t:num`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC CYCLOTOMIC_FIELD_CASE_I_BASIS THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `z:A`; `s:num`; `t:num`] THEN
  ASM_REWRITE_TAC[]);;

(* Case I of Fermat's Last Theorem for a regular prime p >= 5: no solution   *)
(* x^p + y^p = w^p with x coprime to y and to w and p not dividing x y w.   *)
(* Applied to (x,y,w) and (x,-w,-y) the congruence gives x = y = -w mod p,  *)
(* so 3 x^p = x^p + y^p - w^p = 0 mod p.                                    *)
let CYCLOTOMIC_FIELD_FLT_CASE_I = prove
 (`!(k:A ring) (z:A) p (x:int) (y:int) (w:int).
        number_field k /\ z IN ring_carrier k /\ ring_order k z = p /\
        subfield_generated k {z} = k /\ prime p /\ 5 <= p /\
        coprime(p,class_number(ring_of_integers k)) /\
        coprime(x,y) /\ coprime(x,w) /\ ~(&p divides (x * y * w)) /\
        x pow p + y pow p = w pow p
        ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ODD p /\ int_prime(&p)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_PRIME] THEN
    MP_TAC(SPEC `p:num` PRIME_ODD) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `5 <= p` THEN
    MATCH_MP_TAC(TAUT `(a ==> ~b) ==> a ==> (b \/ c) ==> c`) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((&p:int) divides x) /\ ~((&p:int) divides y) /\
    ~((&p:int) divides w)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((&p:int) divides x * y * w)` THEN REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`; `x:int`; `y:int`; `w:int`]
    CYCLOTOMIC_FIELD_FLT_CASE_I_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&p:int) divides (x - --w)` ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_FIELD_FLT_CASE_I_CONG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `z:A`; `--y:int`] THEN
    ASM_REWRITE_TAC[INT_POW_NEG; GSYM NOT_ODD; INT_DIVIDES_RNEG;
                    INT_COPRIME_RNEG] THEN
    UNDISCH_TAC `x pow p + y pow p = (w:int) pow p` THEN
    SPEC_TAC(`(x:int) pow p`,`a:int`) THEN
    SPEC_TAC(`(y:int) pow p`,`b:int`) THEN
    SPEC_TAC(`(w:int) pow p`,`c:int`) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&p:int) divides (&3 * x pow p)` MP_TAC THENL
   [SUBGOAL_THEN `((y:int) == x) (mod &p) /\ ((w:int) == --x) (mod &p)`
    MP_TAC THENL
     [UNDISCH_TAC `(&p:int) divides (x - --w)` THEN
      UNDISCH_TAC `(&p:int) divides (x - y)` THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o SPEC `p:num` o
      MATCH_MP INT_CONG_POW)) THEN
    REWRITE_TAC[INT_POW_NEG; GSYM NOT_ODD; ASSUME `ODD p`] THEN
    UNDISCH_TAC `x pow p + y pow p = (w:int) pow p` THEN
    SPEC_TAC(`(x:int) pow p`,`a:int`) THEN
    SPEC_TAC(`(y:int) pow p`,`b:int`) THEN
    SPEC_TAC(`(w:int) pow p`,`c:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`&p:int`; `&3:int`; `(x:int) pow p`] INT_PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [UNDISCH_TAC `(&p:int) divides &3` THEN
    REWRITE_TAC[GSYM num_divides] THEN
    DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
    UNDISCH_TAC `5 <= p` THEN ARITH_TAC;
    UNDISCH_TAC `~((&p:int) divides x)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC INT_PRIME_DIVPOW THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[]]);;
