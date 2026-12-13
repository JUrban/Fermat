(* ========================================================================= *)
(* GL_2 Haar measures are right invariant (unimodularity of GL_2) over rings *)
(* with a stable-range condition, and the cases of a field and of the        *)
(* infinite adele ring of a number field.                                    *)
(*                                                                           *)
(* Core: let r be a ring such that for all a b c e in r with a e - b c a     *)
(* unit there is x in r with a + x c a unit. Then every Haar measure m on    *)
(* GL_2(r) (for any second countable topology on GL_2(r)) is right           *)
(* invariant. The modulus D(g) of right translation by g is a positive       *)
(* multiplicative function on GL_2(r) which is 1 at central elements (the    *)
(* scalars); such a function is 1 on the elementary matrices (E(x) is        *)
(* conjugate to its inverse E(-x)) and on the diagonal matrices, hence on L  *)
(* D U for a unit a; the stable-range x gives E(x) g = L D U for every g in  *)
(* GL_2(r).                                                                  *)
(*                                                                           *)
(* Over a field (x = 0 if a is nonzero, else x = 1): right invariant and     *)
(* invariant under the inverse map.                                          *)
(* Over the infinite adele ring of a number field (componentwise,            *)
(* x(s) = 1 if a(s) = 0, else 0).                                            *)
(* Over the adele ring of a number field (the infinite part as over the      *)
(* infinite adele ring; at a finite place P, x_P = 0 if a_P is a unit of the *)
(* completed integers, else 1 unless a_P + c_P = 0, then 0; the completed    *)
(* integers form a local ring).                                              *)
(*                                                                           *)
(* Theorems:                                                                 *)
(*   ADELE_GL2_HAAR_RIGHT_INVARIANT;                                        *)
(*   FIELD_GL2_HAAR_RIGHT_INV_INVARIANT;                                     *)
(*   INFINITE_ADELE_GL2_HAAR_RIGHT_INVARIANT;                                *)
(*   GL2_HAAR_RIGHT_INVARIANT_STABLE and                                     *)
(*   INFINITE_ADELE_RING_GL2_STABLE_RANGE                                    *)
(*   are helpers.                                                            *)
(* ========================================================================= *)

needs "FLT/haarmeasure.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/adele_gltopology.ml";;
needs "FLT/infinite_adele_mixed.ml";;

(* ------------------------------------------------------------------------- *)
(* Core helper (see the header). Local lemmas, in proof order: the modulus   *)
(* of right translation is multiplicative; modulus 1 everywhere gives right  *)
(* invariance; a positive multiplicative d with d(a h a^-1) = d h and        *)
(* a h a^-1 = h^-1 has d h = 1; the modulus is 1 at central elements; a      *)
(* positive multiplicative d on GL_2(r) which is 1 on the scalars is 1 on    *)
(* the elementary and the diagonal matrices; with the stable-range           *)
(* condition such a d is 1 on all of GL_2(r).                                *)
(* ------------------------------------------------------------------------- *)

let GL2_HAAR_RIGHT_INVARIANT_STABLE =
  let lemma_rmod_mul = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (a:A) (b:A).
       haar_measure G top m /\ second_countable top /\
       a IN group_carrier G /\ b IN group_carrier G
       ==> haar_modulus G top (\x. group_mul G x (group_mul G a b)) =
           haar_modulus G top (\x. group_mul G x a) *
           haar_modulus G top (\x. group_mul G x b)`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC o
      MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS) THEN
    SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [haar_measure]) THEN
      SIMP_TAC[topological_group];
      ALL_TAC] THEN
    ASSUME_TAC(MATCH_MP MEASURE_FINITE_IMP_SETS
      (ASSUME `(u:A->bool) IN measure_finite m`)) THEN
    SUBGOAL_THEN `group_mul G (a:A) b IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (\x. group_mul G x (group_mul G a b)) u =
      IMAGE (\x. group_mul G x b) (IMAGE (\x:A. group_mul G x a) u)`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN u ==> (f:A->A) x = g x) ==> IMAGE f u = IMAGE g u`) THEN
      REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[SUBSET; GROUP_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `group_mul G a b:A`] HAAR_MODULUS_RIGHT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `a:A`] HAAR_MODULUS_RIGHT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`;
                   `b:A`] HAAR_MODULUS_RIGHT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `IMAGE (\x. group_mul G x (a:A)) u` o CONJUNCT2)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_FIELD
     `!w p q s t r:real. &0 < w /\ p * w = s /\ s = t * q /\ q = r * w
                       ==> p = r * t`) THEN
    MAP_EVERY EXISTS_TAC
     [`measure_value m (u:A->bool)`;
      `measure_value m (IMAGE (\x. group_mul G x (a:A)) u)`;
      `measure_value m (IMAGE (\x. group_mul G x (group_mul G (a:A) b)) u)`]
        THEN
    ASM_SMT_TAC[]) in
  let lemma_rmod_one_rinv = prove
   (`!(G:A group) (top:A topology) (m:A measure_space).
       haar_measure G top m /\ second_countable top /\
       (!g. g IN group_carrier G
            ==> haar_modulus G top (\x. group_mul G (x:A) g) = &1)
       ==> right_invariant_measure G m`,
    REPEAT GEN_TAC THEN INTRO_TAC "haar sc one" THEN
    USE_THEN "haar" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC
      THENL
    [UNDISCH_TAC `left_invariant_measure G (m:A measure_space)` THEN
     SIMP_TAC[left_invariant_measure];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!b s. b IN group_carrier G /\ s IN measure_sets m
            ==> IMAGE (\x. group_mul G x b) s IN measure_sets m /\
                (IMAGE (\x. group_mul G x b) s IN measure_finite m <=>
                 s IN measure_finite m) /\
                measure_value m (IMAGE (\x. group_mul G x b) s) =
                haar_modulus G top (\x. group_mul G (x:A) b) *
                measure_value m s`
    (LABEL_TAC "rm") THENL
    [REPEAT STRIP_TAC THEN
     MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `b:A`]
       HAAR_MODULUS_RIGHT_MUL) THEN
     ASM_SIMP_TAC[];
     ALL_TAC] THEN
    REWRITE_TAC[right_invariant_measure] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PUSHFORWARD_MEASURE_EQ_SELF o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `group_inv G a IN group_carrier (G:A group)` ASSUME_TAC THENL
    [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{x | x IN group_carrier G /\ group_mul G x a IN t} =
      IMAGE (\x. group_mul G x (group_inv G a)) (t:A->bool)`
    SUBST1_TAC THENL
    [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN
     EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `group_mul G y a:A` THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_RID];
      DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(v:A) IN group_carrier G` ASSUME_TAC THENL
      [MP_TAC(SET_RULE `(t:A->bool) SUBSET group_carrier G /\ v IN t
                        ==> v IN group_carrier G`) THEN
       ASM_REWRITE_TAC[];
       ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL; GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                   GROUP_MUL_RID]];
     ALL_TAC] THEN
    ASM_CASES_TAC `(t:A->bool) IN measure_sets m` THENL
    [USE_THEN "rm" (MP_TAC o SPECL [`group_inv G a:A`; `t:A->bool`]) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     USE_THEN "one" (MP_TAC o SPEC `group_inv G a:A`) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
     DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC[REAL_MUL_LID] THEN ASM_SIMP_TAC[REAL_MUL_LID];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `~(IMAGE (\x. group_mul G x (group_inv G a)) t IN
        measure_sets (m:A measure_space))`
    ASSUME_TAC THENL
    [DISCH_TAC THEN UNDISCH_TAC `~((t:A->bool) IN measure_sets m)` THEN
     REWRITE_TAC[] THEN
     SUBGOAL_THEN
      `t = IMAGE (\x. group_mul G x a)
                 (IMAGE (\x. group_mul G x (group_inv G a)) (t:A->bool))`
     SUBST1_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE
       `!f s:A->bool. (!x. x IN s ==> f x = x) ==> s = IMAGE f s`) THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MP_TAC(SET_RULE `(t:A->bool) SUBSET group_carrier G /\ y IN t
                       ==> y IN group_carrier G`) THEN
      ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID];
      USE_THEN "rm" (MP_TAC o SPECL
        [`a:A`; `IMAGE (\x. group_mul G x (group_inv G a)) (t:A->bool)`]) THEN
      ASM_SIMP_TAC[]];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `~(IMAGE (\x. group_mul G x (group_inv G a)) t IN
        measure_finite (m:A measure_space)) /\
      ~((t:A->bool) IN measure_finite m)`
    STRIP_ASSUME_TAC THENL
    [MP_TAC(ISPEC `m:A measure_space` MEASURE_FINITE_SUBSET_SETS) THEN
     UNDISCH_TAC `~((t:A->bool) IN measure_sets m)` THEN
     UNDISCH_TAC `~(IMAGE (\x. group_mul G x (group_inv G a)) t IN
                    measure_sets (m:A measure_space))` THEN
     SET_TAC[];
     ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_VALUE_NOT_FINITE]) in
  let lemma_posmul = prove
   (`!(G:A group) (d:A->real).
       (!x y. x IN group_carrier G /\ y IN group_carrier G
              ==> d(group_mul G x y) = d x * d y) /\
       (!x. x IN group_carrier G ==> &0 < d x)
       ==> d(group_id G) = &1 /\
           (!a h. a IN group_carrier G /\ h IN group_carrier G
                  ==> d(group_mul G (group_mul G a h) (group_inv G a)) = d h) /\
           (!a h. a IN group_carrier G /\ h IN group_carrier G /\
                  group_mul G (group_mul G a h) (group_inv G a) =
                  group_inv G h
                  ==> d h = &1)`,
    let f1 = prove
     (`!x:real. &0 < x /\ x * x = x ==> x = &1`,
      MESON_TAC[REAL_RING `!x:real. x * x = x <=> x = &0 \/ x = &1`;
                REAL_LT_REFL])
    and f2 = prove
     (`!x:real. &0 < x /\ x * x = &1 ==> x = &1`,
      MESON_TAC[REAL_RING `!x:real. x * x = &1 <=> x = &1 \/ x = -- &1`;
                REAL_ARITH `~((&0:real) < -- &1)`]) in
    let mpa l ts = USE_THEN l (MP_TAC o SPECL ts) THEN
                   ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC]
                     in
    REPEAT GEN_TAC THEN INTRO_TAC "mul pos" THEN
    SUBGOAL_THEN `(d:A->real)(group_id G) = &1` (LABEL_TAC "id1") THENL
     [MATCH_MP_TAC f1 THEN
      USE_THEN "mul" (MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
      USE_THEN "pos" (MP_TAC o SPEC `group_id G:A`) THEN
      SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier G ==> (d:A->real) x * d(group_inv G x) = &1`
    (LABEL_TAC "inv") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "id1" (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `group_id G = group_mul G x (group_inv G x:A)` SUBST1_TAC
      THENL [ASM_SIMP_TAC[GROUP_MUL_RINV]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "mul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a h:A. a IN group_carrier G /\ h IN group_carrier G
              ==> (d:A->real)(group_mul G (group_mul G a h) (group_inv G a)) =
                  d h`
    (LABEL_TAC "conj") THENL
     [REPEAT STRIP_TAC THEN
      mpa "mul" [`group_mul G a h:A`; `group_inv G a:A`] THEN
      mpa "mul" [`a:A`; `h:A`] THEN mpa "inv" [`a:A`] THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC f2 THEN
    CONJ_TAC THENL [USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
    mpa "conj" [`a:A`; `h:A`] THEN mpa "inv" [`h:A`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING) in
  let lemma_rmod_central = prove
   (`!(G:A group) (top:A topology) (m:A measure_space) (z:A).
       haar_measure G top m /\ second_countable top /\ z IN group_carrier G /\
       (!g. g IN group_carrier G ==> group_mul G g z = group_mul G z g)
       ==> haar_modulus G top (\x. group_mul G x z) = &1`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC o
      MATCH_MP HAAR_MEASURE_OPEN_FINITE_POS) THEN
    SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [haar_measure]) THEN
      SIMP_TAC[topological_group];
      ALL_TAC] THEN
    ASSUME_TAC(MATCH_MP MEASURE_FINITE_IMP_SETS
      (ASSUME `(u:A->bool) IN measure_finite m`)) THEN
    SUBGOAL_THEN `IMAGE (\x. group_mul G x z) u = left_coset G (z:A) u`
    ASSUME_TAC THENL
     [REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      MATCH_MP_TAC(SET_RULE
       `(!x:A. x IN u ==> (f:A->A) x = g x) ==> IMAGE f u = IMAGE g u`) THEN
      REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `z:A`; `u:A->bool`]
      LEFT_INVARIANT_MEASURE_TRANSLATE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m:A measure_space`; `z:A`]
      HAAR_MODULUS_RIGHT_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A->bool` o CONJUNCT2) THEN ASM_REWRITE_TAC[]
      THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN
    EXISTS_TAC `measure_value m (u:A->bool)` THEN ASM_REAL_ARITH_TAC) in
  let lemma_gl2_elem = prove
   (`!(r:A ring) (d:A^2^2->real).
       (!g h. g IN group_carrier(general_linear_group r) /\
              h IN group_carrier(general_linear_group r)
              ==> d(ring_matrix_mul r g h) = d g * d h) /\
       (!g. g IN group_carrier(general_linear_group r) ==> &0 < d g) /\
       (!u. ring_unit r u ==> d(ring_mat2 u (ring_0 r) (ring_0 r) u) = &1)
       ==> (!x. x IN ring_carrier r
                ==> d(ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r)) = &1 /\
                    d(ring_mat2 (ring_1 r) (ring_0 r) x (ring_1 r)) = &1) /\
           (!u e. ring_unit r u /\ ring_unit r e
                  ==> d(ring_mat2 u (ring_0 r) (ring_0 r) e) = &1)`,
    let f3 = prove
     (`!p q s t:real. &0 < p ==> &0 < t ==> &1 = p * q ==> s = q * t ==>
                      s = t * p ==> p = &1`,
      REPEAT STRIP_TAC THEN SUBGOAL_THEN `q:real = p` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN EXISTS_TAC `t:real` THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[REAL_MUL_SYM]];
        ASM_MESON_TAC[REAL_RING `!x:real. &1 = x * x <=> x = &1 \/ x = -- &1`;
                      REAL_ARITH `~((&0:real) < -- &1)`]]) in
    let gl_tac = ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
      RING_NEG; RING_MUL; RING_SUB; RING_UNIT_IN_CARRIER; RING_MUL_LZERO;
      RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID; RING_SUB_RZERO;
      RING_SUB_LZERO; RING_UNIT_1; RING_UNIT_NEG; RING_UNIT_MUL] in
    let mpg l ts = USE_THEN l (MP_TAC o SPECL ts) THEN
                   ANTS_TAC THENL [gl_tac; ALL_TAC] in
    let fin_tac =
      REPEAT CONJ_TAC THEN TRY gl_tac THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_NEG;
                   RING_UNIT_IN_CARRIER; RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN RING_TAC in
    REPEAT GEN_TAC THEN INTRO_TAC "mul pos scal" THEN
    SUBGOAL_THEN
     `(d:A^2^2->real)(ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 r)) =
      &1` (LABEL_TAC "one") THENL
     [MP_TAC(ISPECL [`general_linear_group(r:A ring):(A^2^2)group`; `d:A^2^2
       ->real`]
        lemma_posmul) THEN
      REWRITE_TAC[el 1 (CONJUNCTS GENERAL_LINEAR_GROUP);
                  el 3 (CONJUNCTS GENERAL_LINEAR_GROUP); RING_MATRIX_1_MAT2]
                    THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a h h' z.
        a IN group_carrier(general_linear_group r) /\
        h IN group_carrier(general_linear_group r) /\
        h' IN group_carrier(general_linear_group r) /\
        ring_matrix_mul r a h = ring_matrix_mul r h' a /\
        ring_matrix_mul r h h' = z /\ (d:A^2^2->real) z = &1
        ==> d h = &1` (LABEL_TAC "key") THENL
     [REPEAT STRIP_TAC THEN
      mpg "mul" [`a:A^2^2`; `h:A^2^2`] THEN mpg "mul" [`h':A^2^2`; `a:A^2^2`]
        THEN
      mpg "mul" [`h:A^2^2`; `h':A^2^2`] THEN
      mpg "pos" [`a:A^2^2`] THEN mpg "pos" [`h:A^2^2`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC f3;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THEN
      USE_THEN "key" MATCH_MP_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_neg r (ring_1 r)):
           A^2^2`;
          `ring_mat2 (ring_1 r) (ring_neg r x) (ring_0 r) (ring_1 (r:A ring))`;
          `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 (r:A ring))`];
        MAP_EVERY EXISTS_TAC
         [`ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_neg r (ring_1 r)):
           A^2^2`;
          `ring_mat2 (ring_1 r) (ring_0 r) (ring_neg r x) (ring_1 (r:A ring))`;
          `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (ring_1 (r:A ring))`]]
            THEN
      ASM_REWRITE_TAC[] THEN fin_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u. ring_unit r u
          ==> (d:A^2^2->real)(ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r)) = &1
            /\
              d(ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) u) = &1`
    (LABEL_TAC "d1") THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      CONJ_TAC THEN USE_THEN "key" MATCH_MP_TAC THENL
       [MAP_EVERY EXISTS_TAC
         [`ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`;
          `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (u:A)`;
          `ring_mat2 u (ring_0 r) (ring_0 r) (u:A)`];
        MAP_EVERY EXISTS_TAC
         [`ring_mat2 (ring_0 r) (ring_1 r) (ring_1 r) (ring_0 r):A^2^2`;
          `ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`;
          `ring_mat2 (u:A) (ring_0 r) (ring_0 r) u`]] THEN
      ASM_SIMP_TAC[] THEN fin_tac;
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (e:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mat2 u (ring_0 r) (ring_0 r) e =
      ring_matrix_mul r (ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r))
                        (ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (e:A))`
    SUBST1_TAC THENL [fin_tac; ALL_TAC] THEN
    mpg "mul" [`ring_mat2 u (ring_0 r) (ring_0 r) (ring_1 r):A^2^2`;
               `ring_mat2 (ring_1 r) (ring_0 r) (ring_0 r) (e:A)`] THEN
    ASM_SIMP_TAC[REAL_MUL_LID]) in
  let lemma_gl2_char = prove
   (`!(r:A ring) (d:A^2^2->real).
       (!a b c e. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ e IN ring_carrier r /\
                  ring_unit r (ring_sub r (ring_mul r a e) (ring_mul r b c))
                  ==> ?x. x IN ring_carrier r /\
                          ring_unit r (ring_add r a (ring_mul r x c))) /\
       (!g h. g IN group_carrier(general_linear_group r) /\
              h IN group_carrier(general_linear_group r)
              ==> d(ring_matrix_mul r g h) = d g * d h) /\
       (!g. g IN group_carrier(general_linear_group r) ==> &0 < d g) /\
       (!u. ring_unit r u ==> d(ring_mat2 u (ring_0 r) (ring_0 r) u) = &1)
       ==> !g. g IN group_carrier(general_linear_group r) ==> d g = &1`,
    let gl_tac = ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_0; RING_1;
      RING_NEG; RING_MUL; RING_SUB; RING_ADD; RING_INV; RING_UNIT_IN_CARRIER;
      RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL_LID; RING_MUL_RID;
      RING_SUB_RZERO; RING_SUB_LZERO; RING_UNIT_1; RING_UNIT_NEG; RING_UNIT_MUL;
      RING_UNIT_INV] in
    let mpg l ts = USE_THEN l (MP_TAC o SPECL ts) THEN
                   ANTS_TAC THENL [gl_tac; ALL_TAC] in
    let carr_tac = REPEAT CONJ_TAC THEN
      REPEAT((MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_MUL ORELSE
              MATCH_MP_TAC RING_SUB) THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[RING_0; RING_1] THEN NO_TAC in
    let mm_step = W(fun (asl,w) ->
      (fun th -> SUBGOAL_THEN (lhand(concl th)) (fun c -> REWRITE_TAC[MP th c])
                 THENL [carr_tac; ALL_TAC])
      (IMP_REWR_CONV RING_MATRIX_MUL_MAT2
        (find_term (can (IMP_REWR_CONV RING_MATRIX_MUL_MAT2)) w))) in
    let mat_tac =
      REPEAT mm_step THEN REWRITE_TAC[RING_MAT2_EQ] THEN
      REPEAT CONJ_TAC THEN RING_TAC in
    REPEAT GEN_TAC THEN INTRO_TAC "stab mul pos scal" THEN
    MP_TAC(ISPECL [`r:A ring`; `d:A^2^2->real`] lemma_gl2_elem) THEN
    ASM_REWRITE_TAC[] THEN INTRO_TAC "ul dg" THEN
    SUBGOAL_THEN
     `!a b c e. a IN ring_carrier r /\ b IN ring_carrier r /\
                c IN ring_carrier r /\ e IN ring_carrier r /\ ring_unit r a /\
                ring_unit r (ring_sub r (ring_mul r a e) (ring_mul r b c))
                ==> (d:A^2^2->real)(ring_mat2 a b c e) = &1`
    (LABEL_TAC "ldu") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul r (ring_inv r a) a = ring_1 (r:A ring)` ASSUME_TAC
      THENL [ASM_MESON_TAC[RING_MUL_LINV]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_inv r a IN ring_carrier (r:A ring)` ASSUME_TAC
      THENL [ASM_MESON_TAC[RING_INV]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_mul r a e) (ring_mul r b c) IN ring_carrier (r:A ring)
         /\
        ring_mul r c (ring_inv r a) IN ring_carrier r /\
        ring_mul r (ring_inv r a) b IN ring_carrier r /\
        ring_mul r (ring_inv r a) (ring_sub r (ring_mul r a e) (ring_mul r b c))
          IN ring_carrier r /\
        ring_unit r (ring_mul r (ring_inv r a) (ring_sub r (ring_mul r a e)
          (ring_mul r b c))) /\
        ring_mul r a (ring_mul r (ring_inv r a) (ring_sub r (ring_mul r a e)
          (ring_mul r b c))) = (ring_sub r (ring_mul r a e) (ring_mul r b c))`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [carr_tac; carr_tac; carr_tac; carr_tac;
          ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV]; RING_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mat2 a b c e =
        ring_matrix_mul r
         (ring_mat2 (ring_1 r) (ring_0 r) (ring_mul r c (ring_inv r a))
                    (ring_1 r))
         (ring_matrix_mul r
           (ring_mat2 a (ring_0 r) (ring_0 r) (ring_mul r (ring_inv r a)
             (ring_sub r (ring_mul r a e) (ring_mul r b c))))
           (ring_mat2 (ring_1 r) (ring_mul r (ring_inv r a) b) (ring_0 r)
                      (ring_1 (r:A ring))))`
      SUBST1_TAC THENL [mat_tac; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mat2 (ring_1 r) (ring_0 r) (ring_mul r c (ring_inv r a)) (ring_1 r)
          IN group_carrier(general_linear_group (r:A ring)) /\
        ring_mat2 a (ring_0 r) (ring_0 r) (ring_mul r (ring_inv r a) (ring_sub r
          (ring_mul r a e) (ring_mul r b c)))
          IN group_carrier(general_linear_group r) /\
        ring_mat2 (ring_1 r) (ring_mul r (ring_inv r a) b) (ring_0 r) (ring_1 r)
          IN group_carrier(general_linear_group r)`
      STRIP_ASSUME_TAC THENL [gl_tac; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_matrix_mul r
          (ring_mat2 a (ring_0 r) (ring_0 r) (ring_mul r (ring_inv r a)
            (ring_sub r (ring_mul r a e) (ring_mul r b c))))
          (ring_mat2 (ring_1 r) (ring_mul r (ring_inv r a) b) (ring_0 r)
                     (ring_1 r))
        IN group_carrier(general_linear_group (r:A ring))`
      ASSUME_TAC THENL
       [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
        MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_LID; REAL_MUL_RID];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`; `e:A`] THEN STRIP_TAC THEN
    REMOVE_THEN "stab" (MP_TAC o SPECL [`a:A`; `b:A`; `c:A`; `e:A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
    mpg "mul" [`ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 (r:A ring))`;
               `ring_mat2 a b c (e:A)`] THEN
    SUBGOAL_THEN
     `ring_matrix_mul r (ring_mat2 (ring_1 r) x (ring_0 r) (ring_1 r))
                        (ring_mat2 a b c e) =
      ring_mat2 (ring_add r a (ring_mul r x c)) (ring_add r b (ring_mul r x e))
                c (e:A)`
    SUBST1_TAC THENL [mat_tac; ALL_TAC] THEN
    SUBGOAL_THEN
     `(d:A^2^2->real)(ring_mat2 (ring_add r a (ring_mul r x c))
                       (ring_add r b (ring_mul r x e)) c e) = &1`
    SUBST1_TAC THENL
     [USE_THEN "ldu" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_mul r (ring_add r a (ring_mul r x c)) e)
                   (ring_mul r (ring_add r b (ring_mul r x e)) c) =
        ring_sub r (ring_mul r a e) (ring_mul r b (c:A))`
      (fun th -> ASM_REWRITE_TAC[th]) THEN RING_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_LID] THEN REAL_ARITH_TAC) in
  prove
   (`!(r:A ring) (top:(A^2^2)topology) (m:(A^2^2)measure_space).
       haar_measure (general_linear_group r) top m /\ second_countable top /\
       (!a b c e. a IN ring_carrier r /\ b IN ring_carrier r /\
                  c IN ring_carrier r /\ e IN ring_carrier r /\
                  ring_unit r (ring_sub r (ring_mul r a e) (ring_mul r b c))
                  ==> ?x. x IN ring_carrier r /\
                          ring_unit r (ring_add r a (ring_mul r x c)))
       ==> right_invariant_measure (general_linear_group r) m`,
    let th3 = el 3 (CONJUNCTS GENERAL_LINEAR_GROUP) in
    REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma_rmod_one_rinv THEN
    EXISTS_TAC `top:(A^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`;
      `\g:A^2^2. haar_modulus (general_linear_group (r:A ring)) top
                  (\x. group_mul (general_linear_group r) x g)`]
     lemma_gl2_char) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`g:A^2^2`; `h:A^2^2`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^2^2)group`;
                     `top:(A^2^2)topology`; `m:(A^2^2)measure_space`;
                     `g:A^2^2`; `h:A^2^2`] lemma_rmod_mul) THEN
      ASM_REWRITE_TAC[th3] THEN DISCH_THEN ACCEPT_TAC;
      X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^2^2)group`;
                     `top:(A^2^2)topology`; `m:(A^2^2)measure_space`;
                     `g:A^2^2`] HAAR_MODULUS_RIGHT_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
      MP_TAC(ISPECL [`general_linear_group (r:A ring):(A^2^2)group`;
                     `top:(A^2^2)topology`; `m:(A^2^2)measure_space`;
                     `ring_mat2 u (ring_0 r) (ring_0 r) (u:A)`]
                    lemma_rmod_central) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
        ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_SUB_RZERO; RING_MUL;
                     RING_UNIT_MUL];
        REWRITE_TAC[th3] THEN GEN_REWRITE_TAC I [FORALL_RING_MAT2] THEN
        REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_MAT2_EQ] THEN
        REPEAT CONJ_TAC THEN RING_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The case of a field (see the header). The stable-range condition over a   *)
(* field is a local lemma of the proof.                                      *)
(* ------------------------------------------------------------------------- *)

let FIELD_GL2_HAAR_RIGHT_INV_INVARIANT = prove
 (`!(k:A ring) (top:(A^2^2)topology) (m:(A^2^2)measure_space).
     field k /\ haar_measure (general_linear_group k) top m /\
     second_countable top
     ==> right_invariant_measure (general_linear_group k) m /\
         pushforward_measure (group_inv (general_linear_group k))
                             (group_carrier (general_linear_group k)) m = m`,
  let stab = prove
   (`!(k:A ring). field k
       ==> !a b c e. a IN ring_carrier k /\ b IN ring_carrier k /\
                     c IN ring_carrier k /\ e IN ring_carrier k /\
                     ring_unit k (ring_sub k (ring_mul k a e) (ring_mul k b c))
                     ==> ?x. x IN ring_carrier k /\
                             ring_unit k (ring_add k a (ring_mul k x c))`,
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `a = ring_0 (k:A ring)` THENL
     [EXISTS_TAC `ring_1 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_1; RING_MUL_LID; RING_ADD_LZERO; FIELD_UNIT] THEN
      DISCH_TAC THEN UNDISCH_TAC
       `ring_unit k (ring_sub k (ring_mul k a e) (ring_mul k b (c:A)))` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_REFL; RING_0;
                   FIELD_UNIT];
      EXISTS_TAC `ring_0 (k:A ring)` THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_LZERO; RING_ADD_RZERO; FIELD_UNIT]]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `right_invariant_measure (general_linear_group (k:A ring))
                            (m:(A^2^2)measure_space)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GL2_HAAR_RIGHT_INVARIANT_STABLE THEN
    EXISTS_TAC `top:(A^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC stab THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_INV THEN
    EXISTS_TAC `top:(A^2^2)topology` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helper (top-level: used by INFINITE_ADELE_GL2_HAAR_RIGHT_INVARIANT and by *)
(* ADELE_GL2_HAAR_RIGHT_INVARIANT): the stable-range condition over the      *)
(* infinite adele ring of a number field, with x(s) = 1 if a(s) = 0, else    *)
(* x(s) = 0.                                                                 *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_RING_GL2_STABLE_RANGE = prove
 (`!(k:A ring) a b c e.
     a IN ring_carrier(infinite_adele_ring k) /\
     b IN ring_carrier(infinite_adele_ring k) /\
     c IN ring_carrier(infinite_adele_ring k) /\
     e IN ring_carrier(infinite_adele_ring k) /\
     ring_unit (infinite_adele_ring k)
      (ring_sub (infinite_adele_ring k) (ring_mul (infinite_adele_ring k) a e)
                (ring_mul (infinite_adele_ring k) b c))
     ==> ?x. x IN ring_carrier(infinite_adele_ring k) /\
             ring_unit (infinite_adele_ring k)
              (ring_add (infinite_adele_ring k) a
                        (ring_mul (infinite_adele_ring k) x c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_UNIT_INFINITE_ADELE] THEN
  STRIP_TAC THEN
  EXISTS_TAC `RESTRICTION (complex_embeddings k)
               (\s. if (a:(A->complex)->complex) s = Cx(&0) then Cx(&1)
                    else Cx(&0))` THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `(a:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
    REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product;
                IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    STRIP_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ; CNJ_EQ_0] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX];
    DISCH_TAC THEN ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    X_GEN_TAC `s:A->complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:A->complex`) THEN
    ASM_REWRITE_TAC[INFINITE_ADELE_RING_SUB; INFINITE_ADELE_RING] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The case of the infinite adele ring (see the header).                     *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_GL2_HAAR_RIGHT_INVARIANT = prove
 (`!(k:A ring) (m:(((A->complex)->complex)^2^2)measure_space).
     number_field k /\
     haar_measure (general_linear_group (infinite_adele_ring k))
      (general_linear_topology (infinite_adele_ring k)
                               (infinite_adele_topology k)) m
     ==> right_invariant_measure (general_linear_group (infinite_adele_ring k))
                                 m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC GL2_HAAR_RIGHT_INVARIANT_STABLE THEN
  EXISTS_TAC
   `general_linear_topology (infinite_adele_ring k)
     (infinite_adele_topology k):(((A->complex)->complex)^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_TOPOLOGY;
                 TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
                 SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY];
    MAP_EVERY X_GEN_TAC
     [`a:(A->complex)->complex`; `b:(A->complex)->complex`;
      `c:(A->complex)->complex`; `e:(A->complex)->complex`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `a:(A->complex)->complex`;
                   `b:(A->complex)->complex`; `c:(A->complex)->complex`;
                   `e:(A->complex)->complex`]
                     INFINITE_ADELE_RING_GL2_STABLE_RANGE) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The adele ring of a number field. Local lemmas, in proof order: in a      *)
(* local ring, a nonunit a with a e - b c a unit has a + c a unit; the       *)
(* completed integers at a nonzero prime of a Dedekind domain are a local    *)
(* ring; the componentwise choice of x over a field with a local subring;    *)
(* the fraction ring of the completion is a field; finite adele operations   *)
(* are componentwise; the choice at one place; the stable-range condition    *)
(* for the finite adeles and for the adeles.                                 *)
(* ------------------------------------------------------------------------- *)

let ADELE_GL2_HAAR_RIGHT_INVARIANT =
  let lemma_loc2 = prove
   (`!(s:B ring) (a:B) (b:B) (c:B) (e:B).
       local_ring s /\ a IN ring_carrier s /\ b IN ring_carrier s /\
       c IN ring_carrier s /\ e IN ring_carrier s /\
       ring_unit s (ring_sub s (ring_mul s a e) (ring_mul s b c)) /\
       ~ring_unit s a
       ==> ring_unit s (ring_add s a c)`,
    REWRITE_TAC[LOCAL_RING_IDEAL_NONUNITS] THEN REPEAT STRIP_TAC THEN
    ABBREV_TAC `J = {x:B | x IN ring_carrier s /\ ~ring_unit s x}` THEN
    SUBGOAL_THEN `!x:B. x IN J <=> x IN ring_carrier s /\ ~ring_unit s x`
    ASSUME_TAC THENL
     [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `ring_mul s a e:B`;
                   `ring_mul s b c:B`] IN_RING_IDEAL_SUB) THEN
    MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `a:B`; `e:B`]
                  IN_RING_IDEAL_RMUL) THEN
    MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `b:B`; `c:B`]
                  IN_RING_IDEAL_LMUL) THEN
    MP_TAC(ISPECL [`s:B ring`; `J:B->bool`; `ring_add s a c:B`; `a:B`]
                  IN_RING_IDEAL_SUB) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_RULE
     `!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                ==> ring_sub r (ring_add r x y) x = y`] THEN
    MESON_TAC[]) in
  let lemma_olocal = prove
   (`!(r:A ring) (P:A->bool).
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
       ==> local_ring
            (subring_generated (fraction_ring(adic_completion_ring r P))
              (IMAGE (ring_fractionate (adic_completion_ring r P)
                       {a | ring_regular (adic_completion_ring r P) a})
                     (ring_carrier(adic_completion_ring r P))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ring_fractionate (adic_completion_ring (r:A ring) (P:A->bool))
        {a | ring_regular (adic_completion_ring r P) a}`;
      `adic_completion_ring (r:A ring) (P:A->bool)`;
      `fraction_ring(adic_completion_ring (r:A ring) (P:A->bool))`]
     RING_ISOMORPHISM_ONTO_IMAGE) THEN
    REWRITE_TAC[RING_MONOMORPHISM_FRACTIONATE; ring_image] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[isomorphic_ring]
     `ring_isomorphism(r,s) (f:X->Y) ==> r isomorphic_ring s`)) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP ISOMORPHIC_RING_LOCALITY
        th)]) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] LOCAL_ADIC_COMPLETION_RING) THEN
    ASM_SIMP_TAC[DEDEKIND_IMP_NOETHERIAN;
        DEDEKIND_NONZERO_PRIME_IMP_MAXIMAL]) in
  let lemma_comp = prove
   (`!(k:B ring) (t:B->bool) (a:B) (b:B) (c:B) (e:B) (y:B).
       field k /\ t subring_of k /\ local_ring (subring_generated k t) /\
       a IN ring_carrier k /\ b IN ring_carrier k /\
       c IN ring_carrier k /\ e IN ring_carrier k /\
       ~(ring_sub k (ring_mul k a e) (ring_mul k b c) = ring_0 k) /\
       y = (if ring_unit (subring_generated k t) a then ring_0 k
            else if ring_add k a c = ring_0 k then ring_0 k else ring_1 k)
       ==> y IN t /\
           ~(ring_add k a (ring_mul k y c) = ring_0 k) /\
           (a IN t /\ b IN t /\ c IN t /\ e IN t /\
            ring_unit (subring_generated k t)
             (ring_sub k (ring_mul k a e) (ring_mul k b c))
            ==> ring_unit (subring_generated k t)
                 (ring_add k a (ring_mul k y c)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `~ring_unit (subring_generated k t) (ring_0 k:B)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `subring_generated k (t:B->bool)` RING_UNIT_0) THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN
      ASM_SIMP_TAC[LOCAL_IMP_NONTRIVIAL_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `a IN t /\ b IN t /\ c IN t /\ e IN t /\
      ring_unit (subring_generated k t)
       (ring_sub k (ring_mul k a e) (ring_mul k b c)) /\
      ~ring_unit (subring_generated k t) a
      ==> ring_unit (subring_generated k t) (ring_add k a c:B)`
    ASSUME_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`subring_generated k (t:B->bool)`; `a:B`; `b:B`; `c:B`;
                     `e:B`] lemma_loc2) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[ring_sub; SUBRING_GENERATED] THEN
      ASM_REWRITE_TAC[GSYM ring_sub];
      ALL_TAC] THEN
    ASM_CASES_TAC `ring_unit (subring_generated k t) (a:B)` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; IN_SUBRING_0] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; IN_SUBRING_0] THEN
      CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `ring_add k (ring_0 k) c:B = ring_0 k` THEN
        ASM_SIMP_TAC[RING_ADD_LZERO] THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC
         `~(ring_sub k (ring_mul k (ring_0 k) e) (ring_mul k b (ring_0 k)) =
            ring_0 k:B)` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_SUB_REFL; RING_0];
        ASM_MESON_TAC[]];
      ASM_SIMP_TAC[RING_MUL_LID; IN_SUBRING_1] THEN ASM_MESON_TAC[]]) in
  let lemma_kfield = prove
   (`!(r:A ring) (P:A->bool).
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
       ==> field(fraction_ring(adic_completion_ring r P))`,
    REWRITE_TAC[FRACTION_FIELD] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] DEDEKIND_ADIC_COMPLETION) THEN
    ASM_REWRITE_TAC[DVR] THEN MESON_TAC[PID_IMP_INTEGRAL_DOMAIN]) in
  let lemma_fev = prove
   (`!(r:A ring) x y (P:A->bool).
       prime_ideal r P /\ ~(P = {ring_0 r})
       ==> ring_add (finite_adele_ring r) x y P =
           ring_add (fraction_ring(adic_completion_ring r P)) (x P) (y P) /\
           ring_mul (finite_adele_ring r) x y P =
           ring_mul (fraction_ring(adic_completion_ring r P)) (x P) (y P) /\
           ring_sub (finite_adele_ring r) x y P =
           ring_sub (fraction_ring(adic_completion_ring r P)) (x P) (y P)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[FINITE_ADELE_RING; ring_sub; RESTRICTION; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[]) in
  let lemma_pex = prove
   (`!(r:A ring) (P:A->bool) a b c e.
       dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
       a IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       b IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       c IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       e IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
       ring_unit (fraction_ring(adic_completion_ring r P))
        (ring_sub (fraction_ring(adic_completion_ring r P))
          (ring_mul (fraction_ring(adic_completion_ring r P)) a e)
          (ring_mul (fraction_ring(adic_completion_ring r P)) b c))
       ==> ?y. y IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {u | ring_regular (adic_completion_ring r P) u})
                          (ring_carrier(adic_completion_ring r P)) /\
               y IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
               ~(ring_add (fraction_ring(adic_completion_ring r P)) a
                  (ring_mul (fraction_ring(adic_completion_ring r P)) y c) =
                 ring_0 (fraction_ring(adic_completion_ring r P))) /\
               (a IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {u | ring_regular (adic_completion_ring r P) u})
                          (ring_carrier(adic_completion_ring r P)) /\
                b IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {u | ring_regular (adic_completion_ring r P) u})
                          (ring_carrier(adic_completion_ring r P)) /\
                c IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {u | ring_regular (adic_completion_ring r P) u})
                          (ring_carrier(adic_completion_ring r P)) /\
                e IN IMAGE (ring_fractionate (adic_completion_ring r P)
                            {u | ring_regular (adic_completion_ring r P) u})
                          (ring_carrier(adic_completion_ring r P)) /\
                ring_unit
                 (subring_generated (fraction_ring(adic_completion_ring r P))
                  (IMAGE (ring_fractionate (adic_completion_ring r P)
                           {u | ring_regular (adic_completion_ring r P) u})
                         (ring_carrier(adic_completion_ring r P))))
                 (ring_sub (fraction_ring(adic_completion_ring r P))
                   (ring_mul (fraction_ring(adic_completion_ring r P)) a e)
                   (ring_mul (fraction_ring(adic_completion_ring r P)) b c))
                ==> ring_unit
                     (subring_generated (fraction_ring(adic_completion_ring r
                         P))
                      (IMAGE (ring_fractionate (adic_completion_ring r P)
                               {u | ring_regular (adic_completion_ring r P) u})
                             (ring_carrier(adic_completion_ring r P))))
                     (ring_add (fraction_ring(adic_completion_ring r P)) a
                       (ring_mul (fraction_ring(adic_completion_ring r P))
                          y c)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (r:A ring) (P:A->bool))`;
      `IMAGE (ring_fractionate (adic_completion_ring (r:A ring) (P:A->bool))
               {u | ring_regular (adic_completion_ring r P) u})
             (ring_carrier(adic_completion_ring r P))`;
      `a:(num->A->bool)#(num->A->bool)->bool`;
      `b:(num->A->bool)#(num->A->bool)->bool`;
      `c:(num->A->bool)#(num->A->bool)->bool`;
      `e:(num->A->bool)#(num->A->bool)->bool`] lemma_comp) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] SUBRING_ADIC_COMPLETION_INTEGERS)
        THEN
    ASM_SIMP_TAC[lemma_kfield; lemma_olocal] THEN
    UNDISCH_TAC
     `ring_unit (fraction_ring(adic_completion_ring r P))
       (ring_sub (fraction_ring(adic_completion_ring r P))
         (ring_mul (fraction_ring(adic_completion_ring (r:A ring) P)) a e)
         (ring_mul (fraction_ring(adic_completion_ring r P)) b c))` THEN
    ASM_SIMP_TAC[FIELD_UNIT; lemma_kfield] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `if ring_unit (subring_generated
          (fraction_ring(adic_completion_ring (r:A ring) (P:A->bool)))
          (IMAGE (ring_fractionate (adic_completion_ring r P)
                   {u | ring_regular (adic_completion_ring r P) u})
                 (ring_carrier(adic_completion_ring r P)))) a
      then ring_0 (fraction_ring(adic_completion_ring r P))
      else if ring_add (fraction_ring(adic_completion_ring r P)) a c =
              ring_0 (fraction_ring(adic_completion_ring r P))
           then ring_0 (fraction_ring(adic_completion_ring r P))
           else ring_1 (fraction_ring(adic_completion_ring r P))`) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(lhand(concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subring_of; SUBSET]) in
  let lemma_stab_fin = prove
   (`!(r:A ring) a b c e.
       dedekind_domain r /\
       a IN ring_carrier(finite_adele_ring r) /\
       b IN ring_carrier(finite_adele_ring r) /\
       c IN ring_carrier(finite_adele_ring r) /\
       e IN ring_carrier(finite_adele_ring r) /\
       ring_unit (finite_adele_ring r)
        (ring_sub (finite_adele_ring r) (ring_mul (finite_adele_ring r) a e)
                  (ring_mul (finite_adele_ring r) b c))
       ==> ?x. x IN ring_carrier(finite_adele_ring r) /\
               ring_unit (finite_adele_ring r)
                (ring_add (finite_adele_ring r) a
                          (ring_mul (finite_adele_ring r) x c))`,
    (REPEAT STRIP_TAC) THEN
    (SUBGOAL_THEN
     `!z P. z IN ring_carrier(finite_adele_ring (r:A ring)) /\
            prime_ideal r P /\ ~(P = {ring_0 r})
            ==> z P IN ring_carrier(fraction_ring(adic_completion_ring r P))`
    ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
      SMT_TAC[];
      ALL_TAC]) THEN
    (FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RING_UNIT_FINITE_ADELE_RING])
        THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN STRIP_TAC) THEN
    (RULE_ASSUM_TAC(SIMP_RULE[lemma_fev])) THEN
    (MP_TAC(GEN `P:A->bool` (ISPECL
     [`r:A ring`; `P:A->bool`;
      `(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
      `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
      `(c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`;
      `(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P`] lemma_pex)) THEN
    REWRITE_TAC[IMP_CONJ] THEN ASM_SIMP_TAC[]) THEN
    (DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC
        `y:(A->bool)->(num->A->bool)#(num->A->bool)->bool`)) THEN
    (EXISTS_TAC `RESTRICTION {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}
                  (y:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`) THEN
    (REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; FINITE_ADELE_RING;
                IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RESTRICTION_IN_EXTENSIONAL;
                RESTRICTION]) THEN
    (REPEAT CONJ_TAC) THENL
    [(REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);
     (ASM_SIMP_TAC[]);
     (MATCH_MP_TAC(MESON[FINITE_EMPTY] `(s:(A->bool)->bool) = {} ==> FINITE
         s`) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_SMT_TAC[]);
     (REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);
     (REPEAT STRIP_TAC THEN ASM_SIMP_TAC[FIELD_UNIT; lemma_kfield; RING_ADD;
         RING_MUL]);
     ((MAP_EVERY (fun t -> MP_TAC(REWRITE_RULE[FINITE_ADELE_RING; IN_ELIM_THM]
                                (ASSUME t)))
     [`(a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`;
      `(b:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`;
      `(c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`;
      `(e:(A->bool)->(num->A->bool)#(num->A->bool)->bool) IN
       ring_carrier(finite_adele_ring r)`] THEN
    REPEAT STRIP_TAC) THEN
    (fun (asl,w) ->
     let fins = filter (fun th -> try fst(dest_const(rator(concl th))) =
         "FINITE"
                                  with Failure _ -> false) (map snd asl) in
     let u = end_itlist
       (mk_binop
           `(UNION):((A->bool)->bool)->((A->bool)->bool)->((A->bool)->bool)`)
       (map (rand o concl) fins) in
     (MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC u THEN CONJ_TAC THENL
       [REWRITE_TAC[FINITE_UNION] THEN ASM_REWRITE_TAC[]; ALL_TAC]) (asl,w))
           THEN
    (REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `P:A->bool` THEN
    ASM_CASES_TAC `prime_ideal r (P:A->bool) /\ ~(P = {ring_0 r})` THEN
    ASM_REWRITE_TAC[] THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_SIMP_TAC[lemma_fev] THEN
    ASM_SMT_TAC[]))]) in
  let lemma_stab_adele = prove
   (`!(k:A ring) a b c e.
       number_field k /\
       a IN ring_carrier(adele_ring k) /\ b IN ring_carrier(adele_ring k) /\
       c IN ring_carrier(adele_ring k) /\ e IN ring_carrier(adele_ring k) /\
       ring_unit (adele_ring k)
        (ring_sub (adele_ring k) (ring_mul (adele_ring k) a e)
                  (ring_mul (adele_ring k) b c))
       ==> ?x. x IN ring_carrier(adele_ring k) /\
               ring_unit (adele_ring k)
                (ring_add (adele_ring k) a (ring_mul (adele_ring k) x c))`,
    REWRITE_TAC[adele_ring; FORALL_PAIR_THM; EXISTS_PAIR_THM; ring_sub;
                PROD_RING; IN_CROSS; RING_UNIT_PROD_RING] THEN
    REWRITE_TAC[GSYM ring_sub] THEN
    SMT_TAC[INFINITE_ADELE_RING_GL2_STABLE_RANGE; lemma_stab_fin;
              DEDEKIND_RING_OF_INTEGERS]) in
  prove
   (`!(k:A ring)
      (m:((((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)
         measure_space).
       number_field k /\
       haar_measure (general_linear_group (adele_ring k))
        (general_linear_topology (adele_ring k) (adele_topology k)) m
       ==> right_invariant_measure (general_linear_group (adele_ring k)) m`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GL2_HAAR_RIGHT_INVARIANT_STABLE THEN
    FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_GENERAL_LINEAR_ADELE_TOPOLOGY] THEN
    ASM_SMT_TAC[lemma_stab_adele]);;
