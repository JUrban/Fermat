(* ------------------------------------------------------------------------- *)
(* Base change of completions: norms from K_vv (x)_K_v L_w. For a cyclic     *)
(* extension l/k of prime degree n with one prime w above v, unramified, and *)
(* k'/k quadratic with one prime vv above v, an element x of K_vv whose norm *)
(* to K_v has valuation divisible by n is the product of the conjugates of a *)
(* unit e of K_vv (x)_K_v L_w under 1 (x) theta. Copies:                     *)
(* ITER_PRIME_PERIOD_FIXED, ITER_RING_HOMOMORPHISM and                       *)
(* SING_FIBRE_ADIC_COMPLETION_FREE_BASIS (local lets of                      *)
(* FLT/basechangetensor.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

needs "Multivariate/measure.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/complexes.ml";;
needs "Algebra/completelocal.ml";;
needs "ANT/different.ml";;
needs "FLT/semilocal_ideles.ml";;
needs "FLT/localbasechange.ml";;
needs "FLT/basechangeresidue.ml";;
needs "FLT/basechangetensor.ml";;
needs "FLT/dvrpoints.ml";;
needs "FLT/heckereduced.ml";;
needs "FLT/tatelocal_normcond.ml";;

let basechangenorm_saved_interface = !the_interface;;
prioritize_num();;

(* Iterates: a prime period fixes; iterates of ring homomorphisms. *)
let ITER_PRIME_PERIOD_FIXED = prove
 (`!(s:B->B) x i n.
     prime n /\ 0 < i /\ i < n /\ ITER n s x = x /\ ITER i s x = x
     ==> s x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m p y. ITER (m + p) (s:B->B) y = ITER m s (ITER p s y)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; ITER]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. ITER p (s:B->B) x = x ==> !k. ITER (k * p) s x = x`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ITER] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p k. ITER p (s:B->B) x = x ==> ITER (1 + k * p) s x = s x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[num_CONV `1:num`;
       ITER];
    ALL_TAC] THEN
  MP_TAC(SPECL [`i:num`; `n:num`] BEZOUT_ADD) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `u:num`
    (X_CHOOSE_THEN `w:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))))
        THEN
  SUBGOAL_THEN `(d:num) = 1` SUBST_ALL_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `d:num` o CONJUNCT2 o
      GEN_REWRITE_RULE I [prime]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
      SUBST_ALL_TAC) THEN
    UNDISCH_TAC `(n:num) divides i` THEN DISCH_THEN(MP_TAC o MATCH_MP
        DIVIDES_LE)
        THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
   [SUBGOAL_THEN `ITER (u * i) (s:B->B) x = ITER (1 + w * n) s x` MP_TAC THENL
     [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(i:num) * u = n * w + 1` THEN CONV_TAC NUM_RING;
      ASM_SIMP_TAC[] THEN MESON_TAC[]];
    SUBGOAL_THEN `ITER (u * n) (s:B->B) x = ITER (1 + w * i) s x` MP_TAC THENL
     [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC `(n:num) * u = i * w + 1` THEN CONV_TAC NUM_RING;
      ASM_SIMP_TAC[] THEN MESON_TAC[]]]);;

let ITER_RING_HOMOMORPHISM = prove
 (`!r (f:A->A).
        ring_homomorphism(r,r) f ==> !n. ring_homomorphism(r,r) (ITER n f)`,
  (* Library/ringtheory.ml *)
  ACCEPT_TAC RING_HOMOMORPHISM_ITER);;

(* One prime above v: the completed basis of l over k. *)
let SING_FIBRE_ADIC_COMPLETION_FREE_BASIS = prove
 (`!(k:A ring) (l:B ring) hl (v:A->bool) (w:B->bool) n (b:num->B).
      number_field k /\ number_field l /\ ring_homomorphism(k,l) hl /\
      prime_ideal (ring_of_integers k) v /\ ~(v = {ring_0 k}) /\
      prime_fibre (k,l) hl v = {w} /\
      extension_degree
       (fraction_ring(adic_completion_ring (ring_of_integers k) v),
        fraction_ring(adic_completion_ring (ring_of_integers l) w))
       (adic_completion_field_hom
         (ring_of_integers k,ring_of_integers l) hl v w) = n /\
      free_basis (k,l) hl n b
      ==> free_basis
           (fraction_ring(adic_completion_ring (ring_of_integers k) v),
            fraction_ring(adic_completion_ring (ring_of_integers l) w))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) hl v w) n
           (\i. finite_adele_map (ring_of_integers l,l) I (b i) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) IN prime_fibre (k:A ring,l:B ring) hl v`
  MP_TAC THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
                 `w:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field(fraction_ring(adic_completion_ring (ring_of_integers k)
                          (v:A->bool)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                   `v:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                 RING_OF_INTEGERS];
    ALL_TAC] THEN
  MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`; `n:num`;
                 `b:num->B`] FREE_BASIS_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `prime_fibre (k:A ring,l:B ring) hl v = {w:B->bool}` THEN
  REWRITE_TAC[prime_fibre] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[completion_fibre; completion_fibre_hom;
                  completion_fibre_map; o_DEF; free_basis] THEN
  BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(BETA_RULE(REWRITE_RULE[IN_SING](ISPECL
    [`\P:B->bool. fraction_ring(adic_completion_ring (ring_of_integers l) P)`;
     `{w:B->bool}`; `w:B->bool`] RING_HOMOMORPHISM_PRODUCT_PROJECTION))) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `finite_adele_map (ring_of_integers l,l) I ((b:num->B) i) w =
      (\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x w)
      (RESTRICTION {w:B->bool}
        (finite_adele_map (ring_of_integers l,l) I (b i)))`
    SUBST1_TAC THENL
     [BETA_TAC THEN REWRITE_TAC[RESTRICTION; IN_SING]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC
     `product_ring {w:B->bool}
       (\P:B->bool. fraction_ring(adic_completion_ring
                                   (ring_of_integers l) P))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:(num->B->bool)#(num->B->bool)->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `RESTRICTION {w:B->bool}
     (\P:B->bool. y:(num->B->bool)#(num->B->bool)->bool)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION; IN_SING] THEN
    GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->(num->A->bool)#(num->A->bool)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  EXISTS_TAC `c:num->(num->A->bool)#(num->A->bool)->bool` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`product_ring {w:B->bool}
      (\P:B->bool. fraction_ring(adic_completion_ring
                                  (ring_of_integers l) P))`;
    `fraction_ring(adic_completion_ring (ring_of_integers l) (w:B->bool))`;
    `\x:(B->bool)->(num->B->bool)#(num->B->bool)->bool. x w`;
    `{i:num | i < n}`;
    `\i. RESTRICTION {w:B->bool}
          (\P:B->bool. adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) (hl:A->B) v P
             ((c:num->(num->A->bool)#(num->A->bool)->bool) i))`;
    `\i. RESTRICTION {w:B->bool}
          (finite_adele_map (ring_of_integers l,l) I ((b:num->B) i))`]
   RING_HOMOMORPHISM_SUM_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN BETA_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`fraction_ring(adic_completion_ring (ring_of_integers k)
                       (v:A->bool))`;
      `product_ring {w:B->bool}
        (\P:B->bool. fraction_ring(adic_completion_ring
                                    (ring_of_integers l) P))`;
      `\a. RESTRICTION {w:B->bool}
            (\P:B->bool. adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) (hl:A->B) v P a)`;
      `(c:num->(num->A->bool)#(num->A->bool)->bool) i`]
     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RESTRICTION; IN_SING] THEN BETA_TAC THEN
  DISCH_THEN ACCEPT_TAC);;

(* Orthogonal sums, orbit idempotents and products of conjugates. *)
let RING_PRODUCT_ONE_ADD_ORTHOGONAL =
 let lemma = prove
(`!r a t d:A. a IN ring_carrier r /\ t IN ring_carrier r /\
   d IN ring_carrier r /\
   ring_mul r a t = ring_0 r
   ==> ring_mul r (ring_add r (ring_1 r) (ring_mul r a d))
        (ring_add r (ring_1 r) (ring_mul r t d)) =
       ring_add r (ring_1 r) (ring_mul r (ring_add r a t) d)`,
  REPEAT STRIP_TAC THEN RING_TAC) in
 prove
 (`!(r:A ring) (f:num->A) d n.
     d IN ring_carrier r /\ (!i. i < n ==> f i IN ring_carrier r) /\
     (!i j. i < j /\ j < n ==> ring_mul r (f i) (f j) = ring_0 r)
     ==> ring_product r {i | i < n}
           (\i. ring_add r (ring_1 r) (ring_mul r (f i) d)) =
         ring_add r (ring_1 r) (ring_mul r (ring_sum r {i | i < n} f) d)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LT; EMPTY_GSPEC; RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i:num | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[IN_ELIM_THM; LT_REFL] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(i:num) < n ==> i < SUC n`]; DISCH_TAC] THEN
  ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; ARITH_RULE `(n:num) < SUC n`] THEN
  SUBGOAL_THEN
   `ring_mul r (f(n:num)) (ring_sum r {i | i < n} (f:num->A)) = ring_0 r`
  MP_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_MESON_TAC[ARITH_RULE `(i:num) < n ==> i < SUC n`;
                    ARITH_RULE `(n:num) < SUC n`];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_MUL_SYM; ARITH_RULE `(n:num) < SUC n`;
                  ARITH_RULE `(i:num) < n ==> i < SUC n`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:num->A) n IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `(n:num) < SUC n`]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sum r {i | i < n} (f:num->A) IN ring_carrier r`
  MP_TAC THENL [REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `(d:A) IN ring_carrier r` THEN
  SPEC_TAC(`ring_sum r {i | i < n} (f:num->A)`,`t:A`) THEN
  SPEC_TAC(`(f:num->A) n`,`a:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC lemma THEN
  ASM_REWRITE_TAC[]);;

let ITER_IDEMPOTENT_ORTHOGONAL_ALL = prove
 (`!(r:A ring) (s:A->A) n (e:A).
     ring_homomorphism(r,r) s /\ e IN ring_carrier r /\
     (!i. 0 < i /\ i < n ==> ring_mul r e (ITER i s e) = ring_0 r)
     ==> !i j. i < j /\ j < n
               ==> ring_mul r (ITER i s e) (ITER j s e) = ring_0 r`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j - i:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:A->A`] ITER_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ITER j (s:A->A) e = ITER i s (ITER (j - i) s e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ITER_ADD] THEN AP_THM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ITER (j - i) (s:A->A) e IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_0]);;

let ORBIT_IDEMPOTENT_UNIT_PRODUCT =
 let lemma1 = prove
  (`!(a:B ring) e c c'.
      e IN ring_carrier a /\ c IN ring_carrier a /\ c' IN ring_carrier a /\
      ring_mul a e e = e /\ ring_mul a c c' = ring_1 a
      ==> ring_mul a
           (ring_add a (ring_1 a) (ring_mul a e (ring_sub a c (ring_1 a))))
           (ring_add a (ring_1 a) (ring_mul a e (ring_sub a c' (ring_1 a)))) =
          ring_1 a`,
   REPEAT STRIP_TAC THEN RING_TAC)
 and lemma2 = prove
  (`!(a:B ring) c.
      c IN ring_carrier a
      ==> ring_add a (ring_1 a)
            (ring_mul a (ring_1 a) (ring_sub a c (ring_1 a))) =
          c`,
   REPEAT STRIP_TAC THEN RING_TAC) in
 prove
 (`!(a:B ring) (s:B->B) n e c.
     ring_homomorphism(a,a) s /\ e IN ring_carrier a /\ ring_mul a e e = e /\
     (!i. 0 < i /\ i < n ==> ring_mul a e (ITER i s e) = ring_0 a) /\
     ring_sum a {i | i < n} (\i. ITER i s e) = ring_1 a /\
     ring_unit a c /\ s c = c
     ==> ?u. ring_unit a u /\
             ring_product a {i | i < n} (\i. ITER i s u) = c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `c':B` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC
   `ring_add a (ring_1 a) (ring_mul a e (ring_sub a c (ring_1 a))):B` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_unit] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1] THEN
    EXISTS_TAC
     `ring_add a (ring_1 a) (ring_mul a e (ring_sub a c' (ring_1 a))):B` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_SUB; RING_1; lemma1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:B ring`; `s:B->B`] ITER_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ITER i (s:B->B)
          (ring_add a (ring_1 a) (ring_mul a e (ring_sub a c (ring_1 a)))) =
        ring_add a (ring_1 a)
          (ring_mul a (ITER i s e) (ring_sub a c (ring_1 a)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `i:num` THEN
    SUBGOAL_THEN `ring_homomorphism(a,a) (ITER i (s:B->B))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_SUB th;
                   MATCH_MP RING_HOMOMORPHISM_1 th; RING_ADD; RING_MUL;
                   RING_SUB; RING_1; ITER_FIXPOINT]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:B ring`; `\i. ITER i (s:B->B) e`;
                 `ring_sub a c (ring_1 a):B`; `n:num`]
         RING_PRODUCT_ONE_ADD_ORTHOGONAL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC ITER_IDEMPOTENT_ORTHOGONAL_ALL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[lemma2]);;

(* The tensor map 1 (x) theta and norms as products of conjugates. *)
let TENSOR_RING_MAP_ITER_AUTOMORPHISM = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) (th:C->C) n.
     ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
     ring_homomorphism(t,t) th /\
     (!a. a IN ring_carrier r ==> th(k a) = k a) /\
     (!y. y IN ring_carrier t ==> ITER n th y = y)
     ==> ring_homomorphism(tensor_ring (r,s,t) (h,k),tensor_ring (r,s,t)
         (h,k))
           (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)) /\
         (!x. x IN ring_carrier s
              ==> tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)
                    (tensor_ring_inl (r,s,t) (h,k) x) =
                  tensor_ring_inl (r,s,t) (h,k) x) /\
         (!y. y IN ring_carrier t
              ==> tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)
                    (tensor_ring_inr (r,s,t) (h,k) y) =
                  tensor_ring_inr (r,s,t) (h,k) (th y)) /\
         (!z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
              ==> ITER n (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)) z =
                  z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(I:B->B) = (\x. x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; I_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `algebra_homomorphism (r:A ring,s,s) (h:A->B,h) (\x:B. x)`
  ASSUME_TAC THENL
   [REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_ID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`t:C ring`; `th:C->C`] ITER_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. algebra_homomorphism (r:A ring,t,t) (k:A->C,k) (ITER i (th:C->C))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[algebra_homomorphism; ITER_FIXPOINT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s:B ring`; `t:C ring`;
                 `h:A->B`; `k:A->C`; `h:A->B`; `k:A->C`; `\x:B. x`;
                 `th:C->C`] TENSOR_RING_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism; RING_HOMOMORPHISM_ID]; ALL_TAC] THEN
  REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `algebra_homomorphism (r:A ring,t,t) (k:A->C,k) (th:C->C)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[algebra_homomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z. z IN ring_carrier(tensor_ring (r,s,t) (h,k))
          ==> ITER i (tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t)
                        (h:A->B,k:A->C,h,k) ((\x:B. x),th)) z =
              tensor_ring_map (r,s,t,s,t) (h,k,h,k) ((\x:B. x),ITER i th) z`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ITER] THEN
      SUBGOAL_THEN `ITER 0 (th:C->C) = (\y. y)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC TENSOR_RING_MAP_ID THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ITER] THEN
      MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `s:B ring`;
                     `t:C ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                     `h:A->B`; `k:A->C`; `h:A->B`; `k:A->C`; `\x:B. x`;
                     `ITER i (th:C->C)`; `\x:B. x`; `th:C->C`]
        TENSOR_RING_MAP_COMPOSE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
      AP_THM_TAC THEN MATCH_MP_TAC TENSOR_RING_MAP_EQ THEN
      SIMP_TAC[o_THM; ITER]];
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t) (h:A->B,k:A->C,h,k)
      ((\x:B. x),ITER n (th:C->C)) =
    tensor_ring_map (r,s,t,s,t) (h,k,h,k) ((\x:B. x),(\y:C. y))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC TENSOR_RING_MAP_EQ THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC TENSOR_RING_MAP_ID THEN ASM_REWRITE_TAC[]]);;

let ITER_GALOIS_NORM_PRODUCT = prove
 (`!(kk:C ring) (t:E ring) (j:C->E) (s:E->E) n y.
     finite_extension(kk,t) j /\ extension_degree(kk,t) j = n /\
     ring_homomorphism(t,t) s /\
     (!a. a IN ring_carrier kk ==> s(j a) = j a) /\
     (!z. z IN ring_carrier t ==> ITER n s z = z) /\
     (!i. 0 < i /\ i < n ==> ?z. z IN ring_carrier t /\ ~(ITER i s z = z)) /\
     y IN ring_carrier t
     ==> j(algebra_norm(kk,t) j y) =
         ring_product t {i | i < n} (\i. ITER i s y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`t:E ring`; `s:E->E`] ITER_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i (z:E). z IN ring_carrier t ==> ITER i s z IN ring_carrier
      t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `t:E ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i (z:E). i <= n /\ z IN ring_carrier t
               ==> ITER (n - i) s (ITER i s z) = z) /\
    (!i (z:E). i <= n /\ z IN ring_carrier t
               ==> ITER i s (ITER (n - i) s z) = z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ITER_ADD] THEN
    (SUBGOAL_THEN `(n - (i:num)) + i = n /\ i + (n - i) = n`
       STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i i'. i < i' /\ i' < n
           ==> ~((\z. if z IN ring_carrier t then ITER i s z else z) =
                 (\z:E. if z IN ring_carrier t then ITER i' s z else z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!z:E. z IN ring_carrier t ==> ITER (i' - i) s z = z`
    MP_TAC THENL
     [X_GEN_TAC `z:E` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `z:E`) THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `ITER i' (s:E->E) z = ITER i s (ITER (i' - i) s z)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ITER_ADD] THEN AP_THM_TAC THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `ITER (n - i) (s:E->E)`) THEN
      SUBGOAL_THEN `i:num <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC
     `!i. 0 < i /\ i < n
          ==> ?z:E. z IN ring_carrier t /\ ~(ITER i s z = z)` THEN
    DISCH_THEN(MP_TAC o SPEC `i' - i:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension] o
    MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `IMAGE (\i (z:E). if z IN ring_carrier t then ITER i s z else z)
          {i | i < n} SUBSET
    group_carrier(galois_group(kk:C ring,t) (j:C->E))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_GALOIS_GROUP] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i:num <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[PERMUTES_ALT] THEN ASM_SIMP_TAC[] THEN
      X_GEN_TAC `w:E` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `ITER (n - i) (s:E->E) w` THEN ASM_SIMP_TAC[];
        ASM_SMT_TAC[]];
      MATCH_MP_TAC RING_AUTOMORPHISM_EQ THEN
      EXISTS_TAC `ITER i (s:E->E)` THEN SIMP_TAC[] THEN
      REWRITE_TAC[ring_automorphism; ring_isomorphism] THEN
      EXISTS_TAC `ITER (n - i) (s:E->E)` THEN
      ASM_SIMP_TAC[ring_isomorphisms];
      X_GEN_TAC `a:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(j:C->E) a IN ring_carrier t` ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `kk:C ring` THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[ITER_FIXPOINT]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i i'. i < n /\ i' < n /\
           (\z:E. if z IN ring_carrier t then ITER i s z else z) =
           (\z:E. if z IN ring_carrier t then ITER i' s z else z)
           ==> i = i'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[LT_CASES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:C->E`; `kk:C ring`; `t:E ring`] CARD_GALOIS_GROUP_LE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `CARD(IMAGE (\i (z:E). if z IN ring_carrier t then ITER i s z else z)
               {i | i < n}) = n`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(galois_group(kk:C ring,t) (j:C->E)) =
    IMAGE (\i (z:E). if z IN ring_carrier t then ITER i s z else z)
          {i | i < n}`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`IMAGE (\i (z:E). if z IN ring_carrier t then ITER i s z else z)
             {i | i < n}`;
                   `group_carrier(galois_group(kk,t) (j:C->E))`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(kk,t) (j:C->E)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_EXTENSION_EQ_CARD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`j:C->E`; `kk:C ring`; `t:E ring`; `y:E`]
    ALGEBRA_TRACE_NORM_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SIMP_TAC[IN_ELIM_THM; o_THM]);;

let ALGEBRA_NORM_RING_ISOMORPHISM = prove
 (`!(k:A ring) (l:B ring) (l':C ring) h h' f n g x.
     ring_homomorphism(k,l) h /\ ring_homomorphism(k,l') h' /\
     ring_isomorphism(l,l') f /\
     (!a. a IN ring_carrier k ==> f(h a) = h' a) /\
     free_basis (k,l) h n g /\ x IN ring_carrier l
     ==> algebra_norm(k,l') h' (f x) = algebra_norm(k,l) h x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(l,l') (f:B->C)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphism] o
      check (fun th -> fst(strip_comb(concl th)) = `ring_isomorphism:
        (B ring#C ring)->(B->C)->bool`)) THEN
    REWRITE_TAC[ring_isomorphisms] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `free_basis (k,l') (h':A->C) n ((f:B->C) o g)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `l':C ring`; `h:A->B`; `f:B->C`;
                   `n:num`; `g:num->B`] FREE_BASIS_ISOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[free_basis] THEN
    SUBGOAL_THEN
     `!c. (!i. i < n ==> c i IN ring_carrier k)
          ==> ring_sum l' {i | i < n}
                (\i. ring_mul l' (((f:B->C) o (h:A->B)) (c i))
                                 ((f o (g:num->B)) i)) =
              ring_sum l' {i | i < n}
                (\i. ring_mul l' ((h':A->C) (c i)) ((f o g) i))`
    (fun th -> MESON_TAC[th]) THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
    ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `h':A->C`; `I:A->A`; `f:B->C`;
                 `k:A ring`; `l:B ring`; `k:A ring`; `l':C ring`; `n:num`;
                 `g:num->B`; `x:B`] ALGEBRA_TRACE_NORM_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_I; I_THM]);;

let TENSOR_RING_MAP_ITER_EXACT_ORDER = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) (th:C->C) n y.
     field t /\
     ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
     ring_homomorphism(t,t) th /\
     (!a. a IN ring_carrier r ==> th(k a) = k a) /\
     (!y. y IN ring_carrier t ==> ITER n th y = y) /\
     prime n /\ y IN ring_carrier t /\ ~(th y = y) /\
     ~(ring_1(tensor_ring (r,s,t) (h,k)) = ring_0(tensor_ring (r,s,t) (h,k)))
     ==> !i. 0 < i /\ i < n
             ==> ?z. z IN ring_carrier(tensor_ring (r,s,t) (h,k)) /\
                     ~(ITER i (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th))
                         z = z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `th:C->C`; `n:num`] TENSOR_RING_MAP_ITER_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_IMP; GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(th:C->C) y IN ring_carrier t` ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism(t:C ring,t) th`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th0 -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th0)
    [RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1]) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier t
        ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) x IN
            ring_carrier(tensor_ring (r,s,t) (h,k))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_homomorphism(t:C ring,tensor_ring (r:A ring,s:B ring,
       t) (h,k)) (tensor_ring_inr (r,s,t) (h,k))`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th:C->C)
                  (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) y) =
                tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) ((th:C->C)
                    y)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th:C->C)
                  (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) y) =
                tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) y`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ITER_PRIME_PERIOD_FIXED THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `n:num`] THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun e2 -> FIRST_X_ASSUM(fun e1 ->
    ASSUME_TAC(TRANS (SYM e1) e2))) THEN
  SUBGOAL_THEN `ring_sub t ((th:C->C) y) y IN ring_carrier t /\ ~(ring_sub t
      ((th:C->C) y) y = ring_0 t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k) (ring_sub t ((th:C->C)
       y) y) =
    ring_0(tensor_ring (r,s,t) (h,k))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_SUB_REFL]; ALL_TAC] THEN
  UNDISCH_TAC
   `~(ring_1(tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)) =
      ring_0(tensor_ring (r,s,t) (h,k)))` THEN
  REWRITE_TAC[TAUT `~p ==> F <=> p`] THEN
  SUBGOAL_THEN
   `ring_1(tensor_ring (r:A ring,s:B ring,t:C ring) (h,k)) =
    tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h,k)
      (ring_mul t (ring_sub t ((th:C->C) y) y) (ring_inv t (ring_sub t
          ((th:C->C) y) y)))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_INV; RING_MUL_LZERO]);;

(* Reducedness, traces and fixed points of 1 (x) theta. *)
let PRODUCT_FIELDS_ISOMORPHIC_REDUCED = prove
 (`!k (r:K->A ring) (a:B ring) f.
     (!i. i IN k ==> field(r i)) /\ ring_isomorphism(product_ring k r,a) f
     ==> !z. ring_nilpotent a z ==> z = ring_0 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `g:B->K->A` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_isomorphisms])
      THEN
  SUBGOAL_THEN `z IN ring_carrier(a:B ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_nilpotent]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_nilpotent (product_ring k (r:K->A ring)) ((g:B->K->A) z)`
  MP_TAC THENL
   [MATCH_MP_TAC RING_NILPOTENT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `a:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_nilpotent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!q. ring_pow (product_ring k (r:K->A ring)) ((g:B->K->A) z) q =
        RESTRICTION k (\i. ring_pow (r i) (g z i) q)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[ring_pow; PRODUCT_RING; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION_DEFINED];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_pow (product_ring k (r:K->A ring)) ((g:B->K->A) z) p =
    ring_0 (product_ring k r)` THEN
  ASM_REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:B->K->A) z = ring_0(product_ring k r)` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:B->K->A) z IN ring_carrier(product_ring k r)` THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION_UNIQUE_ALT] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(r:K->A ring) i`; `(g:B->K->A) z i`; `p:num`]
      INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN MESON_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(f:(K->A)->B) ((g:B->K->A) z)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
    ASM_REWRITE_TAC[]]);;

let RING_SUM_SHIFT_PERIODIC = prove
 (`!(r:A ring) (f:num->A) n.
     (!i. f i IN ring_carrier r) /\ f n = f 0
     ==> ring_sum r {i | i < n} (\i. f(SUC i)) = ring_sum r {i | i < n} f`,
  (* Library/ringtheory.ml *)
  MATCH_ACCEPT_TAC RING_SUM_LT_ROTATE);;

let ITER_TRACE_FIXED = prove
 (`!(t:C ring) (th:C->C) n z.
     ring_homomorphism(t,t) th /\
     (!y. y IN ring_carrier t ==> ITER n th y = y) /\ z IN ring_carrier t
     ==> th(ring_sum t {i | i < n} (\i. ITER i th z)) =
         ring_sum t {i | i < n} (\i. ITER i th z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (th:C->C) z IN ring_carrier t` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER] THEN
    MP_TAC(ASSUME `ring_homomorphism(t:C ring,t) th`) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th0 -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUM th0)) THEN
  MP_TAC(BETA_RULE(ISPECL [`t:C ring`; `\i. ITER i (th:C->C) z`; `n:num`]
    RING_SUM_SHIFT_PERIODIC)) THEN
  ASM_SIMP_TAC[ITER; FINITE_NUMSEG_LT; o_DEF]);;

let TENSOR_RING_MAP_FIXED_POINTS = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) (th:C->C) n zz.
     field s /\ ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
     ring_homomorphism(t,t) th /\
     (!a. a IN ring_carrier r ==> th(k a) = k a) /\
     (!y. y IN ring_carrier t ==> ITER n th y = y) /\
     (!y. y IN ring_carrier t /\ th y = y
          ==> ?a. a IN ring_carrier r /\ y = k a) /\
     free_basis (r,t) k n zz /\ ~(ring_of_num s n = ring_0 s)
     ==> !y. y IN ring_carrier(tensor_ring (r,s,t) (h,k)) /\
             tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th) y = y
             ==> ?c. c IN ring_carrier s /\
                     y = tensor_ring_inl (r,s,t) (h,k) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `th:C->C`; `n:num`] TENSOR_RING_MAP_ITER_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> (zz:num->C) j IN ring_carrier t`
  ASSUME_TAC THENL [ASM_SMT_TAC[free_basis]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
                 `n:num`; `zz:num->C`] TENSOR_RING_FREE_BASIS) THEN
  ASM_REWRITE_TAC[free_basis; o_THM] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th0 -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th0)
    [RING_HOMOMORPHISM_SUM; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_RING_OF_NUM; RING_HOMOMORPHISM_1]) THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`]
    RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th0 -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_SUM th0)) THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier s ==> tensor_ring_inl (r:A ring,s:B ring,t:C ring)
       (h:A->B,k:A->C) c IN ring_carrier(tensor_ring (r:A ring,s:B ring,t:C
       ring) (h:A->B,k:A->C))) /\
    (!z. z IN ring_carrier t ==> tensor_ring_inr (r:A ring,s:B ring,t:C ring)
        (h:A->B,k:A->C) z IN ring_carrier(tensor_ring (r:A ring,s:B ring,t:C
        ring) (h:A->B,k:A->C))) /\
    (!z. z IN ring_carrier t ==> th z IN ring_carrier t) /\
    (!a. a IN ring_carrier r ==> h a IN ring_carrier s)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `ring_homomorphism(s:B ring,tensor_ring (r:A ring,s:B
         ring,t:C ring) (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B
         ring,t:C ring) (h:A->B,k:A->C))`);
      MP_TAC(ASSUME `ring_homomorphism(t:C ring,tensor_ring (r:A ring,s:B
          ring,t:C ring) (h:A->B,k:A->C)) (tensor_ring_inr (r:A ring,s:B
          ring,t:C ring) (h:A->B,k:A->C))`);
      MP_TAC(ASSUME `ring_homomorphism(t:C ring,t) th`);
      MP_TAC(ASSUME `ring_homomorphism(r:A ring,s:B ring) (h:A->B)`)] THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (!c. c IN ring_carrier s ==> ITER i (tensor_ring_map (r:A ring,s:B
       ring,t:C ring,s,t) (h:A->B,k:A->C,h,k)
         (I,th:C->C)) (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
             (h:A->B,k:A->C) c) = tensor_ring_inl (r:A ring,s:B ring,t:C
             ring) (h:A->B,k:A->C) c) /\
        (!z. z IN ring_carrier t
             ==> ITER i th z IN ring_carrier t /\
                 ITER i (tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t)
                     (h:A->B,k:A->C,h,k)
         (I,th:C->C)) (tensor_ring_inr (r:A ring,s:B ring,t:C ring)
             (h:A->B,k:A->C) z) = tensor_ring_inr (r:A ring,s:B ring,t:C
             ring) (h:A->B,k:A->C) (ITER i th z))`
  ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`;
      `tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t) (h:A->B,k:A->C,h,k)
         (I,th:C->C)`] ITER_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `y:(B#C->A)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ITER i (tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t)
      (h:A->B,k:A->C,h,k)
         (I,th:C->C)) y = y` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)) {i |
       i < n} (\i. ITER i (tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t)
       (h:A->B,k:A->C,h,k)
         (I,th:C->C)) y) =
    ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
        (ring_of_num (tensor_ring (r:A ring,s:B ring,t:C ring)
        (h:A->B,k:A->C)) n) y`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT];
    ALL_TAC] THEN
  MP_TAC(MP (SPEC `y:(B#C->A)->bool` (ASSUME
   `!x. x IN ring_carrier(tensor_ring (r:A ring,s:B ring,t:C ring)
       (h:A->B,k:A->C))
        ==> ?c. (!i. i < n ==> c i IN ring_carrier s) /\
                x = ring_sum (tensor_ring (r:A ring,s:B ring,t:C ring)
                    (h:A->B,k:A->C)) {i | i < n}
                  (\i. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
                      (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B
                      ring,t:C ring) (h:A->B,k:A->C) (c i)) (tensor_ring_inr
                      (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
                      ((zz:num->C) i)))`))
    (ASSUME `y IN ring_carrier(tensor_ring (r:A ring,s:B ring,t:C ring)
        (h:A->B,k:A->C))`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)) (ring_of_num (tensor_ring (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)) n) y = ring_sum (tensor_ring (r:A ring,s:B ring,t:C
      ring) (h:A->B,k:A->C)) {j | j < n}
     (\j. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
         (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
         ((c:num->B) j))
           (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
               (ring_sum t {i | i < n}
                  (\i. ITER i (th:C->C) ((zz:num->C) j)))))`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `ring_sum (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)) {i
         | i < n} (\i. ITER i (tensor_ring_map (r:A ring,s:B ring,t:C
         ring,s,t) (h:A->B,k:A->C,h,k)
         (I,th:C->C)) y) =
      ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
          (ring_of_num (tensor_ring (r:A ring,s:B ring,t:C ring)
          (h:A->B,k:A->C)) n) y`)) THEN
    SUBGOAL_THEN
     `!i. ITER i (tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t)
         (h:A->B,k:A->C,h,k)
         (I,th:C->C)) y =
          ring_sum (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
              {j | j < n}
           (\j. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
               (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
               (h:A->B,k:A->C) (c j))
                 (tensor_ring_inr (r:A ring,s:B ring,t:C ring)
                     (h:A->B,k:A->C) (ITER i th ((zz:num->C) j))))`
    (fun e2 -> REWRITE_TAC[e2]) THENL
     [GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [SYM(ASSUME `ring_sum (tensor_ring (r:A ring,s:B ring,t:C ring)
           (h:A->B,k:A->C)) {i | i < n}
                  (\i. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
                      (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B
                      ring,t:C ring) (h:A->B,k:A->C) (c i)) (tensor_ring_inr
                      (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
                      ((zz:num->C) i))) = y`)] THEN
      UNDISCH_TAC `ring_sum (tensor_ring (r:A ring,s:B ring,t:C ring)
          (h:A->B,k:A->C)) {i | i < n}
                  (\i. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
                      (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B
                      ring,t:C ring) (h:A->B,k:A->C) (c i)) (tensor_ring_inr
                      (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
                      ((zz:num->C) i))) = y` THEN DISCH_THEN(K ALL_TAC) THEN
      MP_TAC(SPEC `i:num` (ASSUME
        `!i. ring_homomorphism(tensor_ring (r:A ring,s:B ring,t:C ring)
            (h:A->B,k:A->C),tensor_ring (r:A ring,s:B ring,t:C ring)
            (h:A->B,k:A->C)) (ITER i (tensor_ring_map (r:A ring,s:B ring,t:C
            ring,s,t) (h:A->B,k:A->C,h,k)
         (I,th:C->C)))`)) THEN
      DISCH_THEN(fun hth -> ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_MUL hth)
          THEN
        MP_TAC(ISPECL
         [`\i. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
             (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
             (h:A->B,k:A->C) ((c:num->B) i)) (tensor_ring_inr (r:A ring,s:B
             ring,t:C ring) (h:A->B,k:A->C) ((zz:num->C) i))`;
          `{i:num | i < n}`] (MATCH_MP RING_HOMOMORPHISM_SUM hth))) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`;
      `\i j. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
          (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
          (h:A->B,k:A->C) ((c:num->B) j))
              (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
                  (ITER i (th:C->C) ((zz:num->C) j)))`;
      `{i:num | i < n}`; `{j:num | j < n}`] RING_SUM_SWAP)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\i. ITER i (th:C->C) ((zz:num->C) j)`; `{i:num | i < n}`]
      (MATCH_MP RING_HOMOMORPHISM_SUM
        (ASSUME `ring_homomorphism(t:C ring,tensor_ring (r:A ring,s:B
            ring,t:C ring) (h:A->B,k:A->C)) (tensor_ring_inr (r:A ring,s:B
            ring,t:C ring) (h:A->B,k:A->C))`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`; `\i.
         tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (ITER i
         (th:C->C) ((zz:num->C) j))`;
      `tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
          ((c:num->B) j)`; `{i:num | i < n}`] RING_SUM_LMUL)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      DISCH_THEN(fun th0 -> REWRITE_TAC[th0])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> ?a. a IN ring_carrier(r:A ring) /\
                ring_sum (t:C ring) {i | i < n}
                  (\i. ITER i (th:C->C) ((zz:num->C) j)) = (k:A->C) a`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RING_SUM] THEN MATCH_MP_TAC ITER_TRACE_FIXED THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
    DISCH_THEN(X_CHOOSE_TAC `a:num->A`)] THEN
  SUBGOAL_THEN `ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)) (ring_of_num (tensor_ring (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)) n) y = tensor_ring_inl (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C) (ring_sum s {j | j < n}
         (\j. ring_mul s ((c:num->B) j) ((h:A->B) ((a:num->A) j))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
       (h:A->B,k:A->C)) (ring_of_num (tensor_ring (r:A ring,s:B ring,t:C
       ring) (h:A->B,k:A->C)) n) y = ring_sum (tensor_ring (r:A ring,s:B
       ring,t:C ring) (h:A->B,k:A->C)) {j | j < n}
     (\j. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
         (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
         ((c:num->B) j))
           (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
               (ring_sum t {i | i < n}
                  (\i. ITER i (th:C->C) ((zz:num->C) j)))))`] THEN
    MP_TAC(ISPECL
     [`\j. ring_mul s ((c:num->B) j) ((h:A->B) ((a:num->A) j))`;
      `{j:num | j < n}`]
      (MATCH_MP RING_HOMOMORPHISM_SUM
        (ASSUME `ring_homomorphism(s:B ring,tensor_ring (r:A ring,s:B
            ring,t:C ring) (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B
            ring,t:C ring) (h:A->B,k:A->C))`))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM TENSOR_RING_INL_INR];
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)) (ring_of_num (tensor_ring (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)) n) y = ring_sum (tensor_ring (r:A ring,s:B ring,t:C
      ring) (h:A->B,k:A->C)) {j | j < n}
     (\j. ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
         (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
         ((c:num->B) j))
           (tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
               (ring_sum t {i | i < n}
                  (\i. ITER i (th:C->C) ((zz:num->C) j)))))` THEN
                      DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `ring_inv s (ring_of_num s n) IN ring_carrier s /\
    ring_sum s {j | j < n}
         (\j. ring_mul s ((c:num->B) j) ((h:A->B) ((a:num->A) j))) IN
             ring_carrier s /\
    tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (ring_inv s
        (ring_of_num s n)) IN ring_carrier(tensor_ring (r:A ring,s:B ring,t:C
        ring) (h:A->B,k:A->C))`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[RING_INV; RING_OF_NUM; RING_SUM] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN SIMP_TAC[RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul s (ring_inv s (ring_of_num s n)) (ring_sum s {j | j <
      n}
         (\j. ring_mul s ((c:num->B) j) ((h:A->B) ((a:num->A) j))))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_mul (tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C))
     (tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C) (ring_mul
         s (ring_inv s (ring_of_num s n)) (ring_of_num s n))) y` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (s:B ring) (ring_inv s (ring_of_num s n)) (ring_of_num s n) =
      ring_1 s`
    SUBST1_TAC THENL
     [MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[RING_OF_NUM];
      ASM_SIMP_TAC[RING_MUL_LID]];
    ASM_SIMP_TAC[RING_OF_NUM; RING_SUM; GSYM RING_MUL_ASSOC]]);;

(* Characteristic 0 of K_P; the two cases in tensor form. *)
let ADIC_COMPLETION_FRACTION_RING_OF_NUM_NZ = prove
 (`!(k:A ring) P n.
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)}) /\ ~(n = 0)
     ==> ~(ring_of_num (fraction_ring(adic_completion_ring
                         (ring_of_integers k) P)) n =
           ring_0 (fraction_ring(adic_completion_ring
                     (ring_of_integers k) P)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (P:A->bool)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k:A ring`; `k:A ring`; `I:A->A`;
                   `P:A->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                 RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] NUMBER_FIELD_ADELE_MAP_COMPONENT)
      THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(P = {ring_0(ring_of_integers (k:A ring))})` THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(BETA_RULE(MATCH_MP FIELD_HOMOMORPHISM_IMP_MONOMORPHISM
      (CONJ th (MATCH_MP NUMBER_FIELD_IMP_FIELD
                  (ASSUME `number_field (k:A ring)`))))) THEN
    MP_TAC(BETA_RULE(SPEC `n:num` (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        th)))
    THEN MP_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th))) THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 k:A`) THEN
    ASM_REWRITE_TAC[RING_1] THEN ASM_MESON_TAC[FIELD_NONTRIVIAL];
    FIRST_X_ASSUM(MP_TAC o BETA_RULE o SPEC `ring_of_num (k:A ring) n` o
      MATCH_MP(REWRITE_RULE[IMP_CONJ] RING_MONOMORPHISM_EQ_0)) THEN
    ASM_SIMP_TAC[RING_OF_NUM; NUMBER_FIELD_RING_OF_NUM_EQ_0]]);;

let TENSOR_NOT_FIELD_ORBIT_NORM = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) (th:C->C) n zz x.
     field s /\ ring_homomorphism(r,s) h /\ ring_homomorphism(r,t) k /\
     ring_homomorphism(t,t) th /\
     (!a. a IN ring_carrier r ==> th(k a) = k a) /\
     (!y. y IN ring_carrier t ==> ITER n th y = y) /\
     (!y. y IN ring_carrier t /\ th y = y
          ==> ?a. a IN ring_carrier r /\ y = k a) /\
     free_basis (r,t) k n zz /\ ~(ring_of_num s n = ring_0 s) /\ prime n /\
     (!z. ring_nilpotent (tensor_ring (r,s,t) (h,k)) z
          ==> z = ring_0 (tensor_ring (r,s,t) (h,k))) /\
     ~field (tensor_ring (r,s,t) (h,k)) /\
     x IN ring_carrier s /\ ~(x = ring_0 s)
     ==> ?e. ring_unit (tensor_ring (r,s,t) (h,k)) e /\
             ring_product (tensor_ring (r,s,t) (h,k)) {i | i < n}
              (\i. ITER i (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)) e) =
             tensor_ring_inl (r,s,t) (h,k) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
    `th:C->C`; `n:num`] TENSOR_RING_MAP_ITER_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
    `th:C->C`; `n:num`; `zz:num->C`] TENSOR_RING_MAP_FIXED_POINTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
    `n:num`; `zz:num->C`] TENSOR_RING_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(s:B ring,tensor_ring (r:A ring,s:B ring,t:C
      ring) (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_algebra (s:B ring,tensor_ring (r:A ring,s:B ring,t:C
      ring) (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_FINITE_ALGEBRA]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:B ring`; `tensor_ring (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)`; `tensor_ring_inl (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C)`; `tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t)
      (h:A->B,k:A->C,h,k) (I,th:C->C)`; `n:num`]
    IDEMPOTENT_ORBIT_PARTITION_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(B#C->A)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tensor_ring (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)`;
      `tensor_ring_map (r:A ring,s:B ring,t:C ring,s,t) (h:A->B,k:A->C,h,k)
      (I,th:C->C)`; `n:num`; `e:(B#C->A)->bool`;
    `(tensor_ring_inl (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)) (x:B)`]
        ORBIT_IDEMPOTENT_UNIT_PRODUCT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `s:B ring` THEN ASM_SIMP_TAC[FIELD_UNIT]);;

let TENSOR_FIELD_ORBIT_NORM = prove
 (`!(r:A ring) (s:B ring) (t:C ring) (h:A->B) (k:A->C) (th:C->C) n zz y0 y.
     field s /\ field t /\ ring_homomorphism(r,s) h /\
     ring_homomorphism(r,t) k /\ ring_homomorphism(t,t) th /\
     (!a. a IN ring_carrier r ==> th(k a) = k a) /\
     (!z. z IN ring_carrier t ==> ITER n th z = z) /\
     prime n /\ y0 IN ring_carrier t /\ ~(th y0 = y0) /\
     free_basis (r,t) k n zz /\ field(tensor_ring (r,s,t) (h,k)) /\
     ring_unit (tensor_ring (r,s,t) (h,k)) y
     ==> ring_product (tensor_ring (r,s,t) (h,k)) {i | i < n}
           (\i. ITER i (tensor_ring_map (r,s,t,s,t) (h,k,h,k) (I,th)) y) =
         tensor_ring_inl (r,s,t) (h,k)
           (algebra_norm (s,tensor_ring (r,s,t) (h,k))
              (tensor_ring_inl (r,s,t) (h,k)) y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
    `th:C->C`; `n:num`] TENSOR_RING_MAP_ITER_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `s:B ring`; `t:C ring`; `h:A->B`; `k:A->C`;
    `n:num`; `zz:num->C`] TENSOR_RING_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(s:B ring,tensor_ring (r:A ring,s:B ring,t:C
      ring) (h:A->B,k:A->C)) (tensor_ring_inl (r:A ring,s:B ring,t:C ring)
      (h:A->B,k:A->C))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC ITER_GALOIS_NORM_PRODUCT THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_IMP_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `tensor_ring_inr (r:A ring,s:B ring,t:C
        ring) (h:A->B,k:A->C) o (zz:num->C)`] THEN
    ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `tensor_ring_inr (r:A ring,s:B ring,t:C ring) (h:A->B,k:A->C)
        o (zz:num->C)` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    MATCH_MP_TAC TENSOR_RING_MAP_ITER_EXACT_ORDER THEN
    EXISTS_TAC `y0:C` THEN ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ASM_SMT_TAC[ring_unit]]);;

(* The field case: x is a norm of a unit. *)
let BASECHANGE_FIELD_TENSOR_NORM_RANGE = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (m:D ring) hl hk hm hn
   (v:A->bool) (w:B->bool) (vv:C->bool) ov kv lw kvv hw hv ordv x.
      number_field k /\ number_field l /\ number_field k' /\
      number_field m /\
      ring_homomorphism(k,l) hl /\ ring_homomorphism(k,k') hk /\
      ring_homomorphism(l,m) hm /\ ring_homomorphism(k',m) hn /\
      (!a. a IN ring_carrier k ==> hm(hl a) = hn(hk a)) /\
      galois_extension(k,l) hl /\
      extension_degree(k',m) hn = extension_degree(k,l) hl /\
      ring_carrier(subring_generated m
        (IMAGE hn (ring_carrier k') UNION IMAGE hm (ring_carrier l))) =
      ring_carrier m /\
      prime(extension_degree(k,l) hl) /\ extension_degree(k,k') hk = 2 /\
      prime_ideal (ring_of_integers k) v /\
      ~(v = {ring_0(ring_of_integers k)}) /\
      (!P. P IN prime_fibre (k,l) hl v
           ==> ramification_index (ring_of_integers k,ring_of_integers l)
                 hl P = 1) /\
      prime_fibre (k,l) hl v = {w} /\ prime_fibre (k,k') hk v = {vv} /\
      ov = adic_completion_ring (ring_of_integers k) v /\
      kv = fraction_ring ov /\
      lw = fraction_ring(adic_completion_ring (ring_of_integers l) w) /\
      kvv = fraction_ring(adic_completion_ring (ring_of_integers k') vv) /\
      hw = adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) hl v w /\
      hv = adic_completion_field_hom
             (ring_of_integers k,ring_of_integers k') hk v vv /\
      ordv = dedekind_valuation (ov,kv)
               (ring_fractionate ov {a | ring_regular ov a})
               (ideal_generated ov
                  (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                         v)) /\
      extension_degree(kv,lw) hw = extension_degree(k,l) hl /\
      x IN ring_carrier kvv /\ ~(x = ring_0 kvv) /\
      &(extension_degree(k,l) hl) divides
      ordv(algebra_norm (kv,kvv) hv x) /\
      field(tensor_ring (kv,kvv,lw) (hv,hw))
      ==> ?y. ring_unit (tensor_ring (kv,kvv,lw) (hv,hw)) y /\
              algebra_norm (kvv,tensor_ring (kv,kvv,lw) (hv,hw))
                (tensor_ring_inl (kv,kvv,lw) (hv,hw)) y = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `vv IN prime_fibre (k:A ring,k':C ring) hk v /\
                w IN prime_fibre (k:A ring,l:B ring) hl v` STRIP_ASSUME_TAC
  THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers k') (vv:C->bool) /\
                IMAGE (hk:A->C) v SUBSET vv /\
                prime_ideal (ring_of_integers l) (w:B->bool) /\
                IMAGE (hl:A->B) v SUBSET w` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `vv IN prime_fibre (k:A ring,k':C ring) hk v` THEN
    UNDISCH_TAC `w IN prime_fibre (k:A ring,l:B ring) hl v` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = {ring_0(ring_of_integers (k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `hk:A->C`; `v:A->bool`;
    `vv:C->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
    `w:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (ring_of_integers
      (k':C ring)) (vv:C->bool)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers k':C ring`; `k':C ring`; `I:C->C`;
                   `vv:C->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                 RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `galois_extension(k':C ring,m:D ring) hn` ASSUME_TAC THENL
   [MATCH_MP_TAC BASECHANGE_GALOIS_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `hl:A->B`; `hk:A->C`;
                          `hm:B->D`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`; `hl:A->B`;
      `hk:A->C`; `hm:B->D`; `hn:C->D`; `v:A->bool`; `w:B->bool`;
      `vv:C->bool`; `fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool))`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
        (w:B->bool))`; `fraction_ring(adic_completion_ring (ring_of_integers
        (k':C ring)) (vv:C->bool))`]
        EXISTS_TENSOR_ADICCOMPLETION_ALGEQUIV_OF_BASECHANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `e8:((D->bool)->((num->D->bool)#(num->D->bool)->bool))->((((num->C->
      bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->bool)->bool)->
      ((num->A->bool)#(num->A->bool)->bool))->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field(completion_fibre (k':C ring,m:D ring) (hn:C->D) vv)`
      ASSUME_TAC THENL
   [MP_TAC(ISPECL [`completion_fibre (k':C ring,m:D ring) (hn:C->D) vv`;
       `tensor_ring (fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool)),fraction_ring(adic_completion_ring
       (ring_of_integers (k':C ring))
       (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers
       (l:B ring)) (w:B->bool))) (adic_completion_field_hom (ring_of_integers
       (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
       vv,adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (l:B ring)) (hl:A->B) v w)`]
       ISOMORPHIC_RING_FIELDNESS) THEN
    REWRITE_TAC[isomorphic_ring] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k':C ring))
      (vv:C->bool))`]
    COMPLETION_FIBRE_FIELD_UNIQUE_PRIME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ww:D->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ww IN prime_fibre (k':C ring,m:D ring) hn vv` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers m) (ww:D->bool) /\
                IMAGE (hn:C->D) vv SUBSET ww` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ww IN prime_fibre (k':C ring,m:D ring) hn vv` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`; `hl:A->B`;
      `hk:A->C`; `hm:B->D`; `hn:C->D`; `v:A->bool`; `vv:C->bool`;
      `ww:D->bool`]
    BASECHANGE_UNRAMIFIED_RESIDUE_DEGREE_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`; `hl:A->B`;
      `hk:A->C`; `hm:B->D`; `hn:C->D`; `v:A->bool`; `vv:C->bool`;
      `ww:D->bool`; `adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool))`; `adic_completion_ring (ring_of_integers (k':C ring))
        (vv:C->bool)`; `fraction_ring(adic_completion_ring (ring_of_integers
        (k':C ring)) (vv:C->bool))`; `dedekind_valuation
        (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool),fraction_ring(adic_completion_ring (ring_of_integers (k:A
        ring)) (v:A->bool))) (ring_fractionate (adic_completion_ring
        (ring_of_integers (k:A ring)) (v:A->bool)) {a | ring_regular
        (adic_completion_ring (ring_of_integers (k:A ring)) (v:A->bool)) a})
        (ideal_generated (adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)) (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
        v))`; `dedekind_valuation (adic_completion_ring (ring_of_integers
        (k':C ring)) (vv:C->bool),fraction_ring(adic_completion_ring
        (ring_of_integers (k':C ring)) (vv:C->bool))) (ring_fractionate
        (adic_completion_ring (ring_of_integers (k':C ring)) (vv:C->bool)) {a
        | ring_regular (adic_completion_ring (ring_of_integers (k':C ring))
        (vv:C->bool)) a}) (ideal_generated (adic_completion_ring
        (ring_of_integers (k':C ring)) (vv:C->bool)) (IMAGE
        (adic_completion_ring_map (ring_of_integers k') vv) vv))`;
        `x:((num->C->bool)#(num->C->bool)->bool)`]
    BASECHANGE_NORM_VALUATION_RESIDUE_DEGREE_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`;
    `ww:D->bool`; `x:((num->C->bool)#(num->C->bool)->bool)`]
        ADIC_COMPLETION_NORM_RANGE_UNRAMIFIED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM int_divides] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:((num->D->bool)#(num->D->bool)->bool)`
      STRIP_ASSUME_TAC) THEN
  MP_TAC(ASSUME `ring_isomorphism (completion_fibre (k':C ring,m:D ring)
      (hn:C->D) vv,fraction_ring(adic_completion_ring (ring_of_integers (m:D
      ring)) (ww:D->bool)))
      (\x:((D->bool)->((num->D->bool)#(num->D->bool)->bool)). x ww)`) THEN
  REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN
      `g:((num->D->bool)#(num->D->bool)->bool)->((D->bool)->((num->D->bool)#
      (num->D->bool)->bool))` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit (completion_fibre (k':C ring,m:D ring) (hn:C->D)
      vv) ((g:((num->D->bool)#(num->D->bool)->bool)->((D->bool)->((num->D->
      bool)#(num->D->bool)->bool))) y1)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC
       `fraction_ring(adic_completion_ring (ring_of_integers (m:D ring))
       (ww:D->bool))` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
      `(g:((num->D->bool)#(num->D->bool)->bool)->((D->bool)->((num->D->bool)#
      (num->D->bool)->bool))) y1 IN ring_carrier(completion_fibre (k':C
      ring,m:D ring) (hn:C->D) vv) /\
                (y1:((num->D->bool)#(num->D->bool)->bool)) IN
                    ring_carrier(fraction_ring(adic_completion_ring
                    (ring_of_integers (m:D ring)) (ww:D->bool)))`
                    STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
  EXISTS_TAC
      `(e8:((D->bool)->((num->D->bool)#(num->D->bool)->bool))->((((num->C->
      bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->bool)->bool)->
      ((num->A->bool)#(num->A->bool)->bool))->bool)) (g
      (y1:((num->D->bool)#(num->D->bool)->bool)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC
       `completion_fibre (k':C ring,m:D ring) (hn:C->D) vv` THEN
    ASM_SMT_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`]
    NUMBER_FIELD_FREE_BASIS_INTEGRAL) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `bm:num->D` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`;
      `extension_degree(k':C ring,m:D ring) hn`;
    `bm:num->D`] FREE_BASIS_COMPLETION_FIBRE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`]
    COMPLETION_FIBRE_HOMOMORPHISMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k':C
      ring)) (vv:C->bool))`; `completion_fibre (k':C ring,m:D ring) (hn:C->D)
      vv`; `tensor_ring (fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)),fraction_ring(adic_completion_ring
      (ring_of_integers (k':C ring))
      (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool))) (adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (k':C ring)) (hk:A->C) v
      vv,adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (hl:A->B) v w)`;
      `completion_fibre_hom (k':C ring,m:D ring) (hn:C->D) vv`;
      `tensor_ring_inl (fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) (v:A->bool)),fraction_ring(adic_completion_ring
      (ring_of_integers (k':C ring))
      (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool))) (adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (k':C ring)) (hk:A->C) v
      vv,adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (hl:A->B) v w)`;
    `e8:((D->bool)->((num->D->bool)#(num->D->bool)->bool))->((((num->C->
        bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->bool)->bool)->
        ((num->A->bool)#(num->A->bool)->bool))->bool)`;
        `extension_degree(k':C ring,m:D ring) hn`;
    `completion_fibre_map (k':C ring,m:D ring) hn vv o (bm:num->D)`;
    `(g:((num->D->bool)#(num->D->bool)->bool)->((D->bool)->((num->D->bool)#
        (num->D->bool)->bool))) y1`] ALGEBRA_NORM_RING_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_TENSOR_RING_INL;
                 RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`;
    `ww:D->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`fraction_ring(adic_completion_ring (ring_of_integers (k':C
      ring)) (vv:C->bool))`; `completion_fibre (k':C ring,m:D ring) (hn:C->D)
      vv`; `fraction_ring(adic_completion_ring (ring_of_integers (m:D ring))
      (ww:D->bool))`; `completion_fibre_hom (k':C ring,m:D ring) (hn:C->D)
      vv`; `adic_completion_field_hom (ring_of_integers (k':C
      ring),ring_of_integers (m:D ring)) (hn:C->D) vv ww`;
    `\x:((D->bool)->((num->D->bool)#(num->D->bool)->bool)). x (ww:D->bool)`;
        `extension_degree(k':C ring,m:D ring) hn`;
    `completion_fibre_map (k':C ring,m:D ring) hn vv o (bm:num->D)`;
    `(g:((num->D->bool)#(num->D->bool)->bool)->((D->bool)->((num->D->bool)#
        (num->D->bool)->bool))) y1`] ALGEBRA_NORM_RING_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
    REWRITE_TAC[completion_fibre_hom; RESTRICTION] THEN
    UNDISCH_TAC `ww IN prime_fibre (k':C ring,m:D ring) hn vv` THEN
    REWRITE_TAC[prime_fibre] THEN SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The not-field case by idempotent orbits, the field case by the unramified *)
(* local norm range.                                                         *)
(* ------------------------------------------------------------------------- *)
let EXISTS_UNITS_PROD_TENSOR_MAP_ITERATE_EQ_TMUL_ONE = prove
 (`!(k:A ring) (l:B ring) (k':C ring) (m:D ring) hl hk hm hn
    (v:A->bool) (w:B->bool) (vv:C->bool) ov kv lw kvv hw hv ordv sg th x.
       number_field k /\ number_field l /\ number_field k' /\
       number_field m /\
       ring_homomorphism(k,l) hl /\ ring_homomorphism(k,k') hk /\
       ring_homomorphism(l,m) hm /\ ring_homomorphism(k',m) hn /\
       (!a. a IN ring_carrier k ==> hm(hl a) = hn(hk a)) /\
       galois_extension(k,l) hl /\
       extension_degree(k',m) hn = extension_degree(k,l) hl /\
       ring_carrier(subring_generated m
         (IMAGE hn (ring_carrier k') UNION IMAGE hm (ring_carrier l))) =
       ring_carrier m /\
       prime(extension_degree(k,l) hl) /\ extension_degree(k,k') hk = 2 /\
       prime_ideal (ring_of_integers k) v /\
       ~(v = {ring_0(ring_of_integers k)}) /\
       (!P. P IN prime_fibre (k,l) hl v
            ==> ramification_index (ring_of_integers k,ring_of_integers l)
                  hl P = 1) /\
       prime_fibre (k,l) hl v = {w} /\ prime_fibre (k,k') hk v = {vv} /\
       ov = adic_completion_ring (ring_of_integers k) v /\
       kv = fraction_ring ov /\
       lw = fraction_ring(adic_completion_ring (ring_of_integers l) w) /\
       kvv = fraction_ring(adic_completion_ring (ring_of_integers k') vv) /\
       hw = adic_completion_field_hom
              (ring_of_integers k,ring_of_integers l) hl v w /\
       hv = adic_completion_field_hom
              (ring_of_integers k,ring_of_integers k') hk v vv /\
       ordv = dedekind_valuation (ov,kv)
                (ring_fractionate ov {a | ring_regular ov a})
                (ideal_generated ov
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) v)
                          v)) /\
       ring_automorphism lw th /\
       (!y. y IN ring_carrier lw
            ==> ITER (extension_degree(k,l) hl) th y = y) /\
       ~(!y. y IN ring_carrier lw ==> th y = y) /\
       (!y. y IN ring_carrier lw
            ==> (th y = y <=> ?a. a IN ring_carrier kv /\ y = hw a)) /\
       extension_degree(kv,lw) hw = extension_degree(k,l) hl /\
       sg IN group_carrier(galois_group(k,l) hl) /\
       ~(sg = group_id(galois_group(k,l) hl)) /\
       (!y. y IN ring_carrier l
            ==> th(finite_adele_map (ring_of_integers l,l) I y w) =
                finite_adele_map (ring_of_integers l,l) I (sg y) w) /\
       x IN ring_carrier kvv /\ ~(x = ring_0 kvv) /\
       &(extension_degree(k,l) hl) divides
       ordv(algebra_norm (kv,kvv) hv x)
       ==> ?e. ring_unit (tensor_ring (kv,kvv,lw) (hv,hw)) e /\
               ring_product (tensor_ring (kv,kvv,lw) (hv,hw))
                 {i | i < extension_degree(k,l) hl}
                 (\i. ITER i (tensor_ring_map (kv,kvv,lw,kvv,lw)
                                (hv,hw,hv,hw) (I,th)) e) =
               tensor_ring_inl (kv,kvv,lw) (hv,hw) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`; `hl:A->B`;
      `hk:A->C`; `hm:B->D`; `hn:C->D`; `v:A->bool`; `w:B->bool`; `vv:C->bool`;
    `ov:(num->A->bool) ring`; `kv:(((num->A->bool)#(num->A->bool)->bool))
        ring`; `lw:(((num->B->bool)#(num->B->bool)->bool)) ring`;
    `kvv:(((num->C->bool)#(num->C->bool)->bool)) ring`;
        `hw:((num->A->bool)#(num->A->bool)->bool)->((num->B->bool)#(num->B->
        bool)->bool)`;
        `hv:((num->A->bool)#(num->A->bool)->bool)->((num->C->bool)#(num->C->
        bool)->bool)`;
    `ordv:((num->A->bool)#(num->A->bool)->bool)->int`;
        `x:((num->C->bool)#(num->C->bool)->bool)`]
        BASECHANGE_FIELD_TENSOR_NORM_RANGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  SUBGOAL_THEN `vv IN prime_fibre (k:A ring,k':C ring) hk v /\
                w IN prime_fibre (k:A ring,l:B ring) hl v` STRIP_ASSUME_TAC
  THENL [ASM_REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  SUBGOAL_THEN `prime_ideal (ring_of_integers k') (vv:C->bool) /\
                IMAGE (hk:A->C) v SUBSET vv /\
                prime_ideal (ring_of_integers l) (w:B->bool) /\
                IMAGE (hl:A->B) v SUBSET w` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `vv IN prime_fibre (k:A ring,k':C ring) hk v` THEN
    UNDISCH_TAC `w IN prime_fibre (k:A ring,l:B ring) hl v` THEN
    REWRITE_TAC[prime_fibre; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v = {ring_0(k:A ring)})` ASSUME_TAC THENL
   [UNDISCH_TAC `~(v = {ring_0(ring_of_integers (k:A ring))})` THEN
    REWRITE_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k':C ring`; `hk:A->C`; `v:A->bool`;
    `vv:C->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
    `w:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(fraction_ring(adic_completion_ring (ring_of_integers
      (k':C ring)) (vv:C->bool))) /\ field(fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ring_of_integers k':C ring`; `k':C ring`; `I:C->C`;
                     `vv:C->bool`] DEDEKIND_ADIC_COMPLETION_FIELD);
      MP_TAC(ISPECL [`ring_of_integers l:B ring`; `l:B ring`; `I:B->B`;
                     `w:B->bool`] DEDEKIND_ADIC_COMPLETION_FIELD)] THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                 RING_OF_INTEGERS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`]
    NUMBER_FIELD_FREE_BASIS_INTEGRAL) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->B` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `hl:A->B`; `v:A->bool`;
    `w:B->bool`; `extension_degree(k:A ring,l:B ring) hl`; `b:num->B`]
    SING_FIBRE_ADIC_COMPLETION_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring))
      (w:B->bool)),fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool)))
      (th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool))`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier(fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (v:A->bool)))
                    ==> (th:((num->B->bool)#(num->B->bool)->bool)->((num->B->
                        bool)#(num->B->bool)->
                        bool))(adic_completion_field_hom (ring_of_integers
                        (k:A ring),ring_of_integers (l:B ring)) (hl:A->B) v w
                        a) = adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (hl:A->B) v w a`
                        ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier(fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))) /\
      (th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)) y = y
                    ==> ?a. a IN
                        ring_carrier(fraction_ring(adic_completion_ring
                        (ring_of_integers (k:A ring)) (v:A->bool))) /\ y =
                        adic_completion_field_hom (ring_of_integers (k:A
                        ring),ring_of_integers (l:B ring)) (hl:A->B) v w a`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(!y. y IN ring_carrier(fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))) ==>
      (th:((num->B->bool)#(num->B->bool)->bool)->((num->B->bool)#(num->B->
      bool)->bool)) y = y)` THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `y0:((num->B->bool)#(num->B->bool)->bool)`
      STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ring_of_num (fraction_ring(adic_completion_ring
      (ring_of_integers (k':C ring)) (vv:C->bool))) (extension_degree(k:A
      ring,l:B ring) hl) =
                  ring_0 (fraction_ring(adic_completion_ring
                      (ring_of_integers (k':C ring)) (vv:C->bool))))`
                      ASSUME_TAC THENL
   [MATCH_MP_TAC ADIC_COMPLETION_FRACTION_RING_OF_NUM_NZ THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS; PRIME_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. ring_nilpotent (tensor_ring
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers (k':C
      ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
      vv,adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (hl:A->B) v w)) z ==> z = ring_0
      (tensor_ring (fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) (v:A->bool)),fraction_ring(adic_completion_ring
      (ring_of_integers (k':C ring))
      (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring)) (w:B->bool))) (adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (k':C ring)) (hk:A->C) v
      vv,adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (hl:A->B) v w))`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `m:D ring`;
       `hl:A->B`; `hk:A->C`; `hm:B->D`; `hn:C->D`; `v:A->bool`; `w:B->bool`;
       `vv:C->bool`; `fraction_ring(adic_completion_ring (ring_of_integers
       (k:A ring)) (v:A->bool))`;
      `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
          (w:B->bool))`; `fraction_ring(adic_completion_ring
          (ring_of_integers (k':C ring)) (vv:C->bool))`]
          EXISTS_TENSOR_ADICCOMPLETION_ALGEQUIV_OF_BASECHANGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
        `e8:((D->bool)->((num->D->bool)#(num->D->bool)->bool))->((((num->C->
        bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->bool)->bool)->
        ((num->A->bool)#(num->A->bool)->bool))->bool)` (MP_TAC o CONJUNCT1))
        THEN
    REWRITE_TAC[completion_fibre] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{P | prime_ideal (ring_of_integers m) P /\ IMAGE (hn:C->D) vv SUBSET
         P}`;
      `\P. fraction_ring(adic_completion_ring (ring_of_integers (m:D ring))
          P)`;
      `tensor_ring (fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) (v:A->bool)),fraction_ring(adic_completion_ring
          (ring_of_integers (k':C ring))
          (vv:C->bool)),fraction_ring(adic_completion_ring (ring_of_integers
          (l:B ring)) (w:B->bool))) (adic_completion_field_hom
          (ring_of_integers (k:A ring),ring_of_integers (k':C ring))
          (hk:A->C) v vv,adic_completion_field_hom (ring_of_integers (k:A
          ring),ring_of_integers (l:B ring)) (hl:A->B) v w)`;
          `e8:((D->bool)->((num->D->bool)#(num->D->bool)->bool))->((((num->
          C->bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->bool)->
          bool)->((num->A->bool)#(num->A->bool)->bool))->bool)`]
          PRODUCT_FIELDS_ISOMORPHIC_REDUCED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:D->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `m:D ring`; `hn:C->D`; `vv:C->bool`;
      `P:D->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers m:D ring`; `m:D ring`; `I:D->D`;
                   `P:D->bool`] DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
                 RING_OF_INTEGERS];
    ALL_TAC] THEN
  ASM_CASES_TAC `field(tensor_ring (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring))
      (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers (k':C
      ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
      (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
      vv,adic_completion_field_hom (ring_of_integers (k:A
      ring),ring_of_integers (l:B ring)) (hl:A->B) v w))` THENL
   [FIRST_X_ASSUM(fun th -> MP_TAC(MP th (ASSUME `field(tensor_ring
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers
       (k':C ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
       (ring_of_integers (l:B ring)) (w:B->bool))) (adic_completion_field_hom
       (ring_of_integers (k:A ring),ring_of_integers (k':C ring)) (hk:A->C) v
       vv,adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (l:B ring)) (hl:A->B) v w))`))) THEN
    DISCH_THEN(X_CHOOSE_THEN
        `y:((((num->C->bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->
        bool)->bool)->((num->A->bool)#(num->A->bool)->bool))->bool)`
        STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
        `y:((((num->C->bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->
        bool)->bool)->((num->A->bool)#(num->A->bool)->bool))->bool)` THEN
        ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `algebra_norm (fraction_ring(adic_completion_ring
        (ring_of_integers (k':C ring)) (vv:C->bool)),tensor_ring
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers
        (k':C ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (w:B->bool)))
        (adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w)) (tensor_ring_inl
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (v:A->bool)),fraction_ring(adic_completion_ring (ring_of_integers
        (k':C ring)) (vv:C->bool)),fraction_ring(adic_completion_ring
        (ring_of_integers (l:B ring)) (w:B->bool)))
        (adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (k':C ring)) (hk:A->C) v
        vv,adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (hl:A->B) v w))
        (y:((((num->C->bool)#(num->C->bool)->bool)#((num->B->bool)#(num->B->
        bool)->bool)->((num->A->bool)#(num->A->bool)->bool))->bool)) = x` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC TENSOR_FIELD_ORBIT_NORM THEN
    MAP_EVERY EXISTS_TAC [`\i. finite_adele_map (ring_of_integers (l:B
        ring),l) I ((b:num->B) i) (w:B->bool)`;
        `y0:((num->B->bool)#(num->B->bool)->bool)`] THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    MATCH_MP_TAC TENSOR_NOT_FIELD_ORBIT_NORM THEN EXISTS_TAC `\i.
        finite_adele_map (ring_of_integers (l:B ring),l) I ((b:num->B) i)
        (w:B->bool)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

the_interface := basechangenorm_saved_interface;;
