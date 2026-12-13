(* ========================================================================== *)
(* Cayley-Hamilton relations of Galois representations from Frobenius power   *)
(* density. frobenius_power_dense K s H is defined for the Galois group of K *)
(* over                                                                      *)
(* its prime field (galois_group, is_frobenius_at and valuation_lies_over as  *)
(* in FLT/galrep.ml); a representation on a k-module (V,e) is a group_module  *)
(* (Library/group_cohomology.ml) and rho is a group homomorphism into         *)
(* general_linear_group k. The relation for a power of a Frobenius element    *)
(* comes from Lucas sequences (RING_LUCAS_CASSINI, RING_MATRIX_POW_LUCAS_2,   *)
(* MODULE_ENDOMORPHISM_CAYLEY_HAMILTON_POW).                                  *)
(* ========================================================================== *)

type_invention_error := false;;
needs "ANT/integral.ml";;
needs "Library/products.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "Library/vectorspaces.ml";;
needs "Algebra/primary.ml";;
needs "Algebra/artinian.ml";;
needs "Algebra/kahler.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/pidmodules.ml";;
needs "Library/linear_algebra.ml";;
needs "Library/representations.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "Library/group_cohomology.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/decomposition.ml";;
needs "FLT/galrep.ml";;
type_invention_error := true;;

let frobpowerdense_saved_interface = !the_interface;;
prioritize_num();;

(* -------------------------------------------------------------------------- *)
(* frobenius_power_dense K s H: for every element sg of the Galois group of K *)
(* over its prime field there are a prime l not in s, a valuation (v,m) of K  *)
(* over l, a Frobenius element t at (v,m) and elements g, n with ((g t^n      *)
(* g^-1) sg^-1) IN H.                                                         *)
(* -------------------------------------------------------------------------- *)

let frobenius_power_dense = new_definition
 `frobenius_power_dense (K:C ring) (s:num->bool) (H:(C->C)->bool) <=>
    !sg. sg IN group_carrier
                (galois_group(subfield_generated K {},K) I)
         ==> ?l v m t g n.
               prime l /\ ~(l IN s) /\ valuation_lies_over K (v,m) l /\
               is_frobenius_at (subfield_generated K {},K) I
                 (v,m) l t /\
               g IN group_carrier
                     (galois_group(subfield_generated K {},K) I) /\
               group_mul (galois_group(subfield_generated K {},K) I)
                (group_mul (galois_group(subfield_generated K {},K) I)
                  (group_mul
                    (galois_group(subfield_generated K {},K) I) g
                    (group_pow
                      (galois_group(subfield_generated K {},K) I)
                      t n))
                  (group_inv
                    (galois_group(subfield_generated K {},K) I) g))
                (group_inv
                  (galois_group(subfield_generated K {},K) I) sg)
               IN H`;;

(* -------------------------------------------------------------------------- *)
(* RING_LUCAS_SEQUENCE_EXISTS: general: for t and d in a ring there is a      *)
(* Lucas sequence p with p 0 = 0, p 1 = 1 and p(n + 2) = t p(n + 1) - d p(n). *)
(* -------------------------------------------------------------------------- *)

let RING_LUCAS_SEQUENCE_EXISTS = prove
 (`!(k:A ring) t d.
        ?p. p 0 = ring_0 k /\ p 1 = ring_1 k /\
            !n. p(n + 2) =
                ring_sub k (ring_mul k t (p(n + 1))) (ring_mul k d (p n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`(ring_0 k:A,ring_1 k:A)`;
    `\(x:A#A) (n:num).
       (SND x,ring_sub k (ring_mul k t (SND x)) (ring_mul k d (FST x)))`]
   num_RECURSION) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A#A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. FST((q:num->A#A) n)` THEN
  REWRITE_TAC[ARITH_RULE `n + 2 = SUC(SUC n)`; ARITH_RULE `n + 1 = SUC n`] THEN
  REWRITE_TAC[ONE] THEN ASM_REWRITE_TAC[]);;

(* -------------------------------------------------------------------------- *)
(* RING_LUCAS_CASSINI: general: such a sequence takes values in the ring and  *)
(* satisfies p(n + 1)^2 - t p(n + 1) p(n) + d p(n)^2 = d^n.                   *)
(* -------------------------------------------------------------------------- *)

let RING_LUCAS_CASSINI = prove
 (`!(k:A ring) t d p.
        t IN ring_carrier k /\ d IN ring_carrier k /\
        p 0 = ring_0 k /\ p 1 = ring_1 k /\
        (!n. p(n + 2) =
             ring_sub k (ring_mul k t (p(n + 1))) (ring_mul k d (p n)))
        ==> (!n. p n IN ring_carrier k) /\
            !n. ring_add k
                 (ring_sub k (ring_pow k (p(n + 1)) 2)
                    (ring_mul k t (ring_mul k (p(n + 1)) (p n))))
                 (ring_mul k d (ring_pow k (p n) 2)) =
                ring_pow k d n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. (p:num->A) n IN ring_carrier k /\ p(n + 1) IN ring_carrier k`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES; RING_0; RING_1];
      ASM_REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`; ADD1] THEN
      ASM_SIMP_TAC[RING_SUB; RING_MUL]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_MP_TAC(RING_RULE
     `!r t d:A.
        t IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_add r
             (ring_sub r (ring_pow r (ring_1 r) 2)
                (ring_mul r t (ring_mul r (ring_1 r) (ring_0 r))))
             (ring_mul r d (ring_pow r (ring_0 r) 2)) =
            ring_pow r d 0`) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ring_pow] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ARITH_RULE `SUC n + 1 = n + 2`; ADD1] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(RING_RULE
     `!r t d a b:A.
        t IN ring_carrier r /\ d IN ring_carrier r /\
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_add r
             (ring_sub r
               (ring_pow r (ring_sub r (ring_mul r t a) (ring_mul r d b)) 2)
               (ring_mul r t
                 (ring_mul r (ring_sub r (ring_mul r t a) (ring_mul r d b))
                   a)))
             (ring_mul r d (ring_pow r a 2)) =
            ring_mul r d
             (ring_add r
               (ring_sub r (ring_pow r a 2) (ring_mul r t (ring_mul r a b)))
               (ring_mul r d (ring_pow r b 2)))`) THEN
    ASM_REWRITE_TAC[]]);;

(* -------------------------------------------------------------------------- *)
(* RING_MATRIX_POW_LUCAS_2: general: for a 2x2 matrix m with trace t and      *)
(* determinant d, m^(n + 1) = p(n + 1) m - d p(n) I (powers in the general    *)
(* linear group), so the trace of m^(n + 1) is t p(n + 1) - 2 d p(n) and the  *)
(* determinant of m^n is d^n.                                                 *)
(* -------------------------------------------------------------------------- *)

let RING_MATRIX_POW_LUCAS_2 = prove
 (`!(k:A ring) (m:A^2^2) p.
        ring_matrix k m /\
        p 0 = ring_0 k /\ p 1 = ring_1 k /\
        (!n. p(n + 2) =
             ring_sub k (ring_mul k (ring_matrix_trace k m) (p(n + 1)))
                        (ring_mul k (ring_matrix_det k m) (p n)))
        ==> !n. (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                       ==> (group_pow (general_linear_group k) m (n + 1))$i$j =
                           ring_sub k (ring_mul k (p(n + 1)) (m$i$j))
                            (if i = j
                             then ring_mul k (ring_matrix_det k m) (p n)
                             else ring_0 k)) /\
                ring_matrix_trace k
                  (group_pow (general_linear_group k) m (n + 1)) =
                ring_sub k (ring_mul k (ring_matrix_trace k m) (p(n + 1)))
                  (ring_mul k (ring_of_num k 2)
                    (ring_mul k (ring_matrix_det k m) (p n))) /\
                ring_matrix_det k (group_pow (general_linear_group k) m n) =
                ring_pow k (ring_matrix_det k m) n`,
  let rtac = W(fun (asl,w) ->
    let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[])) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(m:A^2^2)$1$1 IN ring_carrier k /\ m$1$2 IN ring_carrier k /\
    m$2$1 IN ring_carrier k /\ m$2$2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
    ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_matrix k (group_pow (general_linear_group k) (m:A^2^2) n)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_1;
                RING_MATRIX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                       REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_add k ((m:A^2^2)$1$1) (m$2$2)`;
                 `ring_sub k (ring_mul k ((m:A^2^2)$1$1) (m$2$2))
                             (ring_mul k (m$1$2) (m$2$1))`;
                 `p:num->A`] RING_LUCAS_CASSINI) THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!n i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> (group_pow (general_linear_group k) (m:A^2^2) (n + 1))$i$j =
                ring_sub k (ring_mul k (p(n + 1)) (m$i$j))
                 (if i = j
                  then ring_mul k
                        (ring_sub k (ring_mul k (m$1$1) (m$2$2))
                                    (ring_mul k (m$1$2) (m$2$1))) (p n)
                  else ring_0 k)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN `group_pow (general_linear_group k) (m:A^2^2) (0 + 1) = m`
      SUBST1_TAC THENL
       [REWRITE_TAC[ADD_CLAUSES; num_CONV `1`; group_pow;
                    GENERAL_LINEAR_GROUP] THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL_RID];
        ALL_TAC] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[ARITH; ADD_CLAUSES] THEN rtac;
      REWRITE_TAC[ARITH_RULE `SUC n + 1 = SUC(n + 1)`; group_pow;
                  GENERAL_LINEAR_GROUP] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_MUL_2; ARITH;
                   ARITH_RULE `SUC(n + 1) = n + 2`;
                   ARITH_RULE `SUC n + 1 = n + 2`;
                   ARITH_RULE `(n + 1) + 1 = n + 2`] THEN
      REWRITE_TAC[GSYM ADD1] THEN rtac];
    ALL_TAC] THEN
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2; ARITH] THEN rtac;
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[group_pow; GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1;
                    ring_pow] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_TRACE_DET_2]]);;

(* -------------------------------------------------------------------------- *)
(* MODULE_LINEAR_COMBINATION_2_RULES: general: in a module, scalar multiples, *)
(* sums and negatives of combinations a.z + b.w are combinations of z and w   *)
(* again (a local let of MTORSION_GALOIS_QUADRATIC_OF_FROBENIUS_DENSE in      *)
(* FLT/blrfrobenius.ml, extended).                                            *)
(* -------------------------------------------------------------------------- *)

let MODULE_LINEAR_COMBINATION_2_RULES = prove
 (`!(r:A ring) (V:B group) (e:A->B->B).
       module r (V,e)
       ==> (!c a b z w.
              c IN ring_carrier r /\ a IN ring_carrier r /\
              b IN ring_carrier r /\ z IN group_carrier V /\
              w IN group_carrier V
              ==> e c (group_mul V (e a z) (e b w)) =
                  group_mul V (e (ring_mul r c a) z)
                    (e (ring_mul r c b) w)) /\
           (!a b a' b' z w.
              a IN ring_carrier r /\ b IN ring_carrier r /\
              a' IN ring_carrier r /\ b' IN ring_carrier r /\
              z IN group_carrier V /\ w IN group_carrier V
              ==> group_mul V (group_mul V (e a z) (e b w))
                              (group_mul V (e a' z) (e b' w)) =
                  group_mul V (e (ring_add r a a') z)
                    (e (ring_add r b b') w)) /\
           (!a b z w.
              a IN ring_carrier r /\ b IN ring_carrier r /\
              z IN group_carrier V /\ w IN group_carrier V
              ==> group_inv V (group_mul V (e a z) (e b w)) =
                  group_mul V (e (ring_neg r a) z) (e (ring_neg r b) w)) /\
           (!a b c z w.
              a IN ring_carrier r /\ b IN ring_carrier r /\
              c IN ring_carrier r /\ z IN group_carrier V /\
              w IN group_carrier V
              ==> group_mul V (group_mul V (e a z) (e b w)) (e c w) =
                  group_mul V (e a z) (e (ring_add r b c) w)) /\
           (!a b c z w.
              a IN ring_carrier r /\ b IN ring_carrier r /\
              c IN ring_carrier r /\ z IN group_carrier V /\
              w IN group_carrier V
              ==> group_mul V (group_mul V (e a z) (e b w)) (e c z) =
                  group_mul V (e (ring_add r a c) z) (e b w))`,
  REPEAT STRIP_TAC THEN MODULE_NORM_TAC[GROUP_INV_MUL; GROUP_INV_INV]);;

(* -------------------------------------------------------------------------- *)
(* MODULE_ENDOMORPHISM_CAYLEY_HAMILTON_POW: general: if a module endomorphism *)
(* X satisfies X^2 - tr(m) X + det(m) = 0 for a 2x2 matrix m, then X^n        *)
(* satisfies the same relation with the trace and determinant of m^n (by the  *)
(* Lucas sequence of tr(m) and det(m)).                                       *)
(* -------------------------------------------------------------------------- *)

let MODULE_ENDOMORPHISM_CAYLEY_HAMILTON_POW = prove
 (`!(k:A ring) (V:B group) (e:A->B->B) (X:B->B) (m:A^2^2).
        module k (V,e) /\ module_homomorphism k ((V,e),(V,e)) X /\
        ring_matrix k m /\
        (!y. y IN group_carrier V
             ==> group_mul V
                  (group_div V (X(X y)) (e (ring_matrix_trace k m) (X y)))
                  (e (ring_matrix_det k m) y) = group_id V)
        ==> !n y. y IN group_carrier V
                  ==> group_mul V
                       (group_div V (ITER n X (ITER n X y))
                          (e (ring_matrix_trace k
                                (group_pow (general_linear_group k) m n))
                             (ITER n X y)))
                       (e (ring_matrix_det k
                             (group_pow (general_linear_group k) m n)) y) =
                      group_id V`,
  let rtac = W(fun (asl,w) ->
    let th = RING_RULE w in
    MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_REWRITE_TAC[])) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ch")))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP MODULE_LINEAR_COMBINATION_2_RULES) THEN
  SUBGOAL_THEN
   `!a x. a IN ring_carrier (k:A ring) /\ x IN group_carrier V
          ==> (e:A->B->B) a x IN group_carrier V`
  ASSUME_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `t = ring_matrix_trace k (m:A^2^2)` THEN
  ABBREV_TAC `d = ring_matrix_det k (m:A^2^2)` THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k /\ (d:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t"; "d"] THEN
    REWRITE_TAC[ring_matrix_trace; RING_SUM; RING_MATRIX_DET];
    ALL_TAC] THEN
  MP_TAC(ASSUME `module_homomorphism (k:A ring) ((V,(e:A->B->B)),(V,e))
                    (X:B->B)`) THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!n z. z IN group_carrier V ==> ITER n (X:B->B) z IN group_carrier V`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier V
        ==> (X:B->B)(X z) =
            group_mul V ((e:A->B->B) t (X z)) (e (ring_neg k d) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    USE_THEN "ch" (fun th ->
      MP_TAC(MP (SPEC `z:B` th) (ASSUME `(z:B) IN group_carrier V`))) THEN
    SUBGOAL_THEN
     `group_div V ((X:B->B)(X z))
        (group_mul V ((e:A->B->B) t (X z)) (e (ring_neg k d) z)) =
      group_mul V (group_div V (X(X z)) (e t (X z))) (e d z)`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[group_div] THEN
      MODULE_NORM_TAC[GROUP_INV_MUL; GROUP_INV_INV];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`V:B group`; `(X:B->B)(X z)`;
                   `group_mul V ((e:A->B->B) t ((X:B->B) z))
                      (e (ring_neg (k:A ring) d) z)`]
      GROUP_DIV_EQ_ID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b z. a IN ring_carrier (k:A ring) /\ b IN ring_carrier k /\
            z IN group_carrier V
            ==> (X:B->B)(group_mul V ((e:A->B->B) a (X z)) (e b z)) =
                group_mul V (e (ring_add k (ring_mul k a t) b) (X z))
                  (e (ring_neg k (ring_mul k a d)) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG] THEN
    ASM_SIMP_TAC[RING_NEG; RING_MUL; RING_ADD] THEN
    BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN rtac;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`; `d:A`] RING_LUCAS_SEQUENCE_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`; `d:A`; `p:num->A`]
    RING_LUCAS_CASSINI) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cas")) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A^2^2`; `p:num->A`]
    RING_MATRIX_POW_LUCAS_2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n z. z IN group_carrier V
          ==> ITER (n + 1) (X:B->B) z =
              group_mul V ((e:A->B->B) ((p:num->A)(n + 1)) (X z))
                (e (ring_neg k (ring_mul k d (p n))) z)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES] THEN
      SUBGOAL_THEN `ITER 1 (X:B->B) z = X z` SUBST1_TAC THENL
       [REWRITE_TAC[num_CONV `1`; ITER]; ALL_TAC] THEN
      MODULE_ASM_SIMP_TAC[RING_MUL_RZERO; RING_NEG_0; GROUP_MUL_RID];
      REWRITE_TAC[ARITH_RULE `SUC n + 1 = SUC(n + 1)`; ITER] THEN
      ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN
      REWRITE_TAC[ARITH_RULE `SUC(n + 1) = n + 2`; GSYM ADD1] THEN
      ASM_REWRITE_TAC[ADD1] THEN
      BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN rtac];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    REWRITE_TAC[ITER; group_pow; GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MATRIX_1] THEN
    SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH] THEN
    TRANS_TAC EQ_TRANS
     `(e:A->B->B) (ring_add k
         (ring_sub k (ring_1 k) (ring_add k (ring_1 k) (ring_1 k)))
         (ring_sub k (ring_mul k (ring_1 k) (ring_1 k))
                     (ring_mul k (ring_0 k) (ring_0 k)))) y` THEN
    CONJ_TAC THENL
     [MODULE_ASM_SIMP_TAC[RING_1; RING_0; RING_ADD; RING_SUB; RING_MUL];
      SUBGOAL_THEN
       `ring_add (k:A ring)
         (ring_sub k (ring_1 k) (ring_add k (ring_1 k) (ring_1 k)))
         (ring_sub k (ring_mul k (ring_1 k) (ring_1 k))
                     (ring_mul k (ring_0 k) (ring_0 k))) = ring_0 k`
      SUBST1_TAC THENL
       [W(fun (_,w) -> MATCH_ACCEPT_TAC(RING_RULE w));
        MODULE_ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN REWRITE_TAC[ADD1] THEN
  ASM_SIMP_TAC[] THEN
  DEEP_ASM_SIMP_TAC[group_div; RING_NEG; RING_MUL; RING_ADD; RING_SUB;
                    RING_OF_NUM; RING_POW] THEN
  SUBGOAL_THEN
   `!c1 c2. c1 = ring_0 k /\ c2 = ring_0 k
            ==> group_mul V ((e:A->B->B) c1 ((X:B->B) y)) (e c2 y) =
                group_id V`
  MATCH_MP_TAC THENL [MODULE_ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID];
                      ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow k d (n + 1) = ring_mul k d (ring_pow k (d:A) n)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM ADD1; ring_pow]; ALL_TAC] THEN
  USE_THEN "cas" (fun th -> REWRITE_TAC[GSYM(SPEC `n:num` th)]) THEN
  CONJ_TAC THEN rtac);;

(* -------------------------------------------------------------------------- *)
(* GENERAL_LINEAR_GROUP_TRACE_DET_CONJUGATE: general: trace and determinant   *)
(* are invariant under conjugation in the general linear group (a local let   *)
(* of MTORSION_GALOIS_QUADRATIC_OF_FROBENIUS_DENSE in FLT/blrfrobenius.ml).   *)
(* -------------------------------------------------------------------------- *)

let GENERAL_LINEAR_GROUP_TRACE_DET_CONJUGATE = prove
 (`!(k:K ring) (X:K^N^N) Y.
     X IN group_carrier(general_linear_group k) /\
     Y IN group_carrier(general_linear_group k)
     ==> ring_matrix_trace k
           (group_mul (general_linear_group k) X
              (group_mul (general_linear_group k) Y
                 (group_inv (general_linear_group k) X))) =
         ring_matrix_trace k Y /\
         ring_matrix_det k
           (group_mul (general_linear_group k) X
              (group_mul (general_linear_group k) Y
                 (group_inv (general_linear_group k) X))) =
         ring_matrix_det k Y`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_TRACE_CONJUGATE];
    ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_MUL; RING_MATRIX_INV;
                 RING_MATRIX_DET_INV] THEN
    TRANS_TAC EQ_TRANS
     `ring_mul k (ring_matrix_det k (Y:K^N^N))
        (ring_mul k (ring_matrix_det k (X:K^N^N))
           (ring_inv k (ring_matrix_det k X)))` THEN
    CONJ_TAC THENL
     [W(fun (_,w) -> MP_TAC(RING_RULE w)) THEN
      ASM_SIMP_TAC[RING_INV; RING_MATRIX_DET];
      ASM_SIMP_TAC[RING_MUL_RINV; RING_MUL_RID; RING_MATRIX_DET]]]);;

(* -------------------------------------------------------------------------- *)
(* REPRESENTATION_CAYLEY_HAMILTON_OF_FROBENIUS_POWER_DENSE: let rhoV be a     *)
(* representation of the Galois group G of K on a k-module V (group_module)   *)
(* and rho : G -> GL_2(k) a group homomorphism. If every Frobenius element t  *)
(* at a prime l outside s satisfies rhoV(t)^2 - tr(rho t) rhoV(t) + det(rho   *)
(* t) = 0 on V, and the Frobenius powers are dense for the common kernel of   *)
(* rho and rhoV, then every sg in G satisfies the same relation. K is any    *)
(* ring here.                                                                *)
(* -------------------------------------------------------------------------- *)

let REPRESENTATION_CAYLEY_HAMILTON_OF_FROBENIUS_POWER_DENSE = prove
 (`!(K:C ring) (k:A ring) (V:B group) (e:A->B->B) (rhoV:(C->C)->B->B)
    (rho:(C->C)->A^2^2) (s:num->bool) sg.
        group_module k (galois_group(subfield_generated K {},K) I)
          (V,e) rhoV /\
        group_homomorphism
          (galois_group(subfield_generated K {},K) I,
           general_linear_group k) rho /\
        (!l v m t.
            prime l /\ ~(l IN s) /\ valuation_lies_over K (v,m) l /\
            is_frobenius_at (subfield_generated K {},K) I (v,m) l t
            ==> !y. y IN group_carrier V
                    ==> group_mul V
                         (group_div V (rhoV t (rhoV t y))
                            (e (ring_matrix_trace k (rho t)) (rhoV t y)))
                         (e (ring_matrix_det k (rho t)) y) = group_id V) /\
        frobenius_power_dense K s
          {g | g IN group_carrier
                      (galois_group(subfield_generated K {},K) I) /\
               rho g = group_id(general_linear_group k) /\
               !y. y IN group_carrier V ==> rhoV g y = y} /\
        sg IN group_carrier(galois_group(subfield_generated K {},K) I)
        ==> !y. y IN group_carrier V
                ==> group_mul V
                     (group_div V (rhoV sg (rhoV sg y))
                        (e (ring_matrix_trace k (rho sg)) (rhoV sg y)))
                     (e (ring_matrix_det k (rho sg)) y) = group_id V`,
  let hasc c th =
    can (find_term (fun t -> is_const t && fst(dest_const t) = c))
        (concl th) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `G = galois_group(subfield_generated K {},K) (I:C->C)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "ch")
      (CONJUNCTS_THEN2 (LABEL_TAC "dense") ASSUME_TAC)))) THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REMOVE_THEN "dense" (MP_TAC o SPEC `sg:C->C` o
    REWRITE_RULE[frobenius_power_dense]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`l:num`; `v:C->bool`; `m:C->bool`; `t:C->C`; `g:C->C`; `n:num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(t:C->C) IN group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [is_frobenius_at] o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "is_frobenius_at" with Failure _ -> false)) THEN
    SIMP_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[FST] o
    GEN_REWRITE_RULE I [group_module]) THEN
  SUBGOAL_THEN
   `(!g z. g IN group_carrier G /\ z IN group_carrier V
           ==> (rhoV:(C->C)->B->B) g z IN group_carrier V) /\
    (!z. z IN group_carrier V ==> (rhoV:(C->C)->B->B) (group_id G) z = z)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_action G (group_carrier V) (rhoV:(C->C)->B->B)` THEN
    SIMP_TAC[group_action];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!w. w IN group_carrier G
         ==> (rho:(C->C)->A^2^2) w IN
             group_carrier(general_linear_group k)) /\
    (!w1 w2. w1 IN group_carrier G /\ w2 IN group_carrier G
             ==> (rho:(C->C)->A^2^2) (group_mul G w1 w2) =
                 group_mul (general_linear_group k) (rho w1) (rho w2)) /\
    (!w. w IN group_carrier G
         ==> (rho:(C->C)->A^2^2) (group_inv G w) =
             group_inv (general_linear_group k) (rho w)) /\
    (!w j. w IN group_carrier G
           ==> (rho:(C->C)->A^2^2) (group_pow G w j) =
               group_pow (general_linear_group k) (rho w) j)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism (G,general_linear_group k) (rho:(C->C)->A^2^2)` THEN
    DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP GROUP_HOMOMORPHISM_POW th) THEN
      MP_TAC th) THEN
    SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = group_mul G (group_mul G (group_mul G g (group_pow G t n))
          (group_inv G g)) (group_inv G sg):C->C` THEN
  SUBGOAL_THEN
   `group_mul G h sg =
    group_mul G g (group_mul G (group_pow G t n) (group_inv G g)):C->C`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GSYM GROUP_MUL_ASSOC;
                      GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN group_carrier V
        ==> (rhoV:(C->C)->B->B) sg (rhoV g z) =
            rhoV g (rhoV (group_pow G t n) z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `(rhoV:(C->C)->B->B) h (rhoV sg (rhoV g z))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:(C->C)group`; `group_carrier V:B->bool`;
                   `rhoV:(C->C)->B->B`; `h:C->C`; `sg:C->C`;
                   `(rhoV:(C->C)->B->B) g z`] GROUP_ACTION_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `group_mul G h (sg:C->C)`)) THEN
    MP_TAC(ISPECL [`G:(C->C)group`; `group_carrier V:B->bool`;
                   `rhoV:(C->C)->B->B`;
                   `group_mul G g (group_mul G (group_pow G t n)
                      (group_inv G g)):C->C`; `g:C->C`; `z:B`]
      GROUP_ACTION_MUL) THEN
    ANTS_TAC THENL [DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
                    DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`G:(C->C)group`; `group_carrier V:B->bool`;
                   `rhoV:(C->C)->B->B`; `g:C->C`; `group_pow G (t:C->C) n`;
                   `z:B`] GROUP_ACTION_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GSYM GROUP_MUL_ASSOC;
                      GROUP_MUL_LINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j z. z IN group_carrier V
          ==> (rhoV:(C->C)->B->B) (group_pow G t j) z = ITER j (rhoV t) z`
  (LABEL_TAC "it") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER; group_pow] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_ACTION_MUL THEN
    EXISTS_TAC `group_carrier V:B->bool` THEN ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  ABBREV_TAC `y = (rhoV:(C->C)->B->B) (group_inv G g) x` THEN
  SUBGOAL_THEN `(y:B) IN group_carrier V` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `x = (rhoV:(C->C)->B->B) g y` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN
    MP_TAC(ISPECL [`G:(C->C)group`; `group_carrier V:B->bool`;
                   `rhoV:(C->C)->B->B`; `g:C->C`; `group_inv G (g:C->C)`;
                   `x:B`] GROUP_ACTION_MUL) THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:(C->C)->A^2^2) sg =
    group_mul (general_linear_group k) (rho g)
     (group_mul (general_linear_group k)
       (group_pow (general_linear_group k) (rho t) n)
       (group_inv (general_linear_group k) (rho g)))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `rho:(C->C)->A^2^2` o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `group_mul G h (sg:C->C)`)) THEN
    DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; GROUP_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `rho(g:C->C):A^2^2`;
                 `group_pow (general_linear_group k)
                    ((rho:(C->C)->A^2^2) t) n`]
    GENERAL_LINEAR_GROUP_TRACE_DET_CONJUGATE) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `V:B group`; `e:A->B->B`;
                 `(rhoV:(C->C)->B->B) t`; `(rho:(C->C)->A^2^2) t`]
    MODULE_ENDOMORPHISM_CAYLEY_HAMILTON_POW) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `module_homomorphism (k:A ring) ((V,(e:A->B->B)),(V,e))
        ((rhoV:(C->C)->B->B) t)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix k ((rho:(C->C)->A^2^2) t)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(rho:(C->C)->A^2^2) t IN
                    group_carrier(general_linear_group k)` MP_TAC THENL
       [ASM_SIMP_TAC[];
        REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ch" (MP_TAC o SPECL [`l:num`; `v:C->bool`; `m:C->bool`;
                                      `t:C->C`]) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `y:B`])] THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `w = ITER n ((rhoV:(C->C)->B->B) t) y` THEN
  SUBGOAL_THEN
   `(w:B) IN group_carrier V /\
    ITER n ((rhoV:(C->C)->B->B) t) w IN group_carrier V`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!j z. z IN group_carrier V
            ==> ITER j ((rhoV:(C->C)->B->B) t) z IN group_carrier V`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    EXPAND_TAC "w" THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    REWRITE_RULE[module_homomorphism; group_homomorphism; SUBSET;
                 FORALL_IN_IMAGE] o
    C MP (ASSUME `(g:C->C) IN group_carrier G`) o SPEC `g:C->C` o check
    (hasc "module_homomorphism")) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a z. a IN ring_carrier (k:A ring) /\ z IN group_carrier V
          ==> (e:A->B->B) a z IN group_carrier V`
  ASSUME_TAC THENL [MODULE_ASM_SIMP_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `(rhoV:(C->C)->B->B) g
     (group_mul V
       (group_div V (ITER n (rhoV t) w)
         ((e:A->B->B)
           (ring_matrix_trace k
             (group_pow (general_linear_group k)
               ((rho:(C->C)->A^2^2) t) n)) w))
       (e (ring_matrix_det k
            (group_pow (general_linear_group k) (rho t) n)) y))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[group_div] THEN
    DEEP_ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW; RING_MATRIX_DET;
                      ring_matrix_trace; RING_SUM];
    ASM_REWRITE_TAC[]]);;

the_interface := frobpowerdense_saved_interface;;
