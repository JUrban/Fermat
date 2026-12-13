(* ========================================================================= *)
(* Convolution kernels on a framed group: a group G framed by A and B (G =   *)
(* A x B in the sense of group_frame, as for adelic GL2 over the infinite    *)
(* and finite adeles). For h invariant under the level elements,             *)
(* convolution kernels with a cut function are integrals of slices of h for  *)
(* the projected measure nu (the pushforward along p of the Haar measure     *)
(* restricted to a slab), and nu inherits left and right invariance and the  *)
(* anti-involution and inversion symmetries from G. The Gelfand trick is     *)
(* proved for any measure preserved by theta and by inversion, so nu is not  *)
(* shown to be a Haar measure. General lemmas are top-level theorems.        *)
(*                                                                           *)
(* New definition: group_frame. No overloads or infix. Numeral priority:     *)
(* the interface is saved right after the needs block, the real priority     *)
(* is pinned, and the saved interface is restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 26 theorems of this file are kept.  *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/ring_groups.ml";;
needs "Library/modules.ml";;
needs "Library/matrix_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "Library/tensor.ml";;
needs "Algebra/localization.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/primes.ml";;
needs "Algebra/completion.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/rstc.ml";;
needs "Library/dickson.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/vectorspaces.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/rational_field.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/convantiinvol.ml";;

let convslabhaar_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* A frame of a group G over groups A and B: homomorphisms p : G -> A,       *)
(* q : G -> B, i : A -> G, j : B -> G with                                   *)
(* p o i = id, q o i = 1, p o j = 1, q o j = id, and x determined in G by    *)
(* p x and q x.                                                              *)
(* ------------------------------------------------------------------------- *)

let group_frame = new_definition
 `group_frame (G:C group) (A:A group) (B:B group) (p:C->A) (q:C->B)
              (i:A->C) (j:B->C) <=>
    group_homomorphism(G,A) p /\ group_homomorphism(G,B) q /\
    group_homomorphism(A,G) i /\ group_homomorphism(B,G) j /\
    (!a. a IN group_carrier A ==> p(i a) = a /\ q(i a) = group_id B) /\
    (!b. b IN group_carrier B ==> p(j b) = group_id A /\ q(j b) = b) /\
    (!x y. x IN group_carrier G /\ y IN group_carrier G /\
           p x = p y /\ q x = q y ==> x = y)`;;

(* ------------------------------------------------------------------------- *)
(* Every u in G is i(p u) * j(q u).                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_EQ_MUL = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j u.
        group_frame G A B p q i j /\ u IN group_carrier G
        ==> u = group_mul G (i(p u)) (j(q u))`,
  REWRITE_TAC[group_frame; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The carrier, identity and inverse clauses of the four maps.               *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_CLAUSES = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j.
        group_frame G A B p q i j
        ==> (!x. x IN group_carrier G ==> p x IN group_carrier A) /\
            (!x. x IN group_carrier G ==> q x IN group_carrier B) /\
            (!a. a IN group_carrier A ==> i a IN group_carrier G) /\
            (!b. b IN group_carrier B ==> j b IN group_carrier G) /\
            p(group_id G) = group_id A /\ q(group_id G) = group_id B /\
            i(group_id A) = group_id G /\ j(group_id B) = group_id G /\
            (!x. x IN group_carrier G
                 ==> p(group_inv G x) = group_inv A (p x) /\
                     q(group_inv G x) = group_inv B (q x)) /\
            (!a. a IN group_carrier A ==> i(group_inv A a) = group_inv G (i
              a)) /\
            (!b. b IN group_carrier B ==> j(group_inv B b) = group_inv G (j
              b)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> p(group_mul G x y) = group_mul A (p x) (p y) /\
                       q(group_mul G x y) = group_mul B (q x) (q y)) /\
            (!a b. a IN group_carrier A /\ b IN group_carrier A
                   ==> i(group_mul A a b) = group_mul G (i a) (i b)) /\
            (!a b. a IN group_carrier B /\ b IN group_carrier B
                   ==> j(group_mul B a b) = group_mul G (j a) (j b)) /\
            (!a. a IN group_carrier A ==> p(i a) = a /\ q(i a) = group_id B) /\
            (!b. b IN group_carrier B ==> p(j b) = group_id A /\ q(j b) = b)`,
  REWRITE_TAC[group_frame; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The images of i and j commute.                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_COMM = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j a b.
        group_frame G A B p q i j /\
        a IN group_carrier A /\ b IN group_carrier B
        ==> group_mul G (i a) (j b) = group_mul G (j b) (i a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  UNDISCH_TAC `group_frame (G:C group) (A:A group) (B:B group) p q i j` THEN
  REWRITE_TAC[group_frame] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by i a does not change q, by j b does not change p.        *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_MUL_I_J = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j a b y.
        group_frame G A B p q i j /\
        a IN group_carrier A /\ b IN group_carrier B /\ y IN group_carrier G
        ==> q(group_mul G (i a) y) = q y /\ q(group_mul G y (i a)) = q y /\
            p(group_mul G (j b) y) = p y /\ p(group_mul G y (j b)) = p y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The p and q parts of (j(q u) * y)^-1 * u.                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_INV_MUL = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j u y.
        group_frame G A B p q i j /\
        u IN group_carrier G /\ y IN group_carrier G
        ==> q(group_mul G (group_inv G (group_mul G (j(q u)) y)) u) =
            group_inv B (q y) /\
            p(group_mul G (group_inv G (group_mul G (j(q u)) y)) u) =
            group_mul A (group_inv A (p y)) (p u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  SUBGOAL_THEN `(q:C->B) u IN group_carrier B /\
                (j:B->C)(q u) IN group_carrier G` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL] THEN
  ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GSYM GROUP_MUL_ASSOC;
               GROUP_INV; GROUP_MUL_LINV]);;

(* ------------------------------------------------------------------------- *)
(* For h invariant under left multiplication by the level elements           *)
(* (p v = 1, q v in u), h(y^-1 x) is a slice value when q y is in u.         *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_LEVEL_INV_MUL = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool) (h:C->D) y x.
        group_frame G A B p q i j /\
        (!v z. v IN group_carrier G /\ p v = group_id A /\ q v IN u /\
               z IN group_carrier G
               ==> h(group_mul G v z) = h z) /\
        y IN group_carrier G /\ q y IN u /\ x IN group_carrier G
        ==> h(group_mul G (group_inv G y) x) =
            h(group_mul G (i(group_mul A (group_inv A (p y)) (p x))) (j(q x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hL") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  SUBGOAL_THEN
   `(p:C->A) y IN group_carrier A /\ p x IN group_carrier A /\
    (q:C->B) x IN group_carrier B /\ q y IN group_carrier B`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(i:A->C)(p(y:C)) IN group_carrier G /\ i(p(x:C)) IN group_carrier G /\
    (j:B->C)(q x) IN group_carrier G /\ j(q y) IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G y) (x:C) IN group_carrier G /\
    p(group_mul G (group_inv G y) x) =
    group_mul A (group_inv A ((p:C->A) y)) (p x) /\
    q(group_mul G (group_inv G y) x) =
    group_mul B (group_inv B ((q:C->B) y)) (q x) /\
    group_mul G (i(group_mul A (group_inv A ((p:C->A) y)) (p x)))
      ((j:B->C)(q x)) IN group_carrier G /\
    p(group_mul G (i(group_mul A (group_inv A ((p:C->A) y)) (p x)))
      ((j:B->C)(q x))) = group_mul A (group_inv A (p y)) (p x) /\
    q(group_mul G (i(group_mul A (group_inv A ((p:C->A) y)) (p x)))
      ((j:B->C)(q x))) = q x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `z = group_mul G (group_inv G y) (x:C)` THEN
  ABBREV_TAC `w = group_mul G (i(group_mul A (group_inv A ((p:C->A) y)) (p x)))
                    ((j:B->C)(q(x:C)))` THEN
  REMOVE_THEN "hL" (MP_TAC o SPECL [`group_mul G (w:C) (group_inv G z)`;
    `z:C`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_RINV] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV] THEN
    ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV; GROUP_MUL_RINV;
                 GROUP_MUL_LID];
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                 GROUP_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* For h invariant under right multiplication by the level elements,         *)
(* h(j(q x) * y) is a slice value when q y is in u.                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_LEVEL_J_MUL = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool) (h:C->D) y x.
        group_frame G A B p q i j /\
        (!v z. v IN group_carrier G /\ p v = group_id A /\ q v IN u /\
               z IN group_carrier G
               ==> h(group_mul G z v) = h z) /\
        y IN group_carrier G /\ q y IN u /\ x IN group_carrier G
        ==> h(group_mul G (j(q x)) y) = h(group_mul G (i(p y)) (j(q x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hR") STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  SUBGOAL_THEN
   `(p:C->A) y IN group_carrier A /\ (q:C->B) x IN group_carrier B /\
    q y IN group_carrier B`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "hR" (MP_TAC o SPECL
   [`(j:B->C)(q(y:C))`;
     `group_mul G ((i:A->C)(p(y:C))) ((j:B->C)(q(x:C)))`]) THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`; `q:C->B`;
                 `i:A->C`; `j:B->C`; `y:C`] GROUP_FRAME_EQ_MUL) THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`; `q:C->B`;
                 `i:A->C`; `j:B->C`; `(p:C->A) y`; `(q:C->B) x`]
         GROUP_FRAME_COMM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The convolution kernel with the cut of fa on the left is the              *)
(* integral of fa against slices of h for the projected measure nu.          *)
(* Local let: the integral over a restricted measure as the integral of      *)
(* the zero extension, a copy of the theorem of torusfe.ml (not in the       *)
(* needs closure).                                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_CONV_KER_CUT_LEFT =
  let MEASURE_INTEGRAL_RESTRICT = prove
   (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
          e IN measure_sets m
          ==> (measure_integrable (restrict_measure m e) g <=>
               measure_integrable m (\x. if x IN e then g x else vec 0)) /\
              measure_integral (restrict_measure m e) g =
              measure_integral m (\x. if x IN e then g x else vec 0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[measure_integrable; measure_integral] THEN
    ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT;
      MEASURE_REAL_INTEGRAL_RESTRICT]) in
  prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool)
    (m:C measure_space) (fa:A->complex) (h:C->complex) x.
        group_frame G A B p q i j /\
        measure_carrier m = group_carrier G /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m /\
        (!v z. v IN group_carrier G /\ p v = group_id A /\ q v IN u /\
               z IN group_carrier G
               ==> h(group_mul G v z) = h z) /\
        x IN group_carrier G
        ==> measure_integral m
              (\y. (if q y IN u then fa(p y) else Cx(&0)) *
                   h(group_mul G (group_inv G y) x)) =
            measure_integral
              (pushforward_measure p (group_carrier A)
                (restrict_measure m {y | y IN group_carrier G /\ q y IN u}))
              (\a. fa a *
                   h(group_mul G (i(group_mul A (group_inv A a) (p x)))
                       (j(q x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hL")
     ASSUME_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  MP_TAC(ISPECL
   [`p:C->A`; `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`;
    `\a. (fa:A->complex) a *
         (h:C->complex)(group_mul G (i(group_mul A (group_inv A a)
            ((p:C->A) x))) ((j:B->C)(q(x:C))))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`m:C measure_space`; `{y | y IN group_carrier G /\ (q:C->B) y IN u}`;
    rand(rand w)] MEASURE_INTEGRAL_RESTRICT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  W(fun (asl,w) -> let l,r = dest_eq w in
    MP_TAC(ISPECL [`m:C measure_space`; rand l;
      rand r] MEASURE_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC GROUP_FRAME_LEVEL_INV_MUL THEN
  MAP_EVERY EXISTS_TAC [`B:B group`; `u:B->bool`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The convolution kernel with the cut of fa on the right, in slice form     *)
(* for nu. Local let: as for GROUP_FRAME_CONV_KER_CUT_LEFT above.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_CONV_KER_CUT_RIGHT =
  let MEASURE_INTEGRAL_RESTRICT = prove
   (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
          e IN measure_sets m
          ==> (measure_integrable (restrict_measure m e) g <=>
               measure_integrable m (\x. if x IN e then g x else vec 0)) /\
              measure_integral (restrict_measure m e) g =
              measure_integral m (\x. if x IN e then g x else vec 0)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[measure_integrable; measure_integral] THEN
    ASM_SIMP_TAC[COND_COMPONENT; VEC_COMPONENT;
      MEASURE_REAL_INTEGRAL_RESTRICT]) in
  prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool)
    (m:C measure_space) (fa:A->complex) (h:C->complex) x.
        group_frame G A B p q i j /\
        measure_carrier m = group_carrier G /\
        left_invariant_measure G m /\ u subgroup_of B /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m /\
        (!v z. v IN group_carrier G /\ p v = group_id A /\ q v IN u /\
               z IN group_carrier G
               ==> h(group_mul G z v) = h z) /\
        x IN group_carrier G
        ==> measure_integral m
              (\y. h y *
                   (if q(group_mul G (group_inv G y) x) IN u
                    then fa(p(group_mul G (group_inv G y) x)) else Cx(&0))) =
            measure_integral
              (pushforward_measure p (group_carrier A)
                (restrict_measure m {y | y IN group_carrier G /\ q y IN u}))
              (\a. h(group_mul G (i a) (j(q x))) *
                   fa(group_mul A (group_inv A a) (p x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hR")
     ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`G:C group`; `m:C measure_space`; `(j:B->C)(q(x:C))`; rand(lhs w)]
   GRP_LINV_INTEGRAL)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`p:C->A`; `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`;
    `\a. (h:C->complex)(group_mul G ((i:A->C) a) ((j:B->C)(q(x:C)))) *
         (fa:A->complex)(group_mul A (group_inv A a) ((p:C->A) x))`]
   MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`m:C measure_space`; `{y | y IN group_carrier G /\ (q:C->B) y IN u}`;
    rand(rand w)] MEASURE_INTEGRAL_RESTRICT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  W(fun (asl,w) -> let l,r = dest_eq w in
    MP_TAC(ISPECL [`m:C measure_space`; rand l;
      rand r] MEASURE_INTEGRAL_EQ_ON)) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`; `q:C->B`;
                 `i:A->C`; `j:B->C`; `x:C`; `y:C`] GROUP_FRAME_INV_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `group_inv B ((q:C->B) y) IN u <=> q y IN u` SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_INV; GROUP_INV_INV]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC GROUP_FRAME_LEVEL_J_MUL THEN
  MAP_EVERY EXISTS_TAC [`A:A group`; `B:B group`; `u:B->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For h invariant on both sides under the level elements, the kernels       *)
(* of (cut fa, h) and (h, cut fa) agree when the slice kernels for nu        *)
(* agree.                                                                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_CONV_KER_CUT_COMM = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool)
    (m:C measure_space) (fa:A->complex) (h:C->complex) x.
        group_frame G A B p q i j /\
        measure_carrier m = group_carrier G /\
        left_invariant_measure G m /\ u subgroup_of B /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m /\
        (!v z. v IN group_carrier G /\ p v = group_id A /\ q v IN u /\
               z IN group_carrier G
               ==> h(group_mul G v z) = h z) /\
        (!v z. v IN group_carrier G /\ p v = group_id A /\ q v IN u /\
               z IN group_carrier G
               ==> h(group_mul G z v) = h z) /\
        (!x. x IN group_carrier G
             ==> measure_integral
                   (pushforward_measure p (group_carrier A)
                     (restrict_measure m
                       {y | y IN group_carrier G /\ q y IN u}))
                   (\a. fa a *
                        h(group_mul G (i(group_mul A (group_inv A a) (p x)))
                            (j(q x)))) =
                 measure_integral
                   (pushforward_measure p (group_carrier A)
                     (restrict_measure m
                       {y | y IN group_carrier G /\ q y IN u}))
                   (\a. h(group_mul G (i a) (j(q x))) *
                        fa(group_mul A (group_inv A a) (p x)))) /\
        x IN group_carrier G
        ==> measure_integral m
              (\y. (if q y IN u then fa(p y) else Cx(&0)) *
                   h(group_mul G (group_inv G y) x)) =
            measure_integral m
              (\y. h y *
                   (if q(group_mul G (group_inv G y) x) IN u
                    then fa(p(group_mul G (group_inv G y) x)) else Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`; `q:C->B`;
                 `i:A->C`; `j:B->C`; `u:B->bool`; `m:C measure_space`;
                 `fa:A->complex`; `h:C->complex`; `x:C`]
         GROUP_FRAME_CONV_KER_CUT_LEFT) THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`; `q:C->B`;
                 `i:A->C`; `j:B->C`; `u:B->bool`; `m:C measure_space`;
                 `fa:A->complex`; `h:C->complex`; `x:C`]
         GROUP_FRAME_CONV_KER_CUT_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A map preserving m and a measurable set s preserves the restriction       *)
(* of m to s.                                                                *)
(* ------------------------------------------------------------------------- *)

let RESTRICT_MEASURE_PUSHFORWARD_EQ_SELF = prove
 (`!(m:A measure_space) (f:A->A) u s.
        measure_carrier m = u /\ (!x. x IN u ==> f x IN u) /\
        pushforward_measure f u m = m /\ s IN measure_sets m /\
        (!x. x IN u ==> (f x IN s <=> x IN s))
        ==> pushforward_measure f s (restrict_measure m s) =
            restrict_measure m s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET u` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->A`; `u:A->bool`]
    PUSHFORWARD_MEASURE_EQ_SELF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`restrict_measure (m:A measure_space) s`; `f:A->A`;
                 `s:A->bool`] PUSHFORWARD_MEASURE_EQ_SELF) THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  X_GEN_TAC `t:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x | x IN s /\ (f:A->A) x IN t} = {x | x IN u /\ f x IN t}`
  SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN u /\ (f:A->A) x IN t} SUBSET s` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:A->bool`) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The projected measure nu (the pushforward along p of m restricted to      *)
(* the slab q y in u) is left invariant when m is.                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_NU_LEFT_INVARIANT = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool)
    (m:C measure_space).
        group_frame G A B p q i j /\ left_invariant_measure G m /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m
        ==> left_invariant_measure A
              (pushforward_measure p (group_carrier A)
                (restrict_measure m {y | y IN group_carrier G /\ q y IN u}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[left_invariant_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  ASM_SIMP_TAC[PUSHFORWARD_MEASURE; RESTRICT_MEASURE; IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:C->A`; `group_mul A (a:A)`; `\y:C. group_mul A a ((p:C->A) y)`;
    `group_carrier(A:A group)`; `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`group_mul G ((i:A->C) a)`; `p:C->A`; `\y:C. group_mul A a ((p:C->A) y)`;
    `{y | y IN group_carrier G /\ (q:C->B) y IN u}`;
    `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; GROUP_MUL; GROUP_MUL_LID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RESTRICT_MEASURE_PUSHFORWARD_EQ_SELF THEN
  EXISTS_TAC `group_carrier(G:C group)` THEN
  ASM_SIMP_TAC[GROUP_MUL; IN_ELIM_THM; GROUP_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* nu is right invariant when m is.                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_NU_RIGHT_INVARIANT = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool)
    (m:C measure_space).
        group_frame G A B p q i j /\ right_invariant_measure G m /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m
        ==> right_invariant_measure A
              (pushforward_measure p (group_carrier A)
                (restrict_measure m {y | y IN group_carrier G /\ q y IN u}))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[right_invariant_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  ASM_SIMP_TAC[PUSHFORWARD_MEASURE; RESTRICT_MEASURE; IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:C->A`; `\b. group_mul A b (a:A)`; `\y:C. group_mul A ((p:C->A) y) a`;
    `group_carrier(A:A group)`; `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; GROUP_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`\y. group_mul G y ((i:A->C) a)`; `p:C->A`;
     `\y:C. group_mul A ((p:C->A) y) a`;
    `{y | y IN group_carrier G /\ (q:C->B) y IN u}`;
    `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; GROUP_MUL; GROUP_MUL_RID];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RESTRICT_MEASURE_PUSHFORWARD_EQ_SELF THEN
  EXISTS_TAC `group_carrier(G:C group)` THEN
  ASM_SIMP_TAC[GROUP_MUL; IN_ELIM_THM; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Transfer: a map e of G preserving m and the slab, lying over a map f      *)
(* of A (f o p = p o e on the slab), gives pushforward f nu = nu.            *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_NU_PUSHFORWARD_EQ_SELF = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool)
    (m:C measure_space) (e:C->C) (f:A->A).
        group_frame G A B p q i j /\ measure_carrier m = group_carrier G /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m /\
        (!x. x IN group_carrier G ==> e x IN group_carrier G) /\
        pushforward_measure e (group_carrier G) m = m /\
        (!x. x IN group_carrier G ==> (q(e x) IN u <=> q x IN u)) /\
        (!a. a IN group_carrier A ==> f a IN group_carrier A) /\
        (!y. y IN group_carrier G /\ q y IN u ==> f(p y) = p(e y))
        ==> pushforward_measure f (group_carrier A)
              (pushforward_measure p (group_carrier A)
                (restrict_measure m {y | y IN group_carrier G /\ q y IN u})) =
            pushforward_measure p (group_carrier A)
              (restrict_measure m {y | y IN group_carrier G /\ q y IN u})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  MP_TAC(ISPECL
   [`p:C->A`; `f:A->A`; `\y:C. (f:A->A)((p:C->A) y)`;
    `group_carrier(A:A group)`; `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`e:C->C`; `p:C->A`; `\y:C. (f:A->A)((p:C->A) y)`;
    `{y | y IN group_carrier G /\ (q:C->B) y IN u}`;
    `group_carrier(A:A group)`;
    `restrict_measure (m:C measure_space)
       {y | y IN group_carrier G /\ (q:C->B) y IN u}`]
   PUSHFORWARD_MEASURE_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC RESTRICT_MEASURE_PUSHFORWARD_EQ_SELF THEN
  EXISTS_TAC `group_carrier(G:C group)` THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The convolution kernel integral is unchanged when P and Q are             *)
(* composed with an anti-involution theta preserving the left invariant      *)
(* measure m, when inversion also preserves m (no Haar hypothesis).          *)
(* ------------------------------------------------------------------------- *)

let ANTI_INVOLUTION_CONV_KER_PUSHFORWARD = prove
 (`!(G:A group) (m:A measure_space) (theta:A->A)
    (P:A->complex) (Q:A->complex) (x:A).
        left_invariant_measure G m /\
        pushforward_measure theta (group_carrier G) m = m /\
        pushforward_measure (group_inv G) (group_carrier G) m = m /\
        (!x. x IN group_carrier G ==> theta x IN group_carrier G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> theta(group_mul G x y) = group_mul G (theta y) (theta x)) /\
        (!x. x IN group_carrier G ==> theta(theta x) = x) /\
        x IN group_carrier G
        ==> measure_integral m
              (\y. P y * Q(group_mul G (group_inv G y) (theta x))) =
            measure_integral m
              (\y. Q(theta y) * P(theta(group_mul G (group_inv G y) x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC
  THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `theta:A->A`] ANTI_INVOLUTION_GROUP_ID_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`theta:A->A`; `group_carrier (G:A group)`; `m:A measure_space`;
    `\y:A. (P:A->complex) y * (Q:A->complex)(group_mul G (group_inv G y)
                                              ((theta:A->A) x))`]
    MEASURE_INTEGRAL_PUSHFORWARD_EQ_SELF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`group_inv (G:A group)`; `group_carrier (G:A group)`;
    `m:A measure_space`;
    `\z:A. (P:A->complex) ((theta:A->A) z) *
           (Q:A->complex)(group_mul G (group_inv G (theta z)) (theta x))`]
    MEASURE_INTEGRAL_PUSHFORWARD_EQ_SELF) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `group_inv G (x:A)`;
    `\w:A. (P:A->complex) ((theta:A->A) (group_inv G w)) *
           (Q:A->complex)(group_mul G (group_inv G (theta (group_inv G w)))
                                      (theta x))`]
    GRP_LINV_INTEGRAL) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  X_GEN_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_INV_MUL; GROUP_INV_INV] THEN
  ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
               GROUP_MUL_RID] THEN
  REWRITE_TAC[COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The Gelfand trick for a measure preserved by theta and by inversion:      *)
(* if theta x is conjugate to x by an element of S and P, Q are              *)
(* S-conjugation invariant, the kernels of (P,Q) and (Q,P) agree.            *)
(* ------------------------------------------------------------------------- *)

let ANTI_INVOLUTION_CONV_KER_COMM_PUSHFORWARD = prove
 (`!(G:A group) (m:A measure_space) (theta:A->A) (S:A->bool)
    (P:A->complex) (Q:A->complex) (x:A).
        left_invariant_measure G m /\ right_invariant_measure G m /\
        pushforward_measure theta (group_carrier G) m = m /\
        pushforward_measure (group_inv G) (group_carrier G) m = m /\
        (!x. x IN group_carrier G ==> theta x IN group_carrier G) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> theta(group_mul G x y) = group_mul G (theta y) (theta x)) /\
        (!x. x IN group_carrier G ==> theta(theta x) = x) /\
        S SUBSET group_carrier G /\
        (!x. x IN group_carrier G
             ==> ?k. k IN S /\
                     theta x = group_mul G (group_mul G k x) (group_inv G k)) /\
        (!k y. k IN S /\ y IN group_carrier G
               ==> P(group_mul G (group_mul G k y) (group_inv G k)) = P y) /\
        (!k y. k IN S /\ y IN group_carrier G
               ==> Q(group_mul G (group_mul G k y) (group_inv G k)) = Q y) /\
        x IN group_carrier G
        ==> measure_integral m (\y. P y * Q(group_mul G (group_inv G y) x)) =
            measure_integral m (\y. Q y * P(group_mul G (group_inv G y) x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC
  THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:A. y IN group_carrier G ==> (P:A->complex)(theta y) = P y) /\
    (!y:A. y IN group_carrier G ==> (Q:A->complex)(theta y) = Q y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `S:A->bool`)) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th))))
      then MP_TAC(MP (SPEC `y:A` th) (ASSUME `(y:A) IN group_carrier G`))
      else failwith "no") THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `S:A->bool`)) (concl th) &&
      is_exists(rand(snd(strip_forall(concl th))))
      then MP_TAC(MP (SPEC `x:A` th) (ASSUME `(x:A) IN group_carrier G`))
      else failwith "no") THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(k:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `P:A->complex`;
                 `Q:A->complex`; `k:A`; `x:A`] CONV_KER_CONJ_INVARIANT) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `(theta:A->A) x`)) THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`;
                 `theta:A->A`; `P:A->complex`; `Q:A->complex`; `x:A`]
    ANTI_INVOLUTION_CONV_KER_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  X_GEN_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]);;

(* ------------------------------------------------------------------------- *)
(* For P and Q invariant under conjugation by the place images, the          *)
(* kernels of (P,Q) and (Q,P) agree for a left and right invariant           *)
(* measure preserved by arch_theta and by inversion.                         *)
(* ------------------------------------------------------------------------- *)

let ARCH_PLACE_INVARIANT_CONV_KER_COMM_PUSHFORWARD = prove
 (`!(k:A ring) (m:(((A->complex)->complex)^2^2)measure_space)
    (P:((A->complex)->complex)^2^2->complex)
    (Q:((A->complex)->complex)^2^2->complex) x.
        number_field k /\
        left_invariant_measure
          (general_linear_group(infinite_adele_ring k)) m /\
        right_invariant_measure
          (general_linear_group(infinite_adele_ring k)) m /\
        pushforward_measure (arch_theta k)
          (group_carrier(general_linear_group(infinite_adele_ring k))) m = m /\
        pushforward_measure
          (group_inv(general_linear_group(infinite_adele_ring k)))
          (group_carrier(general_linear_group(infinite_adele_ring k))) m = m /\
        (!w g y. w IN infinite_places k /\ g IN arch_row_isometry0 k w /\
                 y IN group_carrier(general_linear_group(infinite_adele_ring k))
                 ==> P(group_mul (general_linear_group(infinite_adele_ring k))
                        (group_mul (general_linear_group(infinite_adele_ring k))
                          (arch_inf_gl_incl_at k w g) y)
                        (group_inv (general_linear_group(infinite_adele_ring k))
                          (arch_inf_gl_incl_at k w g))) = P y) /\
        (!w g y. w IN infinite_places k /\ g IN arch_row_isometry0 k w /\
                 y IN group_carrier(general_linear_group(infinite_adele_ring k))
                 ==> Q(group_mul (general_linear_group(infinite_adele_ring k))
                        (group_mul (general_linear_group(infinite_adele_ring k))
                          (arch_inf_gl_incl_at k w g) y)
                        (group_inv (general_linear_group(infinite_adele_ring k))
                          (arch_inf_gl_incl_at k w g))) = Q y) /\
        x IN group_carrier(general_linear_group(infinite_adele_ring k))
        ==> measure_integral m
              (\y. P y *
                   Q(group_mul (general_linear_group(infinite_adele_ring k))
                      (group_inv (general_linear_group(infinite_adele_ring k))
                         y) x)) =
            measure_integral m
              (\y. Q y *
                   P(group_mul (general_linear_group(infinite_adele_ring k))
                      (group_inv (general_linear_group(infinite_adele_ring k))
                         y) x))`,
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP ARCH_PLACE_CONJ_INVARIANT)) THEN
  SUBGOAL_THEN
   `!y:((A->complex)->complex)^2^2.
      y IN group_carrier(general_linear_group(infinite_adele_ring k))
      ==> ?kk. kk IN group_carrier
                 (subgroup_generated
                   (general_linear_group(infinite_adele_ring k))
                   (UNIONS (IMAGE (\w. IMAGE (arch_inf_gl_incl_at k w)
                                             (arch_row_isometry0 k w))
                                  (infinite_places k)))) /\
               arch_theta k y =
               group_mul (general_linear_group(infinite_adele_ring k))
                 (group_mul (general_linear_group(infinite_adele_ring k))
                    kk y)
                 (group_inv (general_linear_group(infinite_adele_ring k)) kk)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:((A->complex)->complex)^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `y:((A->complex)->complex)^2^2`]
      ARCH_THETA_CONJ_DATUM) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `kk:((A->complex)->complex)^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(kk:((A->complex)->complex)^2^2) IN
      group_carrier(general_linear_group(infinite_adele_ring (k:A ring)))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    UNDISCH_TAC
     `group_mul (general_linear_group(infinite_adele_ring k))
        (arch_theta k y) kk =
      group_mul (general_linear_group(infinite_adele_ring (k:A ring))) kk
        (y:((A->complex)->complex)^2^2)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; ARCH_THETA_IN_GL; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC ANTI_INVOLUTION_CONV_KER_COMM_PUSHFORWARD THEN
  MAP_EVERY EXISTS_TAC
   [`arch_theta (k:A ring)`;
    `group_carrier
      (subgroup_generated
        (general_linear_group(infinite_adele_ring (k:A ring)))
        (UNIONS (IMAGE (\w. IMAGE (arch_inf_gl_incl_at k w)
                                  (arch_row_isometry0 k w))
                       (infinite_places k))))`] THEN
  ASM_SIMP_TAC[ARCH_THETA_IN_GL; ARCH_THETA_MUL; ARCH_THETA_THETA;
               GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* nu is preserved by inversion when m is (u a subgroup).                    *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_NU_INV = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (u:B->bool)
    (m:C measure_space).
        group_frame G A B p q i j /\ measure_carrier m = group_carrier G /\
        u subgroup_of B /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m /\
        pushforward_measure (group_inv G) (group_carrier G) m = m
        ==> pushforward_measure (group_inv A) (group_carrier A)
              (pushforward_measure p (group_carrier A)
                (restrict_measure m {y | y IN group_carrier G /\ q y IN u})) =
            pushforward_measure p (group_carrier A)
              (restrict_measure m {y | y IN group_carrier G /\ q y IN u})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  MATCH_MP_TAC GROUP_FRAME_NU_PUSHFORWARD_EQ_SELF THEN
  MAP_EVERY EXISTS_TAC [`B:B group`; `i:A->C`; `j:B->C`;
    `group_inv(G:C group)`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  ASM_SMT_TAC[IN_SUBGROUP_INV; GROUP_INV_INV]);;

(* ------------------------------------------------------------------------- *)
(* Elements of G with equal p and q parts are equal.                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_SEP = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j x y.
        group_frame G A B p q i j /\
        x IN group_carrier G /\ y IN group_carrier G /\
        p x = p y /\ q x = q y
        ==> x = y`,
  REWRITE_TAC[group_frame] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An anti-involution theta of A lifts to x |-> i(theta(p x)) *              *)
(* j((q x)^-1) on G: carrier, p and q parts, product reversal and            *)
(* involution laws.                                                          *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_ANTI_INVOLUTION_LIFT = prove
 (`!(G:C group) (A:A group) (B:B group) p q i j (theta:A->A).
        group_frame G A B p q i j /\
        (!a. a IN group_carrier A ==> theta a IN group_carrier A) /\
        (!a b. a IN group_carrier A /\ b IN group_carrier A
               ==> theta(group_mul A a b) = group_mul A (theta b) (theta a)) /\
        (!a. a IN group_carrier A ==> theta(theta a) = a)
        ==> (!x. x IN group_carrier G
                 ==> group_mul G (i(theta(p x))) (j(group_inv B (q x))) IN
                     group_carrier G /\
                     p(group_mul G (i(theta(p x))) (j(group_inv B (q x)))) =
                     theta(p x) /\
                     q(group_mul G (i(theta(p x))) (j(group_inv B (q x)))) =
                     group_inv B (q x)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> group_mul G (i(theta(p(group_mul G x y))))
                         (j(group_inv B (q(group_mul G x y)))) =
                       group_mul G
                         (group_mul G (i(theta(p y))) (j(group_inv B (q y))))
                         (group_mul G (i(theta(p x))) (j(group_inv B (q x)))))
                           /\
            (!x. x IN group_carrier G
                 ==> group_mul G
                       (i(theta(p(group_mul G (i(theta(p x)))
                                    (j(group_inv B (q x)))))))
                       (j(group_inv B (q(group_mul G (i(theta(p x)))
                                    (j(group_inv B (q x))))))) = x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> group_mul G ((i:A->C)(theta((p:C->A) x)))
              ((j:B->C)(group_inv B ((q:C->B) x))) IN group_carrier G /\
            p(group_mul G (i(theta(p x))) (j(group_inv B (q x)))) =
            theta(p x) /\
            q(group_mul G (i(theta(p x))) (j(group_inv B (q x)))) =
            group_inv B (q x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(q:C->B) x IN group_carrier B /\
                  (j:B->C)(group_inv B (q x)) IN group_carrier G /\
                  (i:A->C)(theta((p:C->A) x)) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_LID; GROUP_MUL_RID];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_FRAME_SEP THEN
  MAP_EVERY EXISTS_TAC [`G:C group`; `A:A group`; `B:B group`; `p:C->A`;
    `q:C->B`;
                        `i:A->C`; `j:B->C`] THEN
  ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_INV_MUL; GROUP_INV_INV]);;

(* ------------------------------------------------------------------------- *)
(* For a continuous lift on a second countable group with a left and         *)
(* right invariant Haar measure m, the anti-involution theta of A            *)
(* preserves nu.                                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_NU_ANTI_INVOLUTION = prove
 (`!(G:C group) (top:C topology) (A:A group) (B:B group) p q i j
    (u:B->bool) (m:C measure_space) (theta:A->A).
        group_frame G A B p q i j /\
        haar_measure G top m /\ second_countable top /\
        right_invariant_measure G m /\
        continuous_map (top,top)
          (\x. group_mul G (i(theta(p x))) (j(group_inv B (q x)))) /\
        u subgroup_of B /\
        {y | y IN group_carrier G /\ q y IN u} IN measure_sets m /\
        (!a. a IN group_carrier A ==> theta a IN group_carrier A) /\
        (!a b. a IN group_carrier A /\ b IN group_carrier A
               ==> theta(group_mul A a b) = group_mul A (theta b) (theta a)) /\
        (!a. a IN group_carrier A ==> theta(theta a) = a)
        ==> pushforward_measure theta (group_carrier A)
              (pushforward_measure p (group_carrier A)
                (restrict_measure m {y | y IN group_carrier G /\ q y IN u})) =
            pushforward_measure p (group_carrier A)
              (restrict_measure m {y | y IN group_carrier G /\ q y IN u})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_FRAME_CLAUSES) THEN
  MP_TAC(ISPECL [`G:C group`; `A:A group`; `B:B group`; `p:C->A`; `q:C->B`;
                 `i:A->C`; `j:B->C`; `theta:A->A`]
    GROUP_FRAME_ANTI_INVOLUTION_LIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier(G:C group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:C group`; `top:C topology`; `m:C measure_space`;
    `\x. group_mul G ((i:A->C)(theta((p:C->A) x)))
           ((j:B->C)(group_inv B ((q:C->B) x)))`]
    HAAR_MEASURE_PUSHFORWARD_ANTI_INVOLUTION_EQ_SELF) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC GROUP_FRAME_NU_PUSHFORWARD_EQ_SELF THEN
  MAP_EVERY EXISTS_TAC
   [`B:B group`; `i:A->C`; `j:B->C`;
    `\x. group_mul G ((i:A->C)(theta((p:C->A) x)))
           ((j:B->C)(group_inv B ((q:C->B) x)))`] THEN
  ASM_SIMP_TAC[] THEN ASM_SMT_TAC[IN_SUBGROUP_INV; GROUP_INV_INV]);;

(* ------------------------------------------------------------------------- *)
(* Left translation of the first factor of the kernel by c^-1 for a          *)
(* left invariant measure.                                                   *)
(* ------------------------------------------------------------------------- *)

let CONV_KER_LEFT_FUN = prove
 (`!(G:A group) (m:A measure_space) (F0:A->complex) (P:A->complex) c x.
        left_invariant_measure G m /\
        c IN group_carrier G /\ x IN group_carrier G
        ==> measure_integral m
              (\y. F0(group_mul G (group_inv G c) y) *
                   P(group_mul G (group_inv G y) x)) =
            measure_integral m
              (\y. F0 y *
                   P(group_mul G (group_inv G y)
                       (group_mul G (group_inv G c) x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = group_carrier (G:A group)` ASSUME_TAC
  THENL [ASM_MESON_TAC[left_invariant_measure]; ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
   [`G:A group`; `m:A measure_space`; `c:A`;
     rand(lhs w)] GRP_LINV_INTEGRAL)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
   `!(m:A measure_space) (f:A->complex) g.
      (!x. x IN measure_carrier m ==> f x = g x)
      ==> measure_integral m f = measure_integral m g`) THEN
  ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
               GROUP_MUL_LID; GROUP_INV_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A matrix over a product ring is a ring matrix iff its two component       *)
(* matrices are.                                                             *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_PROD_RING = prove
 (`!(R1:A ring) (R2:B ring) (x:(A#B)^N^M).
        ring_matrix (prod_ring R1 R2) x <=>
        ring_matrix R1 (ring_matrix_map FST x) /\
        ring_matrix R2 (ring_matrix_map SND x)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ring_matrix; ring_matrix_map; LAMBDA_BETA; PROD_RING] THEN
  SMT_TAC[PAIR; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* GL over a product ring R1 x R2 is framed by GL(R1) and GL(R2) with the    *)
(* component maps and the inclusions padded by the identity matrix.          *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_GENERAL_LINEAR_PROD_RING = prove
 (`!(R1:A ring) (R2:B ring).
     group_frame (general_linear_group(prod_ring R1 R2):((A#B)^N^N)group)
       (general_linear_group R1) (general_linear_group R2)
       (ring_matrix_map FST) (ring_matrix_map SND)
       (\a. (lambda i j. (a$i$j,(ring_matrix_1 R2:B^N^N)$i$j)):(A#B)^N^N)
       (\b. (lambda i j. ((ring_matrix_1 R1:A^N^N)$i$j,b$i$j)):(A#B)^N^N)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(ring_matrix_1 R1:A^N^N) IN group_carrier(general_linear_group R1) /\
    (ring_matrix_1 R2:B^N^N) IN group_carrier(general_linear_group R2) /\
    ring_matrix_mul R1 (ring_matrix_1 R1:A^N^N) (ring_matrix_1 R1) =
    ring_matrix_1 R1 /\
    ring_matrix_mul R2 (ring_matrix_1 R2:B^N^N) (ring_matrix_1 R2) =
    ring_matrix_1 R2`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[IN_GENERAL_LINEAR_GROUP; RING_MATRIX_1; RING_MATRIX_DET_1;
             RING_UNIT_1; RING_MATRIX_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[group_frame] THEN
  SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP; RING_HOMOMORPHISM_FST;
           RING_HOMOMORPHISM_SND; RING_MATRIX_MAP_FST_SND_LAMBDA;
             GENERAL_LINEAR_GROUP] THEN
  REWRITE_TAC[GSYM RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP_PROD_RING;
    RING_MATRIX_MAP_FST_SND_LAMBDA] THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
  ONCE_REWRITE_TAC[RING_MATRIX_MAP_FST_SND_EQ] THEN
  REWRITE_TAC[IN_ELIM_THM; RING_MATRIX_MAP_FST_SND_LAMBDA] THEN
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) ->
    let tms = find_terms (fun t -> is_comb t &&
      (try fst(dest_const(rator(rator(rator t)))) = "ring_matrix_mul"
       with Failure _ -> false) &&
      (try fst(dest_const(rator(rator(rand(rator(rator t)))))) = "prod_ring"
       with Failure _ -> false)) w in
    MAP_EVERY (fun t ->
      let r = rand(rator(rator t)) and x = rand(rator t) and y = rand t in
      MP_TAC(ISPECL [r; `R1:A ring`; `FST:A#B->A`; x;
        y] RING_MATRIX_MAP_MUL) THEN
      MP_TAC(ISPECL [r; `R2:B ring`; `SND:A#B->B`; x; y] RING_MATRIX_MAP_MUL))
     tms) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_FST; RING_HOMOMORPHISM_SND;
                  RING_MATRIX_PROD_RING; RING_MATRIX_MAP_FST_SND_LAMBDA] THEN
  ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* The adelic instance: GL2 of the adeles is framed by GL2 of the            *)
(* infinite adeles and GL2 of the finite adeles.                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_FRAME_GENERAL_LINEAR_ADELE = prove
 (`!k:A ring.
     group_frame
       (general_linear_group(adele_ring k)
         :((((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group)
       (general_linear_group(infinite_adele_ring k))
       (general_linear_group(finite_adele_ring(ring_of_integers k)))
       (ring_matrix_map FST) (ring_matrix_map SND)
       (\a. lambda i j.
          (a$i$j,
           (ring_matrix_1 (finite_adele_ring(ring_of_integers k))
             :((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2)$i$j))
       (\b. lambda i j.
          ((ring_matrix_1 (infinite_adele_ring k)
             :((A->complex)->complex)^2^2)$i$j,
           b$i$j))`,
  REWRITE_TAC[adele_ring; GROUP_FRAME_GENERAL_LINEAR_PROD_RING]);;

the_interface := convslabhaar_saved_interface;;
