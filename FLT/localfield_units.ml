(* ========================================================================= *)
(* Local fields: units of local rings and of Q_p. For the class field        *)
(* theory, the principal units of local rings and DVRs; for the Kummer       *)
(* theory at p used by FLT, the units of Q_p modulo p-th powers. For p odd,  *)
(* Q_p^x/(Q_p^x)^p has p^2 elements, represented by the numbers p^i (1 + p   *)
(* c) with i, c < p (PADIC_NUMBER_FIELD_UNITS_MOD_PTH_POWERS). The same      *)
(* count holds in the image of Q_p^x under any ring monomorphism h, in the   *)
(* quotient_module form of the right side of                                 *)
(* GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_KUMMER_ROOTS (FLT/kummer.ml) with n  *)
(* = p (PADIC_NUMBER_FIELD_UNITS_MOD_PTH_POWERS_IMAGE).                      *)
(*                                                                           *)
(* Section 1 has generic lemmas: a quotient group has k elements when it has *)
(* a transversal of size k (HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL), the index  *)
(* of n-th powers in an abelian group (ABELIAN_GROUP_POWERS_INDEX,           *)
(* ABELIAN_GROUP_POWERS_INDEX_VALUATION), and for p odd and q = p in a       *)
(* domain, (1 + q z)^p - (1 + q^2 s) = q^2 f(z) for a polynomial f with f(s) *)
(* in m and f'(s) not in m (RING_POLY_PTH_POWER_DIVISION).                   *)
(*                                                                           *)
(* Section 2 has the principal units U^(k) = principal_units r m k, the      *)
(* units u with u - 1 in m^k, and their indices: U/U^(1) is the unit group   *)
(* of r/m for r local, and for a DVR with q = |r/m| finite, [U^(k):U^(k+n)]  *)
(* = q^n for k >= 1 and [U:U^(k)] = (q -                                     *)
(* 1) q^(k - 1). Section 3 has n-th powers in U^(k) for (n) = m^e and k > e: *)
(* n-th roots of unity are trivial, and in a complete DVR every element of   *)
(* U^(k+e) is an n-th power of one of U^(k). Iterated, with r/m of           *)
(* characteristic l prime, (l) = m^e and a = index l n, every u with u - 1   *)
(* in m^(1+(a+1)e) is an n-th power for any n > 0. It also has the indices   *)
(* of n-th powers in the units of a complete DVR and of its fraction field   *)
(* (DVR_UNITS_MOD_POWERS).                                                   *)
(*                                                                           *)
(* Section 4 treats the units of Z_p. The residues mod p are the ring_of_num *)
(* c with c < p, uniquely, and x^p == x (PADIC_INTEGER_RING_RESIDUES). The   *)
(* p-th power of a 1-unit is 1 mod p^2 (PADIC_INTEGER_RING_ONE_UNITS_POW),   *)
(* and for p odd every u == 1 mod p^2 is the p-th power of a 1-unit, by      *)
(* Hensel's lemma for f (PADIC_INTEGER_RING_PTH_ROOT). Since u is u^(1-p)    *)
(* times a p-th power and u^(1-p) is a 1-unit by Fermat in the residue       *)
(* field, every unit is (1 + p c) w^p with c < p, and c is unique            *)
(* (PADIC_INTEGER_RING_UNIT_DECOMPOSITION, _UNIQUE). Section 5 passes to Q_p *)
(* with the valuation of the maximal ideal (DVR_DEDEKIND_VALUATION): x = p^i *)
(* (1 + p c) y^p with i = v(x) mod p, uniquely                               *)
(* (PADIC_NUMBER_FIELD_UNIT_REPRESENTATIVES), and counts the cosets.         *)
(* ========================================================================= *)
(* Pruned for this repository: 38 of the 41 theorems of this file are kept.  *)

needs "Library/ring_groups.ml";;
needs "Algebra/algebras.ml";;
needs "Algebra/completion.ml";;
needs "FLT/localfield.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas. A quotient group by a normal subgroup n has k elements    *)
(* when some f maps a k-element index set s into G with every x in G         *)
(* congruent mod n to exactly one f(i). The index of n-th powers: for an     *)
(* abelian group A with subgroups W <= V such that V^n = W, V has no         *)
(* n-torsion and A/W is finite, [A : A^n] = |A[n]| [V : W]                   *)
(* (ABELIAN_GROUP_POWERS_INDEX), since [A : A^n] is the order of the         *)
(* cokernel of the n-th power map on A/W                                     *)
(* (ABELIAN_GROUP_POWERS_INDEX_KERNEL), the cokernel and the kernel of an    *)
(* endomorphism of a finite abelian group have the same order                *)
(* (FINITE_ABELIAN_GROUP_ENDOMORPHISM_COKERNEL), and that kernel is the      *)
(* product of the images of A[n] and V (ABELIAN_GROUP_POWERS_KERNEL_CARD). A *)
(* quotient by a larger normal subgroup is finite if the quotient by the     *)
(* smaller one is (FINITE_QUOTIENT_GROUP_MONO). If v : A -> Z is additive    *)
(* with v(p) = 1 and its kernel is the image of G under an injective         *)
(* homomorphism, then [A : A^n] = n [G : G^n]                                *)
(* (ABELIAN_GROUP_POWERS_INDEX_VALUATION, with a transversal as above).      *)
(* For p odd and q = p nonzero in an ideal m of a domain r, write (1 + q     *)
(* z)^p - (1                                                                 *)
(* + q^2 s) = q^2 f(z) with f = X + X^2 T - s, T the double geometric sum;   *)
(* then f(s) is in m since p divides the Gauss sum 1 + ... + (p - 1), and    *)
(* f'(s) = (1 + q s)^(p-1) is not in m.                                      *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL = prove
 (`!G n (f:K->A) s k.
        n normal_subgroup_of G /\ s HAS_SIZE k /\
        (!i. i IN s ==> f i IN group_carrier G) /\
        (!x. x IN group_carrier G ==> ?i. i IN s /\ group_div G x (f i) IN n) /\
        (!i j. i IN s /\ j IN s /\ group_div G (f i) (f j) IN n ==> i = j)
        ==> group_carrier(quotient_group G n) HAS_SIZE k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rep") (LABEL_TAC "inj"))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
  SUBGOAL_THEN
   `{right_coset G n x |x| x IN group_carrier G} =
    IMAGE (\i. right_coset G n ((f:K->A) i)) s`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      REMOVE_THEN "rep" (MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:K` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ];
      DISCH_THEN(X_CHOOSE_THEN `i:K`
       (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      EXISTS_TAC `(f:K->A) i` THEN ASM_SIMP_TAC[]];
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC[BETA_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:K`; `j:K`] THEN STRIP_TAC THEN
    REMOVE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ]]);;

let FINITE_ABELIAN_GROUP_ENDOMORPHISM_COKERNEL =
  let lemma = prove
   (`!a b d e:num. a * b = e /\ b * d = e /\ ~(e = 0) ==> a = d`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(b = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `a * b:num = e` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `a * b:num = d * b` MP_TAC THENL
     [MP_TAC(SPECL [`b:num`; `d:num`] MULT_SYM) THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[EQ_MULT_RCANCEL]]) in
  prove
   (`!Q (f:A->A).
        FINITE(group_carrier Q) /\ abelian_group Q /\
        group_homomorphism(Q,Q) f
        ==> CARD(group_carrier(quotient_group Q (group_image (Q,Q) f))) =
            CARD(group_kernel (Q,Q) f)`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_image (Q,Q) (f:A->A) subgroup_of Q /\
                  group_kernel (Q,Q) (f:A->A) subgroup_of Q`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_GROUP_IMAGE; SUBGROUP_GROUP_KERNEL]; ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_image (Q,Q) (f:A->A))` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Q:A group`; `group_image (Q,Q) (f:A->A)`]
      LAGRANGE_THEOREM_RIGHT) THEN
    ASM_SIMP_TAC[GSYM(CONJUNCT1 QUOTIENT_GROUP);
                 ABELIAN_GROUP_NORMAL_SUBGROUP] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Q:A group`; `group_kernel (Q,Q) (f:A->A)`]
      LAGRANGE_THEOREM_RIGHT) THEN
    ASM_SIMP_TAC[GSYM(CONJUNCT1 QUOTIENT_GROUP);
                 ABELIAN_GROUP_NORMAL_SUBGROUP] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`Q:A group`; `Q:A group`; `f:A->A`]
      FIRST_GROUP_ISOMORPHISM_THEOREM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `CARD(group_carrier(quotient_group Q (group_kernel (Q,Q) (f:A->A)))) =
      CARD(group_image (Q,Q) f)`
    ASSUME_TAC THENL [ASM_MESON_TAC[CARD_EQ_CARD_IMP]; ALL_TAC] THEN
    MATCH_MP_TAC lemma THEN
    MAP_EVERY EXISTS_TAC
     [`CARD(group_image (Q,Q) (f:A->A))`; `CARD(group_carrier(Q:A group))`] THEN
    ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY] THEN
    ASM_MESON_TAC[]);;

let ABELIAN_GROUP_POWERS_INDEX_KERNEL = prove
 (`!A V W n.
        abelian_group A /\ W subgroup_of A /\ V subgroup_of A /\
        {group_pow A v n | v | v IN V} = W /\
        FINITE(group_carrier(quotient_group A W))
        ==> CARD(group_carrier(quotient_group A
                  {group_pow A x n | x | x IN group_carrier A})) =
            CARD(group_kernel (quotient_group A W,quotient_group A W)
                   (\y:A->bool. group_pow (quotient_group A W) y n))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = {group_pow A x n | x | x IN group_carrier (A:A group)}` THEN
  ABBREV_TAC `Q = quotient_group (A:A group) W` THEN
  SUBGOAL_THEN `(P:A->bool) subgroup_of A` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `A:A group` THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:A->bool) SUBSET P` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "W"] THEN
    SUBGOAL_THEN `(V:A->bool) SUBSET group_carrier A` MP_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(W:A->bool) normal_subgroup_of A` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(Q:(A->bool)group)) /\ abelian_group Q`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[ABELIAN_QUOTIENT_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (right_coset A W) (P:A->bool) =
    group_image (Q,Q) (\y:A->bool. group_pow Q y n)`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN EXPAND_TAC "Q" THEN REWRITE_TAC[group_image] THEN
    SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP;
             ASSUME `(W:A->bool) normal_subgroup_of A`] THEN
    REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
     `!s (f:A->B) g.
      (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    SIMP_TAC[QUOTIENT_GROUP_POW;
             ASSUME `(W:A->bool) normal_subgroup_of A`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:A group`; `P:A->bool`; `W:A->bool`]
    THIRD_GROUP_ISOMORPHISM_THEOREM) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_GROUP_CARD_EQ) THEN
  ONCE_REWRITE_TAC[CARD_EQ_SYM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Q:(A->bool)group`; `\y:A->bool. group_pow Q y n`]
    FINITE_ABELIAN_GROUP_ENDOMORPHISM_COKERNEL) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC CARD_EQ_CARD_IMP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FINITE_QUOTIENT_GROUP THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBGROUP_GROUP_IMAGE;
               ABELIAN_GROUP_HOMOMORPHISM_POWERING]);;

let ABELIAN_GROUP_POWERS_KERNEL_CARD = prove
 (`!A V W n.
        abelian_group A /\ W subgroup_of A /\ V subgroup_of A /\
        (W:A->bool) SUBSET V /\
        {group_pow A v n | v | v IN V} = W /\
        (!x. x IN V /\ group_pow A x n = group_id A ==> x = group_id A) /\
        FINITE(group_carrier(quotient_group A W))
        ==> CARD(group_kernel (quotient_group A W,quotient_group A W)
                   (\y:A->bool. group_pow (quotient_group A W) y n)) =
            CARD {x | x IN group_carrier A /\ group_pow A x n = group_id A} *
            CARD(group_carrier(quotient_group (subgroup_generated A V) W))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(W:A->bool) normal_subgroup_of A` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN group_carrier A /\ group_pow A x n = group_id A}
                subgroup_of (A:A group)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`A:A group`; `A:A group`; `\x:A. group_pow A x n`]
      SUBGROUP_GROUP_KERNEL) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; group_kernel];
    ALL_TAC] THEN
  ABBREV_TAC `tors = {x | x IN group_carrier A /\
                        group_pow A x n = group_id (A:A group)}` THEN
  SUBGOAL_THEN
   `group_kernel (quotient_group A W,quotient_group A W)
      (\y:A->bool. group_pow (quotient_group A W) y n) =
    group_setmul (quotient_group A W) (IMAGE (right_coset A W) tors)
                 (IMAGE (right_coset A W) (V:A->bool))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `!x y:A. x IN group_carrier A /\ y IN group_carrier A
              ==> group_mul (quotient_group A W) (right_coset A W x)
                    (right_coset A W y) = right_coset A W (group_mul A x y)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`A:A group`; `W:A->bool`]
        GROUP_HOMOMORPHISM_RIGHT_COSET) THEN
      ASM_SIMP_TAC[group_homomorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier A
            ==> (group_pow (quotient_group A W) (right_coset A W x) n = W <=>
                 group_pow A x n IN W)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP_POW; RIGHT_COSET_EQ_SUBGROUP; GROUP_POW];
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[group_kernel; group_setmul; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP;
                 CONJUNCT1(CONJUNCT2 QUOTIENT_GROUP)] THEN
    X_GEN_TAC `y:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
        MP_TAC) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `?v:A. v IN V /\ group_pow A v n = group_pow A x n`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `group_pow A (x:A) n IN W` THEN
        FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
          [SYM th]) o check (fun th -> rand(concl th) = `W:A->bool`)) THEN
        REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(v:A) IN group_carrier A` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `group_mul A (group_div A x v) v = (x:A)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`right_coset A W (group_div A x v:A)`; `right_coset A W (v:A)`] THEN
      ASM_SIMP_TAC[GROUP_DIV] THEN CONJ_TAC THENL
       [EXISTS_TAC `group_div A x v:A` THEN EXPAND_TAC "tors" THEN
        ASM_SIMP_TAC[IN_ELIM_THM; GROUP_DIV; group_div;
                     ABELIAN_GROUP_MUL_POW; GROUP_INV; GSYM GROUP_INV_POW;
                     GROUP_MUL_RINV; GROUP_POW];
        EXISTS_TAC `v:A` THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`a:A->bool`; `b:A->bool`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))
        SUBST1_TAC) THEN
      SUBGOAL_THEN `(z:A) IN group_carrier A /\ (v:A) IN group_carrier A /\
                    group_pow A z n = group_id A`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(z:A) IN tors` THEN EXPAND_TAC "tors" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_MUL] THEN CONJ_TAC THENL
       [EXISTS_TAC `group_mul A z v:A` THEN ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_MUL_LID; GROUP_POW] THEN
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN tors <=> z IN group_carrier A /\ group_pow A z n = group_id A`
  ASSUME_TAC THENL
   [EXPAND_TAC "tors" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(tors:A->bool) SUBSET group_carrier A /\
                (V:A->bool) SUBSET group_carrier A /\
                (W:A->bool) SUBSET group_carrier A`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z v:A. z IN tors /\ v IN V /\ right_coset A W z = right_coset A W v
            ==> z = group_id A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN group_carrier A /\ (v:A) IN group_carrier A`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `group_div A z v IN (W:A->bool)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RIGHT_COSET_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN V` ASSUME_TAC THENL
     [SUBGOAL_THEN `group_mul A (group_div A z v) v = (z:A)`
       (SUBST1_TAC o SYM) THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID];
        ASM_SMT_TAC[IN_SUBGROUP_MUL; SUBSET]];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(A,quotient_group A W) (right_coset A (W:A->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(quotient_group A W) =
                IMAGE (right_coset A W) (group_carrier (A:A group))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN tors /\ y IN tors /\
                        right_coset A W x = right_coset A W y ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier A /\ (y:A) IN group_carrier A /\
                  group_div A x y IN tors`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; IN_SUBGROUP_DIV]; ALL_TAC] THEN
    SUBGOAL_THEN `group_div A x y = group_id (A:A group)` MP_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o
        SPECL [`group_div A x y:A`; `group_id A:A`]) THEN
      ASM_SIMP_TAC[RIGHT_COSET_ID; GROUP_DIV] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP; GROUP_DIV] THEN
      ASM_SMT_TAC[IN_SUBGROUP_ID; RIGHT_COSET_EQ];
      ASM_SIMP_TAC[GROUP_DIV_EQ_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(IMAGE (right_coset A W) (tors:A->bool)) /\
                FINITE(IMAGE (right_coset A W) (V:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(quotient_group A (W:A->bool))` THEN
    ASM_SIMP_TAC[IMAGE_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_group A (W:A->bool)`;
                 `IMAGE (right_coset A W) (tors:A->bool)`;
                 `IMAGE (right_coset A W) (V:A->bool)`] CARD_GROUP_SETMUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `A:A group` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `IMAGE (right_coset A W) tors INTER IMAGE (right_coset A W) V =
                {W:A->bool}` SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `X:A->bool` THEN
    REWRITE_TAC[IN_INTER; IN_IMAGE; IN_SING] THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `z = group_id (A:A group)` SUBST_ALL_TAC THENL
       [ASM_SMT_TAC[]; ASM_SIMP_TAC[RIGHT_COSET_ID]];
      DISCH_THEN SUBST1_TAC THEN CONJ_TAC THEN
      EXISTS_TAC `group_id A:A` THEN
      ASM_SIMP_TAC[RIGHT_COSET_ID; IN_SUBGROUP_ID]];
    ALL_TAC] THEN
  REWRITE_TAC[CARD_SING; DIV_1] THEN BINOP_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `FINITE(IMAGE (right_coset A W) (tors:A->bool))` THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC FINITE_IMAGE_INJ_EQ THEN ASM_REWRITE_TAC[];
    AP_TERM_TAC] THEN
  SUBGOAL_THEN `(W:A->bool) normal_subgroup_of subgroup_generated A V`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 SUBGROUP_OF_SUBGROUP_GENERATED]; ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_GROUP; RIGHT_COSET_SUBGROUP_GENERATED;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP; SIMPLE_IMAGE; ETA_AX] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; RIGHT_COSET_SUBGROUP_GENERATED]);;

let ABELIAN_GROUP_POWERS_INDEX = prove
 (`!A V W n.
        abelian_group A /\ W subgroup_of A /\ V subgroup_of A /\
        (W:A->bool) SUBSET V /\
        {group_pow A v n | v | v IN V} = W /\
        (!x. x IN V /\ group_pow A x n = group_id A ==> x = group_id A) /\
        FINITE(group_carrier(quotient_group A W))
        ==> CARD(group_carrier(quotient_group A
                  {group_pow A x n | x | x IN group_carrier A})) =
            CARD {x | x IN group_carrier A /\ group_pow A x n = group_id A} *
            CARD(group_carrier(quotient_group (subgroup_generated A V) W))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:A group`; `V:A->bool`; `W:A->bool`; `n:num`]
    ABELIAN_GROUP_POWERS_INDEX_KERNEL) THEN
  MP_TAC(ISPECL [`A:A group`; `V:A->bool`; `W:A->bool`; `n:num`]
    ABELIAN_GROUP_POWERS_KERNEL_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC);;

let FINITE_QUOTIENT_GROUP_MONO = prove
 (`!G h k:A->bool.
        h normal_subgroup_of G /\ k normal_subgroup_of G /\ h SUBSET k /\
        FINITE(group_carrier(quotient_group G h))
        ==> FINITE(group_carrier(quotient_group G k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:A->bool) subgroup_of G /\ (k:A->bool) subgroup_of G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(quotient_group G k) =
    IMAGE (group_setmul G k) (group_carrier(quotient_group G (h:A->bool)))`
  SUBST1_TAC THENL [ALL_TAC; ASM_SIMP_TAC[FINITE_IMAGE]] THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE; GSYM IMAGE_o] THEN
  MATCH_MP_TAC(SET_RULE
   `!s (f:A->B) g. (!x. x IN s ==> f x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; right_coset] THEN
  ASM_SIMP_TAC[GROUP_SETMUL_ASSOC; SUBGROUP_OF_IMP_SUBSET; SING_SUBSET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC GROUP_SETMUL_RSUBSET THEN
  ASM_MESON_TAC[SUBGROUP_OF_IMP_NONEMPTY]);;

let ABELIAN_GROUP_POWERS_INDEX_VALUATION =
  let aclemma = prove
   (`!A w a y b:A.
        abelian_group A /\ w IN group_carrier A /\ a IN group_carrier A /\
        y IN group_carrier A /\ b IN group_carrier A
        ==> group_div A (group_mul A w (group_mul A a y))
                        (group_mul A a (group_mul A b w)) =
            group_div A y b`,
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_DIV_EQ_DIV; GROUP_MUL] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC]) THEN
    ASM_SIMP_TAC[GROUP_MUL]) in
  prove
   (`!G A (h:B->A) (v:A->int) p n.
        abelian_group G /\ abelian_group A /\ group_homomorphism(G,A) h /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G /\ h x = h y
               ==> x = y) /\
        (!x y. x IN group_carrier A /\ y IN group_carrier A
               ==> v(group_mul A x y) = v x + v y) /\
        IMAGE h (group_carrier G) = {x | x IN group_carrier A /\ v x = &0} /\
        p IN group_carrier A /\ v p = &1 /\ ~(n = 0) /\
        FINITE(group_carrier(quotient_group G
                 {group_pow G x n | x | x IN group_carrier G}))
        ==> group_carrier(quotient_group A
                 {group_pow A x n | x | x IN group_carrier A}) HAS_SIZE
            n * CARD(group_carrier(quotient_group G
                       {group_pow G x n | x | x IN group_carrier G}))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inj")
     (CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2 (LABEL_TAC "ker")
      STRIP_ASSUME_TAC)))))) THEN
    SUBGOAL_THEN
     `{group_pow G x n | x | x IN group_carrier G}
      normal_subgroup_of (G:B group) /\
      {group_pow A x n | x | x IN group_carrier A}
      normal_subgroup_of (A:A group)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
      REWRITE_TAC[SIMPLE_IMAGE] THEN CONJ_TAC THEN
      MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THENL
       [EXISTS_TAC `G:B group`; EXISTS_TAC `A:A group`] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; CARRIER_SUBGROUP_OF];
      ALL_TAC] THEN
    ABBREV_TAC `H = {group_pow G x n | x | x IN group_carrier (G:B group)}` THEN
    ABBREV_TAC `N = {group_pow A x n | x | x IN group_carrier (A:A group)}` THEN
    SUBGOAL_THEN `(H:B->bool) subgroup_of G /\ (N:A->bool) subgroup_of A`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
    (* the valuation on identities, inverses, quotients and powers *)
    SUBGOAL_THEN `(v:A->int) (group_id A) = &0` ASSUME_TAC THENL
     [USE_THEN "vmul" (MP_TAC o SPECL [`group_id A:A`; `group_id A:A`]) THEN
      SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A. x IN group_carrier A ==> (v:A->int)(group_inv A x) = --(v x)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(v:A->int) (group_mul A x (group_inv A x)) = v(group_id A)`
      MP_TAC THENL
       [SIMP_TAC[GROUP_MUL_RINV; ASSUME `(x:A) IN group_carrier A`];
        ASM_SIMP_TAC[GROUP_INV] THEN INT_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x y:A. x IN group_carrier A /\ y IN group_carrier A
              ==> (v:A->int)(group_div A x y) = v x - v y`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[group_div] THEN
      ASM_SIMP_TAC[GROUP_INV] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A k. x IN group_carrier A ==> (v:A->int)(group_pow A x k) = &k * v x`
    ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
      INDUCT_TAC THEN
      ASM_SIMP_TAC[group_pow; GROUP_POW; GSYM INT_OF_NUM_SUC] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:A d. x IN group_carrier A ==> (v:A->int)(group_zpow A x d) = d * v x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      DISJ_CASES_THEN (X_CHOOSE_THEN `k:num` SUBST1_TAC)
       (SPEC `d:int` INT_IMAGE) THEN
      ASM_SIMP_TAC[GROUP_ZPOW_POW; GROUP_POW] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    (* the kernel of v is the image of G *)
    SUBGOAL_THEN
     `!g. g IN group_carrier G
          ==> (h:B->A) g IN group_carrier A /\ (v:A->int)(h g) = &0`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:B->A) g IN IMAGE h (group_carrier G)` MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN group_carrier A /\ (v:A->int) y = &0
          ==> ?g. g IN group_carrier G /\ (h:B->A) g = y`
    (LABEL_TAC "pre") THENL
     [GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(y:A) IN IMAGE (h:B->A) (group_carrier G)` MP_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM]; REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    (* a representative of each coset of H *)
    SUBGOAL_THEN
     `!C. C IN group_carrier(quotient_group G H)
          ==> (@x:B. x IN C) IN group_carrier G /\
              right_coset G H (@x:B. x IN C) = C`
    (LABEL_TAC "rep") THENL
     [ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC `C:B->bool` THEN X_GEN_TAC `g:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      SUBGOAL_THEN `(@x:B. x IN right_coset G H g) IN right_coset G H g`
      ASSUME_TAC THENL
       [CONV_TAC SELECT_CONV THEN EXISTS_TAC `g:B` THEN
        ASM_SIMP_TAC[IN_RIGHT_COSET_SELF];
        ALL_TAC] THEN
      ABBREV_TAC `c = @x:B. x IN right_coset G H g` THEN
      SUBGOAL_THEN `(c:B) IN group_carrier G` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:B group`; `H:B->bool`; `g:B`] RIGHT_COSET) THEN
        ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN ASM SET_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
      UNDISCH_TAC `(c:B) IN right_coset G H g` THEN
      ASM_SIMP_TAC[IN_RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET; group_div];
      ALL_TAC] THEN
    MATCH_MP_TAC(INST_TYPE [`:num#(B->bool)`,`:K`]
      HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL) THEN
    MAP_EVERY EXISTS_TAC
     [`\z:num#(B->bool). group_mul A (group_pow A p (FST z))
                           ((h:B->A) (@x. x IN SND z))`;
      `{i:num | i < n} CROSS group_carrier(quotient_group G (H:B->bool))`] THEN
    ASM_REWRITE_TAC[FORALL_PAIR_THM; EXISTS_PAIR_THM; IN_CROSS; IN_ELIM_THM;
                    PAIR_EQ; FST; SND; BETA_THM] THEN
    REPEAT CONJ_TAC THENL
     [(* the index set has n * |G/H| elements *)
      MATCH_MP_TAC HAS_SIZE_CROSS THEN
      ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE];
      (* the representatives are in A *)
      MAP_EVERY X_GEN_TAC [`i:num`; `C:B->bool`] THEN STRIP_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `C:B->bool`) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_POW];
      (* every element is a representative times an n-th power *)
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`(v:A->int) x`; `&n:int`] INT_DIVISION) THEN
      ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
      ABBREV_TAC `q = (v:A->int) x div &n` THEN
      ABBREV_TAC `t = (v:A->int) x rem &n` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?i. t:int = &i` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
       [ASM_REWRITE_TAC[INT_OF_NUM_EXISTS]; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT]) THEN
      SUBGOAL_THEN
       `group_zpow A p q IN group_carrier (A:A group) /\
        (v:A->int) (group_zpow A p q) = q`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_ZPOW; INT_MUL_RID]; ALL_TAC] THEN
      ABBREV_TAC `y0 = group_zpow A p q:A` THEN
      SUBGOAL_THEN
       `group_pow A p i IN group_carrier (A:A group) /\
        group_pow A y0 n IN group_carrier A /\
        group_mul A (group_pow A p i) (group_pow A y0 n) IN group_carrier A`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_div A x (group_mul A (group_pow A p i) (group_pow A y0 n))
        IN group_carrier (A:A group) /\
        (v:A->int)
         (group_div A x (group_mul A (group_pow A p i) (group_pow A y0 n))) =
        &0`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[GROUP_DIV; GROUP_MUL; GROUP_POW] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "pre" (MP_TAC o SPEC
       `group_div A x
         (group_mul A (group_pow A p i) (group_pow A y0 n)):A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`i:num`; `right_coset G H (g:B)`] THEN
      SUBGOAL_THEN `right_coset G H (g:B) IN group_carrier(quotient_group G H)`
      ASSUME_TAC THENL
       [ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "rep" (MP_TAC o SPEC `right_coset G H (g:B)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `c = @x:B. x IN right_coset G H g` THEN STRIP_TAC THEN
      SUBGOAL_THEN `?b:B. b IN group_carrier G /\
                          group_div G c g = group_pow G b n`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `right_coset G H (c:B) = right_coset G H g` THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN EXPAND_TAC "H" THEN
        REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:B->A) c = group_mul A (group_pow A (h b) n) (h g)`
      ASSUME_TAC THENL
       [SUBGOAL_THEN `c = group_mul G (group_div G c g) (g:B)`
        SUBST1_TAC THENL
         [SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                   GROUP_MUL_LINV; GROUP_MUL_RID;
                   ASSUME `(c:B) IN group_carrier G`;
                   ASSUME `(g:B) IN group_carrier G`];
          ALL_TAC] THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th;
                       MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_DIV]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `x = group_mul A
             (group_div A x
               (group_mul A (group_pow A p i) (group_pow A y0 n)))
             (group_mul A (group_pow A p i) (group_pow A y0 n)):A`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[group_div; GSYM GROUP_MUL_ASSOC; GROUP_INV;
                     GROUP_MUL_LINV; GROUP_MUL_RID; GROUP_MUL; GROUP_POW];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[aclemma; GROUP_POW] THEN
      MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      (* the representatives are distinct modulo n-th powers *)
      MAP_EVERY X_GEN_TAC [`i:num`; `C:B->bool`; `j:num`; `D:B->bool`] THEN
      STRIP_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `C:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "rep" (MP_TAC o SPEC `D:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `c = @x:B. x IN C` THEN ABBREV_TAC `d = @x:B. x IN D` THEN
      DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `group_div A (group_mul A (group_pow A p i) ((h:B->A) c))
                    (group_mul A (group_pow A p j) (h d)) IN N` THEN
      EXPAND_TAC "N" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `&i - &j:int = &n * v(y:A)` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o AP_TERM `v:A->int`) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_POW] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `i:num = j` SUBST_ALL_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
        EXISTS_TAC `&n:int` THEN REWRITE_TAC[int_congruent] THEN
        CONJ_TAC THENL
         [SUBGOAL_THEN `&i:int < &n /\ &j:int < &n` MP_TAC THENL
           [ASM_REWRITE_TAC[INT_OF_NUM_LT]; INT_ARITH_TAC];
          EXISTS_TAC `(v:A->int) y` THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(v:A->int) y = &0` ASSUME_TAC THENL
       [UNDISCH_TAC `&j - &j:int = &n * v(y:A)` THEN
        REWRITE_TAC[INT_SUB_REFL; INT_ARITH `&0:int = x * y <=> x * y = &0`;
                    INT_ENTIRE; INT_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "pre" (MP_TAC o SPEC `y:A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `group_div A (group_mul A (group_pow A p j) ((h:B->A) c))
                    (group_mul A (group_pow A p j) (h d)) =
        group_pow A y n` THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_DIV_LCANCEL; GROUP_POW] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `(h:B->A) b = y`)) THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_DIV th);
                     GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `group_div G c d = group_pow G (b:B) n` ASSUME_TAC THENL
       [USE_THEN "inj" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_DIV; GROUP_POW];
        ALL_TAC] THEN
      SUBGOAL_THEN `right_coset G H (c:B) = right_coset G H d` MP_TAC THENL
       [ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN EXPAND_TAC "H" THEN
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
        ASM_REWRITE_TAC[]]]);;

let NSUM_NUMSEG_GAUSS_ODD = prove
 (`!p. ODD p ==> p divides nsum(1..p-1) (\i. i)`,
  SUBGOAL_THEN `!n. 2 * nsum(1..n) (\i. i) = n * (n + 1)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[NSUM_CLAUSES_NUMSEG; ARITH] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  REWRITE_TAC[SUC_SUB1; divides] THEN EXISTS_TAC `k:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `2 * k`) THEN
  REWRITE_TAC[ARITH_RULE `2 * k + 1 = SUC(2 * k)`] THEN
  REWRITE_TAC[ARITH_RULE `(2 * k) * SUC(2 * k) = 2 * (SUC(2 * k) * k)`] THEN
  REWRITE_TAC[EQ_MULT_LCANCEL; ARITH_EQ]);;

let RING_SUM_RING_OF_NUM_NUMSEG = prove
 (`!(r:A ring) n.
        ring_sum r (1..n) (\i. ring_of_num r i) =
        ring_of_num r (nsum(1..n) (\i. i))`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES_NUMSEG; NSUM_CLAUSES_NUMSEG; ARITH;
                  RING_OF_NUM; RING_OF_NUM_0] THEN
  REWRITE_TAC[ARITH_RULE `1 <= SUC n`; RING_OF_NUM_ADD]);;

let RING_POLY_PTH_POWER_DIVISION = prove
 (`!(r:A ring) m q s p.
        integral_domain r /\ ring_ideal r m /\ ~(ring_1 r IN m) /\
        q IN m /\ ~(q = ring_0 r) /\ ring_of_num r p = q /\
        s IN ring_carrier r /\ ODD p /\ 3 <= p
        ==> ?f. f IN ring_carrier(poly_ring r (:1)) /\
                (!z. z IN ring_carrier r
                     ==> ring_mul r (ring_pow r q 2)
                                    (poly_evaluate r f (\v. z)) =
                         ring_sub r
                          (ring_pow r (ring_add r (ring_1 r) (ring_mul r q z))
                                    p)
                          (ring_add r (ring_1 r)
                                    (ring_mul r (ring_pow r q 2) s))) /\
                poly_evaluate r f (\v. s) IN m /\
                ~(poly_evaluate r (poly_deriv r f) (\v. s) IN m)`,
  let RING_CARRIER_TAC =
    REPEAT(CONJ_TAC ORELSE
           MATCH_MP_TAC RING_ADD ORELSE MATCH_MP_TAC RING_SUB ORELSE
           MATCH_MP_TAC RING_MUL ORELSE MATCH_MP_TAC RING_POW ORELSE
           MATCH_MP_TAC RING_NEG) THEN
    ASM_SIMP_TAC[RING_1; RING_0; RING_OF_NUM; RING_POW]
  and POLY_TAC =
    REPEAT(CONJ_TAC ORELSE MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES ORELSE
           MATCH_MP_TAC RING_POLYNOMIAL_SUB ORELSE
           MATCH_MP_TAC RING_POLYNOMIAL_ADD ORELSE
           MATCH_MP_TAC RING_POLYNOMIAL_MUL ORELSE
           MATCH_MP_TAC RING_POLYNOMIAL_POW) THEN
    ASM_SIMP_TAC[RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_1; RING_POW; RING_ADD;
                 RING_MUL; RING_1] in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  ABBREV_TAC `P = poly_ring (r:A ring) (:1)` THEN
  ABBREV_TAC `X = poly_var (r:A ring) (one:1)` THEN
  SUBGOAL_THEN
   `integral_domain(P:((1->num)->A)ring) /\ X IN ring_carrier P /\
    ring_homomorphism(r,P) (poly_const r) /\
    (!a. a IN ring_carrier r ==> poly_const r a IN ring_carrier P)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["P"; "X"] THEN
    ASM_REWRITE_TAC[INTEGRAL_DOMAIN_POLY_RING; POLY_VAR_UNIV; POLY_CONST;
                    RING_HOMOMORPHISM_POLY_CONST];
    ALL_TAC] THEN
  ABBREV_TAC
   `x = ring_add (P:((1->num)->A)ring) (ring_1 P)
                 (ring_mul P (poly_const r (q:A)) X)` THEN
  ABBREV_TAC
   `Tp = ring_sum P (1..p-1)
          (\i. ring_sum P (0..i-1) (\j. ring_pow P (x:(1->num)->A) j))` THEN
  SUBGOAL_THEN
   `(x:(1->num)->A) IN ring_carrier P /\ Tp IN ring_carrier P`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["x"; "Tp"] THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1; RING_SUM];
    ALL_TAC] THEN
  (* The identity c(q^2) f = x^p - c(1 + q^2 s) in the polynomial ring *)
  SUBGOAL_THEN
   `!i. 1 <= i
        ==> ring_mul P (ring_sub P x (ring_1 P))
                       (ring_sum P (0..i-1) (\j. ring_pow P x j)) =
            ring_sub P (ring_pow P (x:(1->num)->A) i) (ring_1 P)`
  (LABEL_TAC "gs") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`P:((1->num)->A)ring`; `x:(1->num)->A`; `i - 1`]
      RING_GEOM_SERIES) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SUC(i - 1) = i` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum P (0..p-1) (\i. ring_pow P (x:(1->num)->A) i) =
    ring_add P (ring_of_num P p) (ring_mul P (ring_sub P x (ring_1 P)) Tp)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:((1->num)->A)ring`; `\i. ring_pow P (x:(1->num)->A) i`;
                   `0`; `p - 1`] RING_SUM_CLAUSES_LEFT) THEN
    REWRITE_TAC[LE_0; ARITH_RULE `0 + 1 = 1`] THEN
    ASM_SIMP_TAC[RING_POW; ring_pow] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_sum P (1..p-1) (\i. ring_pow P (x:(1->num)->A) i) =
      ring_add P
       (ring_sum P (1..p-1) (\i. ring_sub P (ring_pow P x i) (ring_1 P)))
       (ring_of_num P (p - 1))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `CARD(1..p-1) = p - 1` ASSUME_TAC THENL
       [REWRITE_TAC[CARD_NUMSEG] THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUM_SUB; FINITE_NUMSEG; RING_POW; RING_1;
                   RING_SUM_CONST; RING_MUL_RID; RING_OF_NUM] THEN
      MATCH_MP_TAC(RING_RULE `s = ring_add r (ring_sub r s n) (n:B)`) THEN
      REWRITE_TAC[RING_SUM; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum P (1..p-1) (\i. ring_sub P (ring_pow P (x:(1->num)->A) i)
                                          (ring_1 P)) =
      ring_mul P (ring_sub P x (ring_1 P)) Tp`
    SUBST1_TAC THENL
     [EXPAND_TAC "Tp" THEN
      ASM_SIMP_TAC[GSYM RING_SUM_LMUL; FINITE_NUMSEG; RING_SUM; RING_SUB;
                   RING_1] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      USE_THEN "gs" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num P p =
      ring_add P (ring_of_num P (p - 1)) (ring_1 (P:((1->num)->A)ring))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM RING_OF_NUM_1; GSYM RING_OF_NUM_ADD] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add r (ring_1 r) (ring_add r a n) =
      ring_add r (ring_add r n (ring_1 r)) (a:B)`) THEN
    ASM_SIMP_TAC[RING_1; RING_MUL; RING_SUB; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul P (poly_const r (ring_pow r q 2))
     (ring_sub P (ring_add P X (ring_mul P X (ring_mul P X Tp)))
                 (poly_const r s)) =
    ring_sub P (ring_pow P (x:(1->num)->A) p)
     (poly_const r (ring_add r (ring_1 r) (ring_mul r (ring_pow r q 2) s)))`
  (LABEL_TAC "key") THENL
   [MP_TAC(ISPECL [`P:((1->num)->A)ring`; `x:(1->num)->A`; `p - 1`]
      RING_GEOM_SERIES) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub P x (ring_1 P) = ring_mul P (poly_const r q) (X:(1->num)->A)`
    SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r (ring_1 r) a) (ring_1 r) = (a:B)`) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num (P:((1->num)->A)ring) p = poly_const r (q:A)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `ring_of_num r p = (q:A)`)) THEN
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o SPEC `p:num` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o check (fun th ->
          concl th =
          `ring_homomorphism(r,(P:((1->num)->A)ring))
                            (poly_const (r:A ring))`));
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                                        MATCH_MP RING_HOMOMORPHISM_ADD th;
                                        MATCH_MP RING_HOMOMORPHISM_MUL th;
                                        MATCH_MP RING_HOMOMORPHISM_1 th;
                                        RING_POW; RING_MUL; RING_1]) o
      check (fun th -> concl th =
        `ring_homomorphism(r,(P:((1->num)->A)ring)) (poly_const (r:A ring))`))
    THEN
    SUBGOAL_THEN
     `ring_pow P (x:(1->num)->A) p =
      ring_add P (ring_1 P)
       (ring_mul P (ring_mul P (poly_const r q) X)
         (ring_add P (poly_const r q)
           (ring_mul P (ring_mul P (poly_const r q) X) Tp)))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) &&
        rand(concl th) =
        `ring_sub P (ring_pow P (x:(1->num)->A) p) (ring_1 P)`)) THEN
      MATCH_MP_TAC(RING_RULE
       `(a:B) = ring_add r (ring_1 r) (ring_sub r a (ring_1 r))`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_pow r c 2)
       (ring_sub r (ring_add r a (ring_mul r a (ring_mul r a t))) d) =
      ring_sub r
       (ring_add r (ring_1 r)
         (ring_mul r (ring_mul r c a)
           (ring_add r c (ring_mul r (ring_mul r c a) t))))
       (ring_add r (ring_1 r) (ring_mul r (ring_pow r c 2) (d:B)))`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sub (P:((1->num)->A)ring)
     (ring_add P X (ring_mul P X (ring_mul P X Tp)))
     (poly_const r (s:A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_carrier(P:((1->num)->A)ring)`))
            (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:A. z IN ring_carrier r
          ==> ring_homomorphism(P:((1->num)->A)ring,r)
                (\g. poly_evaluate r g (\v:1. z)) /\
              poly_evaluate r (X:(1->num)->A) (\v:1. z) = z`
  (LABEL_TAC "ev") THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["P"; "X"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EVALUATE THEN ASM SET_TAC[];
      ASM_SIMP_TAC[POLY_EVALUATE_VAR]];
    ALL_TAC] THEN
  (* Evaluation: q^2 f(z) = (1 + q z)^p - (1 + q^2 s) *)
  CONJ_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_TAC THEN
    USE_THEN "ev" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "evz") ASSUME_TAC)] THEN
    REMOVE_THEN "key"
     (MP_TAC o AP_TERM `\g. poly_evaluate r g (\v:1. (z:A))`) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `x:(1->num)->A`)) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul P (X:(1->num)->A) Tp IN ring_carrier P /\
      ring_mul P X (ring_mul P X Tp) IN ring_carrier P /\
      ring_add P X (ring_mul P X (ring_mul P X Tp)) IN ring_carrier P /\
      poly_const r (s:A) IN ring_carrier P /\
      ring_sub P (ring_add P X (ring_mul P X (ring_mul P X Tp)))
                 (poly_const r s) IN ring_carrier P /\
      poly_const r (q:A) IN ring_carrier P /\
      ring_mul P (poly_const r q) X IN ring_carrier P /\
      ring_add P (ring_1 P) (ring_mul P (poly_const r q) X) IN
      ring_carrier P /\
      ring_pow P (ring_add P (ring_1 P) (ring_mul P (poly_const r q) X)) p
      IN ring_carrier P /\
      poly_const r (ring_pow r q 2) IN ring_carrier P /\
      poly_const r (ring_add r (ring_1 r) (ring_mul r (ring_pow r q 2) s))
      IN ring_carrier P`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN
      TRY(FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `ring_carrier(P:((1->num)->A)ring)`))
            (concl th))))
      THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    USE_THEN "evz" (fun th ->
      ASM_SIMP_TAC(map BETA_RULE
                    [MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_SUB th;
                     MATCH_MP RING_HOMOMORPHISM_POW th;
                     MATCH_MP RING_HOMOMORPHISM_ADD th;
                     MATCH_MP RING_HOMOMORPHISM_1 th] @
                   [POLY_EVALUATE_CONST; RING_POW; RING_ADD; RING_MUL;
                    RING_1])) THEN
    SUBGOAL_THEN
     `ring_add r (ring_1 r) (ring_mul r (ring_pow r q 2) s) IN
      ring_carrier(r:A ring)`
    ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EVALUATE_CONST];
    ALL_TAC] THEN
  (* Evaluation at s, and the residue map *)
  USE_THEN "ev" (MP_TAC o SPEC `s:A`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "evs") ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `ring_mul P (X:(1->num)->A) Tp IN ring_carrier P /\
    ring_mul P X (ring_mul P X Tp) IN ring_carrier P /\
    ring_add P X (ring_mul P X (ring_mul P X Tp)) IN ring_carrier P /\
    poly_const r (s:A) IN ring_carrier P /\
    ring_sub P (ring_add P X (ring_mul P X (ring_mul P X Tp)))
               (poly_const r s) IN ring_carrier P /\
    poly_const r (q:A) IN ring_carrier P /\
    ring_mul P (poly_const r q) X IN ring_carrier P /\
    poly_const r (ring_pow r q 2) IN ring_carrier P`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `ring_carrier(P:((1->num)->A)ring)`)) (concl th))))
    THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] RING_HOMOMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rho") THEN
  SUBGOAL_THEN
   `poly_evaluate r (x:(1->num)->A) (\v:1. s) =
    ring_add r (ring_1 r) (ring_mul r q s)`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(SPECL [`ring_1 P:(1->num)->A`;
                    `ring_mul P (poly_const r q) (X:(1->num)->A)`]
        (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th)))) THEN
    ASM_REWRITE_TAC[RING_1] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(SPECL [`poly_const r (q:A):(1->num)->A`; `X:(1->num)->A`]
        (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "evs" (fun th ->
      ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_1 th);
                   POLY_EVALUATE_CONST]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_evaluate r Tp (\v:1. (s:A)) =
    ring_sum r (1..p-1)
     (\i. ring_sum r (0..i-1)
           (\j. ring_pow r (ring_add r (ring_1 r) (ring_mul r q s)) j))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Tp" THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(ISPECL
       [`\i. ring_sum P (0..i-1) (\j. ring_pow P (x:(1->num)->A) j)`;
        `1..p-1`] (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUM th)))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(ISPECL [`\j. ring_pow P (x:(1->num)->A) j`; `0..i-1`]
       (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUM th)))) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FINITE_NUMSEG; RING_POW]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(SPECL [`x:(1->num)->A`; `j:num`]
        (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_coset r m (ring_add r (ring_1 r) (ring_mul r q (s:A))) =
    ring_1(quotient_ring r m) /\
    ring_of_num (quotient_ring r m) p = ring_0(quotient_ring r (m:A->bool))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_1; RING_COSET_EQ; RING_ADD; RING_1;
                   RING_MUL] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_add r (ring_1 r) (ring_mul r q s)) (ring_1 r) =
        ring_mul r q (s:A)` SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_sub r (ring_add r (ring_1 r) a) (ring_1 r) = (a:A)`) THEN
        ASM_SIMP_TAC[RING_MUL];
        ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]];
      USE_THEN "rho" (MP_TAC o SPEC `p:num` o
        MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]];
    ALL_TAC] THEN
  (* The double sum is p(p-1)/2 modulo m, hence in m as p is odd *)
  SUBGOAL_THEN `poly_evaluate r Tp (\v:1. (s:A)) IN m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_coset r m
       (ring_sum r (1..p-1)
         (\i. ring_sum r (0..i-1)
               (\j. ring_pow r (ring_add r (ring_1 r) (ring_mul r q s)) j))) =
      ring_0(quotient_ring r (m:A->bool))`
    MP_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_SUM]] THEN
    USE_THEN "rho" (fun th ->
      MP_TAC(ISPECL
       [`\i. ring_sum r (0..i-1)
              (\j. ring_pow r (ring_add r (ring_1 r) (ring_mul r q (s:A))) j)`;
        `1..p-1`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG; RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF] THEN
    SUBGOAL_THEN
     `ring_sum (quotient_ring r m) (1..p-1)
       (\i. ring_coset r m
             (ring_sum r (0..i-1)
               (\j. ring_pow r (ring_add r (ring_1 r) (ring_mul r q s)) j))) =
      ring_sum (quotient_ring r (m:A->bool)) (1..p-1)
       (\i. ring_of_num (quotient_ring r m) i)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "rho" (fun th ->
        MP_TAC(ISPECL
         [`\j. ring_pow r (ring_add r (ring_1 r) (ring_mul r q (s:A))) j`;
          `0..i-1`] (MATCH_MP RING_HOMOMORPHISM_SUM th))) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG; RING_POW; RING_ADD; RING_1; RING_MUL];
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[o_DEF] THEN
      SUBGOAL_THEN
       `!j. ring_coset r m
             (ring_pow r (ring_add r (ring_1 r) (ring_mul r q (s:A))) j) =
            ring_1(quotient_ring r m)`
      (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        USE_THEN "rho" (fun th ->
          MP_TAC(SPECL [`ring_add r (ring_1 r) (ring_mul r q (s:A))`; `j:num`]
            (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
        ANTS_TAC THENL [RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
        ASM_REWRITE_TAC[RING_POW_ONE];
        ALL_TAC] THEN
      SIMP_TAC[RING_SUM_CONST; FINITE_NUMSEG; RING_1; RING_MUL_RID;
               RING_OF_NUM; CARD_NUMSEG] THEN
      AP_TERM_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[RING_SUM_RING_OF_NUM_NUMSEG] THEN
    MP_TAC(SPEC `p:num` NSUM_NUMSEG_GAUSS_ODD) THEN
    ASM_REWRITE_TAC[divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
    ASM_REWRITE_TAC[RING_OF_NUM_MUL] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `poly_evaluate r Tp (\v:1. (s:A)) IN ring_carrier r`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  CONJ_TAC THENL
   [(* f(s) = s (s T(s)) is in m *)
    USE_THEN "evs" (fun th ->
      MP_TAC(SPECL
       [`ring_add P X (ring_mul P X (ring_mul P (X:(1->num)->A) Tp))`;
        `poly_const r (s:A):(1->num)->A`]
       (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(SPECL [`X:(1->num)->A`;
                    `ring_mul P X (ring_mul P (X:(1->num)->A) Tp)`]
       (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_ADD th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(SPECL [`X:(1->num)->A`; `ring_mul P (X:(1->num)->A) Tp`]
       (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "evs" (fun th ->
      MP_TAC(SPECL [`X:(1->num)->A`; `Tp:(1->num)->A`]
       (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[POLY_EVALUATE_CONST] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `poly_evaluate r Tp (\v:1. (s:A))`)) THEN
    SUBGOAL_THEN
     `ring_sub r (ring_add r s (ring_mul r s (ring_mul r s
        (poly_evaluate r Tp (\v:1. (s:A)))))) s =
      ring_mul r s (ring_mul r s (poly_evaluate r Tp (\v:1. s)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE `ring_sub r (ring_add r a b) a = (b:A)`) THEN
      ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[IN_RING_IDEAL_LMUL; RING_MUL]];
    ALL_TAC] THEN
  (* f' = x^(p-1), by differentiating the identity and cancelling c(q^2) *)
  SUBGOAL_THEN
   `!g:(1->num)->A. g IN ring_carrier P ==> ring_powerseries r g`
  (LABEL_TAC "ps") THENL
   [EXPAND_TAC "P" THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_IMP_POWERSERIES];
    ALL_TAC] THEN
  USE_THEN "key" (MP_TAC o AP_TERM `poly_deriv (r:A ring)`) THEN
  EXPAND_TAC "P" THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  SUBGOAL_THEN `poly_deriv r (x:(1->num)->A) = poly_const r q`
  ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN EXPAND_TAC "P" THEN EXPAND_TAC "X" THEN
    REWRITE_TAC[POLY_RING_CLAUSES] THEN
    MP_TAC(ISPECL [`r:A ring`; `poly_1 r:(1->num)->A`;
                   `poly_mul r (poly_const r q) (poly_var r (one:1)):
                    (1->num)->A`] POLY_DERIV_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_POLYNOMIAL_IMP_POWERSERIES THEN
      ASM_SIMP_TAC[RING_POLYNOMIAL_1; RING_POLYNOMIAL_MUL;
                   RING_POLYNOMIAL_CONST; RING_POLYNOMIAL_VAR];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `q:A`; `poly_var r (one:1):(1->num)->A`]
      POLY_DERIV_CMUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_POLYNOMIAL_IMP_POWERSERIES; RING_POLYNOMIAL_VAR];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[POLY_DERIV_1; POLY_DERIV_VAR; POLY_CONST_1] THEN
    REWRITE_TAC[POLY_CLAUSES] THEN
    ASM_SIMP_TAC[RING_ADD_LZERO; RING_MUL_RID; RING_MUL; RING_1;
                 RING_POLYNOMIAL_CONST; POLY_CONST; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial r (Tp:(1->num)->A) /\ ring_polynomial r (x:(1->num)->A) /\
    ring_polynomial r (X:(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `Tp IN ring_carrier(P:((1->num)->A)ring)` THEN
    UNDISCH_TAC `(x:(1->num)->A) IN ring_carrier P` THEN
    EXPAND_TAC "P" THEN EXPAND_TAC "X" THEN
    SIMP_TAC[POLY_RING_CLAUSES; IN_ELIM_THM; RING_POLYNOMIAL_VAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_powerseries r
     (poly_sub r (poly_add r (X:(1->num)->A) (poly_mul r X (poly_mul r X Tp)))
                 (poly_const r (s:A))) /\
    ring_powerseries r (poly_pow r (x:(1->num)->A) p) /\
    ring_powerseries r
     (poly_const r (ring_add r (ring_1 r) (ring_mul r (ring_pow r q 2) s))
      :(1->num)->A) /\
    ring_powerseries r (x:(1->num)->A)`
  STRIP_ASSUME_TAC THENL [POLY_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_DERIV_CMUL; POLY_DERIV_SUB; POLY_DERIV_POW;
               POLY_DERIV_CONST; RING_POW] THEN
  REWRITE_TAC[POLY_CLAUSES] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `poly_deriv r (ring_sub P (ring_add P X (ring_mul P X (ring_mul P X Tp)))
                             (poly_const r (s:A))) IN ring_carrier P`
  ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC POLY_DERIV_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_deriv r (ring_sub P (ring_add P X (ring_mul P X (ring_mul P X Tp)))
                             (poly_const r (s:A))) =
    ring_pow P (x:(1->num)->A) (p - 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC
     [`P:((1->num)->A)ring`; `poly_const r (ring_pow r q 2):(1->num)->A`] THEN
    ASM_SIMP_TAC[RING_POW] THEN CONJ_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[POLY_RING_CLAUSES; POLY_CONST_EQ_0] THEN
      ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      not(can (find_term ((=) `poly_0 (r:A ring):(1->num)->A`)) (concl th)) &&
      lhand(lhs(concl th)) = `poly_const r (ring_pow r q 2):(1->num)->A`)) THEN
    FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) o
      check (fun th -> concl th =
        `ring_homomorphism(r,(P:((1->num)->A)ring)) (poly_const (r:A ring))`))
    THEN
    MATCH_MP_TAC(RING_RULE
     `ring_sub r (ring_mul r c (ring_mul r c y)) (ring_0 r) =
      ring_mul r (ring_pow r c 2) (y:B)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  (* f'(s) = (1 + q s)^(p-1) is 1 modulo m *)
  ASM_REWRITE_TAC[] THEN
  USE_THEN "evs" (fun th ->
    MP_TAC(SPECL [`x:(1->num)->A`; `p - 1`]
      (BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_coset r m
     (ring_pow r (ring_add r (ring_1 r) (ring_mul r q (s:A))) (p - 1)) =
    ring_1(quotient_ring r m)`
  MP_TAC THENL
   [USE_THEN "rho" (fun th ->
      MP_TAC(SPECL [`ring_add r (ring_1 r) (ring_mul r q (s:A))`; `p - 1`]
        (MATCH_MP RING_HOMOMORPHISM_POW th))) THEN
    ANTS_TAC THENL [RING_CARRIER_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_POW; RING_ADD; RING_1; RING_MUL;
               QUOTIENT_RING_1] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_1] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`;
                 `ring_pow r (ring_add r (ring_1 r) (ring_mul r q (s:A)))
                            (p - 1)`]
    RING_COSET_EQ_IDEAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_COSET_EQ_IDEAL; RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Principal units. For a ring r and an ideal m, principal_units r m k is    *)
(* the set of units u with u - 1 in m^k, a subgroup of the unit group        *)
(* (PRINCIPAL_UNITS_SUBGROUP), all units for k = 0, decreasing in k. For r   *)
(* local with maximal ideal m, 1 + x is in U^(k) for x in m^k, k >= 1        *)
(* (PRINCIPAL_UNITS_ONE_ADD), U^(1) is the kernel of the residue map on      *)
(* units (PRINCIPAL_UNITS_1), and U/U^(1) is isomorphic to the unit group    *)
(* of r/m (ISOMORPHIC_QUOTIENT_PRINCIPAL_UNITS_1), so it has |r/m| - 1       *)
(* elements when r/m is finite (CARD_QUOTIENT_PRINCIPAL_UNITS_1).            *)
(*                                                                           *)
(* In a DVR with q = |r/m| finite, m^k/m^(k+n) has q^n elements              *)
(* (CARD_IMAGE_RING_COSET_IDEAL_POW, from IDEAL_NORM_IDEAL_POW of            *)
(* ANT/ideal_norm.ml). As u U^(k+n) = v U^(k+n) iff u - v is in m^(k+n)      *)
(* (PRINCIPAL_UNITS_DIV), the cosets of U^(k+n) in U^(k) correspond to those *)
(* of m^(k+n) in m^k for k >= 1, so [U^(k):U^(k+n)] = q^n                    *)
(* (CARD_QUOTIENT_PRINCIPAL_UNITS_ADD).                                      *)
(* Likewise the cosets of U^(k) in U correspond to the classes of units in   *)
(* r/m^k, those outside m/m^k, so [U:U^(k)] = (q - 1) q^(k - 1)              *)
(* (CARD_QUOTIENT_PRINCIPAL_UNITS, for an abstract DVR).                     *)
(* ------------------------------------------------------------------------- *)

let principal_units = new_definition
 `principal_units (r:A ring) (m:A->bool) k =
        {u | ring_unit r u /\ ring_sub r u (ring_1 r) IN ideal_pow r m k}`;;

let PRINCIPAL_UNITS_SUBSET = prove
 (`!r (m:A->bool) k. principal_units r m k SUBSET group_carrier(unit_group r)`,
  REWRITE_TAC[principal_units; UNIT_GROUP] THEN SET_TAC[]);;

let PRINCIPAL_UNITS_0 = prove
 (`!r (m:A->bool). principal_units r m 0 = group_carrier(unit_group r)`,
  REWRITE_TAC[principal_units; IDEAL_POW_0; UNIT_GROUP; EXTENSION;
              IN_ELIM_THM] THEN
  MESON_TAC[RING_SUB; RING_1; ring_unit]);;

let PRINCIPAL_UNITS_SUBGROUP = prove
 (`!r (m:A->bool) k. principal_units r m k subgroup_of unit_group r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[subgroup_of; principal_units; UNIT_GROUP; SUBSET;
              IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`] RING_IDEAL_IDEAL_POW) THEN
  SPEC_TAC(`ideal_pow r (m:A->bool) k`,`j:A->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_1; RING_SUB_REFL; RING_1; IN_RING_IDEAL_0];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_INV] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ ring_inv r u IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ring_unit; RING_UNIT_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_inv r u) (ring_1 r):A =
      ring_neg r (ring_mul r (ring_inv r u) (ring_sub r u (ring_1 r)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `u:A`] RING_MUL_LINV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       `ring_sub r (ring_inv r u) (ring_mul r (ring_inv r u) u):A` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; RING_TAC];
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier r /\ (v:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_mul r u v) (ring_1 r):A =
      ring_add r (ring_mul r (ring_sub r u (ring_1 r)) v)
                 (ring_sub r v (ring_1 r))`
    SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]]);;

let PRINCIPAL_UNITS_ANTIMONO = prove
 (`!r (m:A->bool) k l.
        m SUBSET ring_carrier r /\ k <= l
        ==> principal_units r m l SUBSET principal_units r m k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[principal_units] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`; `l:num`]
    IDEAL_POW_ANTIMONO) THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let PRINCIPAL_UNITS_ONE_ADD = prove
 (`!r (m:A->bool) k x.
        local_ring r /\ maximal_ideal r m /\ 1 <= k /\
        x IN ideal_pow r m k
        ==> ring_add r (ring_1 r) x IN principal_units r m k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(x:A) IN m /\ x IN ring_carrier r` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `k:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET] THEN
    ASM_MESON_TAC[SUBSET; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_sub r (ring_add r (ring_1 r) (x:A)) (ring_1 r) = x`] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_add r (ring_1 r) x IN (m:A->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IN_ELIM_THM; RING_ADD; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_add r (ring_1 r) x:A`;
                 `x:A`] IN_RING_IDEAL_SUB) THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_sub r (ring_add r (ring_1 r) (x:A)) x = ring_1 r`] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP MAXIMAL_IMP_PROPER_IDEAL) THEN
  REWRITE_TAC[PROPER_IDEAL_ALT] THEN
  ASM_MESON_TAC[RING_IDEAL_EQ_CARRIER]);;

let PRINCIPAL_UNITS_1 = prove
 (`!r (m:A->bool).
        ring_ideal r m
        ==> principal_units r m 1 =
            group_kernel (unit_group r,unit_group(quotient_ring r m))
                         (ring_coset r m)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[principal_units; group_kernel; IDEAL_POW_1; UNIT_GROUP;
               QUOTIENT_RING_1] THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `u:A` THEN ASM_CASES_TAC `ring_unit r (u:A)` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC RING_COSET_EQ THEN ASM_MESON_TAC[ring_unit; RING_1]);;

let PRINCIPAL_UNITS_DIV = prove
 (`!r (m:A->bool) j x y.
        ring_unit r x /\ ring_unit r y
        ==> (group_div (unit_group r) x y IN principal_units r m j <=>
             ring_sub r x y IN ideal_pow r m j)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_div; UNIT_GROUP; principal_units; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
  SUBGOAL_THEN
   `(x:A) IN ring_carrier r /\ y IN ring_carrier r /\
    ring_inv r y IN ring_carrier r /\ ring_mul r (ring_inv r y) y = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit; RING_UNIT_INV; RING_MUL_LINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `j:num`] RING_IDEAL_IDEAL_POW) THEN
  SPEC_TAC(`ideal_pow r (m:A->bool) j`,`J:A->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  EQ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `ring_sub r x y:A =
      ring_mul r (ring_sub r (ring_mul r x (ring_inv r y)) (ring_1 r)) y`
    SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `ring_sub r (ring_mul r x (ring_inv r y)) (ring_1 r):A =
      ring_mul r (ring_sub r x y) (ring_inv r y)`
    SUBST1_TAC THENL
     [RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]]]);;

let CARD_IMAGE_RING_COSET_IDEAL_POW = prove
 (`!r (m:A->bool) k n.
        DVR r /\ maximal_ideal r m /\ FINITE(ring_carrier(quotient_ring r m))
        ==> FINITE(IMAGE (ring_coset r (ideal_pow r m (k + n)))
                         (ideal_pow r m k)) /\
            CARD(IMAGE (ring_coset r (ideal_pow r m (k + n)))
                       (ideal_pow r m k)) =
            CARD(ring_carrier(quotient_ring r m)) EXP n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  SUBGOAL_THEN `~(m = {ring_0 r:A})` ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_MAXIMAL_IDEAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k + n:num`]
    IDEAL_NORM_IDEAL_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`] IDEAL_NORM_IDEAL_POW) THEN
  ASM_REWRITE_TAC[ideal_norm] THEN
  DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(CARD(ring_carrier(quotient_ring r (m:A->bool))) = 0)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARD_EQ_0] THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `ring_0(quotient_ring r (m:A->bool))` THEN
    REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (ring_coset r (ideal_pow r m (k + n)))
                 (ideal_pow r (m:A->bool) k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `ring_carrier(quotient_ring r (ideal_pow r (m:A->bool) (k + n)))` THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `a:A` THEN
    REWRITE_TAC[] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; RING_IDEAL_IDEAL_POW; SUBSET];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`r:A ring`; `ideal_pow r (m:A->bool) (k + n)`;
                 `ideal_pow r (m:A->bool) k`] CARD_QUOTIENT_RING_CHAIN) THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; IDEAL_POW_ANTIMONO;
               RING_IDEAL_IMP_SUBSET; LE_ADD] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  REWRITE_TAC[EXP_ADD; EQ_MULT_LCANCEL; EXP_EQ_0] THEN
  ASM_REWRITE_TAC[]);;

let CARD_QUOTIENT_PRINCIPAL_UNITS_ADD = prove
 (`!r (m:A->bool) k n.
        DVR r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ 1 <= k
        ==> FINITE(group_carrier(quotient_group
                    (subgroup_generated (unit_group r) (principal_units r m k))
                    (principal_units r m (k + n)))) /\
            CARD(group_carrier(quotient_group
                  (subgroup_generated (unit_group r) (principal_units r m k))
                  (principal_units r m (k + n)))) =
            CARD(ring_carrier(quotient_ring r m)) EXP n`,
  let lemma = prove
   (`!(f:A->B) s t. BIJ f s t /\ FINITE t ==> FINITE s /\ CARD s = CARD t`,
    REWRITE_TAC[BIJ; INJ; SURJ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `t = IMAGE (f:A->B) s` SUBST_ALL_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A->B`; `s:A->bool`] FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `principal_units r (m:A->bool) (k + n) SUBSET principal_units r m k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_ANTIMONO THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\u. ring_coset r (ideal_pow r m (k + n)) (ring_sub r u (ring_1 r)))
          (principal_units r (m:A->bool) k) =
    IMAGE (ring_coset r (ideal_pow r m (k + n))) (ideal_pow r m k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THENL
     [EXISTS_TAC `ring_sub r u (ring_1 r):A` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `(u:A) IN principal_units r m k` THEN
      SIMP_TAC[principal_units; IN_ELIM_THM];
      EXISTS_TAC `ring_add r (ring_1 r) u:A` THEN
      ASM_SIMP_TAC[PRINCIPAL_UNITS_ONE_ADD] THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
        ASM_SIMP_TAC[RING_RULE
         `ring_sub r (ring_add r (ring_1 r) (u:A)) (ring_1 r) = u`]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN principal_units r (m:A->bool) k /\
          y IN principal_units r m k
          ==> (ring_coset r (ideal_pow r m (k + n))
                (ring_sub r x (ring_1 r)) =
               ring_coset r (ideal_pow r m (k + n))
                (ring_sub r y (ring_1 r)) <=>
               group_div (unit_group r) x y IN principal_units r m (k + n))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit r (x:A) /\ ring_unit r (y:A)` STRIP_ASSUME_TAC
    THENL
     [MAP_EVERY UNDISCH_TAC
       [`(x:A) IN principal_units r m k`; `(y:A) IN principal_units r m k`] THEN
      REWRITE_TAC[principal_units; IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PRINCIPAL_UNITS_DIV] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier r /\ (y:A) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_COSET_EQ o lhand o snd) THEN
    ASM_SIMP_TAC[RING_SUB; RING_1; RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_RULE
     `ring_sub r (ring_sub r (x:A) (ring_1 r)) (ring_sub r y (ring_1 r)) =
      ring_sub r x y`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (unit_group r) (principal_units r (m:A->bool) k)`;
    `principal_units r (m:A->bool) (k + n)`;
    `\u:A. ring_coset r (ideal_pow r m (k + n)) (ring_sub r u (ring_1 r))`;
    `IMAGE (ring_coset r (ideal_pow r (m:A->bool) (k + n)))
           (ideal_pow r m k)`]
   QUOTIENT_GROUP_BIJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 PRINCIPAL_UNITS_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                 ABELIAN_UNIT_GROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
                 SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
                 GROUP_DIV_SUBGROUP_GENERATED];
    DISCH_THEN(X_CHOOSE_TAC `g:(A->bool)->(A->bool)`)] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`; `n:num`]
    CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:(A->bool)->(A->bool)`;
    `group_carrier(quotient_group
      (subgroup_generated (unit_group r) (principal_units r (m:A->bool) k))
      (principal_units r m (k + n)))`;
    `IMAGE (ring_coset r (ideal_pow r (m:A->bool) (k + n)))
           (ideal_pow r m k)`] lemma) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let CARD_QUOTIENT_PRINCIPAL_UNITS = prove
 (`!r (m:A->bool) k.
        DVR r /\ maximal_ideal r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ 1 <= k
        ==> FINITE(group_carrier(quotient_group (unit_group r)
                                  (principal_units r m k))) /\
            CARD(group_carrier(quotient_group (unit_group r)
                                (principal_units r m k))) =
            (CARD(ring_carrier(quotient_ring r m)) - 1) *
            CARD(ring_carrier(quotient_ring r m)) EXP (k - 1)`,
  let lemma = prove
   (`!(f:A->B) s t. BIJ f s t /\ FINITE t ==> FINITE s /\ CARD s = CARD t`,
    REWRITE_TAC[BIJ; INJ; SURJ] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `t = IMAGE (f:A->B) s` SUBST_ALL_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`f:A->B`; `s:A->bool`] FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0 r:A})` ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_MAXIMAL_IDEAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `J = ideal_pow r (m:A->bool) k` THEN
  SUBGOAL_THEN `ring_ideal r (J:A->bool) /\ J SUBSET m` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `k:num`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ring_unit r (x:A) /\ ring_unit r (y:A)
          ==> (ring_coset r (J:A->bool) x = ring_coset r J y <=>
               group_div (unit_group r) x y IN principal_units r m k)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[PRINCIPAL_UNITS_DIV] THEN
    MATCH_MP_TAC RING_COSET_EQ THEN ASM_SMT_TAC[ring_unit];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group r:A group`; `principal_units r (m:A->bool) k`;
    `ring_coset r (J:A->bool)`;
    `IMAGE (ring_coset r (J:A->bool)) {u:A | ring_unit r u}`]
   QUOTIENT_GROUP_BIJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; ABELIAN_GROUP_NORMAL_SUBGROUP;
                 PRINCIPAL_UNITS_SUBGROUP] THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_TAC `g:(A->bool)->(A->bool)`)] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r (J:A->bool)) {u:A | ring_unit r u} =
    ring_carrier(quotient_ring r J) DIFF IMAGE (ring_coset r J) (m:A->bool)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!u:A. u IN ring_carrier r ==> (ring_unit r u <=> ~(u IN m))`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u v:A. u IN ring_carrier r /\ v IN m /\
              ring_coset r J u = ring_coset r J v
              ==> u IN m`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub r u v IN (J:A->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_COSET_EQ]; ALL_TAC] THEN
      SUBGOAL_THEN `u:A = ring_add r (ring_sub r u v) v` SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE `ring_add r (ring_sub r u v) v = u:A`];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DIFF; IN_ELIM_THM; IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_unit]; ALL_TAC] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]];
      X_GEN_TAC `c:A->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
        ASSUME_TAC) THEN
      EXISTS_TAC `a:A` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`] IDEAL_NORM_IDEAL_POW) THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `(k:num) - 1`]
    CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= (k:num) ==> 1 + k - 1 = k`; IDEAL_POW_1] THEN
  ASM_REWRITE_TAC[ideal_norm] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset r (J:A->bool)) (m:A->bool) SUBSET
    ring_carrier(quotient_ring r J)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_RING_CARRIER] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(IMAGE (ring_coset r (J:A->bool)) {u:A | ring_unit r u})`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FINITE_DIFF]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g:(A->bool)->(A->bool)`;
    `group_carrier(quotient_group (unit_group r)
                    (principal_units r (m:A->bool) k))`;
    `IMAGE (ring_coset r (J:A->bool)) {u:A | ring_unit r u}`] lemma) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[CARD_DIFF] THEN
  UNDISCH_TAC `1 <= k` THEN
  SPEC_TAC(`CARD(ring_carrier(quotient_ring r (m:A->bool)))`,`q:num`) THEN
  SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[ARITH; SUC_SUB1; EXP] THEN
  REWRITE_TAC[RIGHT_SUB_DISTRIB; MULT_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* n-th powers of principal units, where n generates m^e in a DVR. For x in  *)
(* r, (1 + x)^n = 1 + n x + x^2 y for some y (RING_POW_ONE_ADD_EXPANSION),   *)
(* and a - b in an ideal j gives a^n - b^n in j (RING_POW_SUB_IN_IDEAL). If  *)
(* z in U^(k) with k > e has z^n = 1, then z - 1 in m^j gives n (z - 1) in   *)
(* m^(2 j) and so z - 1 in m^(j+1); by the Krull intersection theorem z = 1  *)
(* (PRINCIPAL_UNITS_POW_EQ_1).                                               *)
(* If v is in U^(e+j) with j > e, then v = 1 + n y with y in m^j, and s = 1  *)
(* + y is in U^(j) with s^n - v in m^(e+j+1) (PRINCIPAL_UNITS_POW_STEP).     *)
(* Iterating by dependent choice and taking the limit, every w in U^(k+e)    *)
(* with k > e is u^n for some u in U^(k) when r is complete                  *)
(* (PRINCIPAL_UNITS_POW_SURJECTIVE).                                         *)
(* Iterating, every w in U^(j+ke) with j > e is the n^k-th power of an       *)
(* element of U^(j) (PRINCIPAL_UNITS_POW_EXP_SURJECTIVE). So if r/m has      *)
(* characteristic l, l prime with (l) = m^e, and n = l^a n' with a = index l *)
(* n and l not dividing n', then n' is a unit and every u with u - 1 in      *)
(* m^(1+(a+1)e) is the n-th power of an element of U^(1): the l^a-th root    *)
(* lies in U^(1+e), and its n'-th root comes from the case e = 0             *)
(* (DVR_UNIT_POWER_DEPTH; the admissible depth at a place above l). If (n) = *)
(* m^e and e <= k, the n-th power maps U^(k) into U^(k+e)                    *)
(* (PRINCIPAL_UNITS_POW); for a complete DVR r of characteristic 0 with      *)
(* finite residue field and n nonzero, [r^x : r^xn] = |mu_n(r)| |r/(n)| and  *)
(* [K^x : K^xn] = n |mu_n(r)| |r/(n)| for K = fraction_ring r                *)
(* (DVR_UNITS_MOD_POWERS), with V = U^(e+1), W = U^(2e+1) and the index of   *)
(* n-th powers; the fraction field comes from [k^x : k^xn] = n [r^x : r^xn]  *)
(* for any field of fractions (DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS); and *)
(* |r/(a)| = q^(v(a)) for a DVR with finite residue field                    *)
(* (DVR_CARD_QUOTIENT_IDEAL_GENERATED).                                      *)
(* ------------------------------------------------------------------------- *)

let RING_POW_ONE_ADD_EXPANSION = prove
 (`!r x:A n.
        x IN ring_carrier r
        ==> ?y. y IN ring_carrier r /\
                ring_pow r (ring_add r (ring_1 r) x) n =
                ring_add r (ring_add r (ring_1 r)
                                       (ring_mul r (ring_of_num r n) x))
                           (ring_mul r (ring_pow r x 2) y)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `ring_0 r:A` THEN
    ASM_SIMP_TAC[ring_pow; RING_OF_NUM_0; RING_0] THEN RING_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_add r (ring_add r y (ring_of_num r n)) (ring_mul r x y):A` THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_OF_NUM] THEN
    ASM_REWRITE_TAC[ring_pow; ring_of_num] THEN
    MP_TAC(ISPECL [`r:A ring`; `n:num`] RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW_2] THEN RING_TAC]);;

let PRINCIPAL_UNITS_POW_EQ_1 = prove
 (`!r (m:A->bool) n e k z.
        DVR r /\ maximal_ideal r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < k /\
        z IN principal_units r m k /\ ring_pow r z n = ring_1 r
        ==> z = ring_1 r`,
  let lemma = prove
   (`!r p (s:A) x m n.
          dedekind_domain r /\ prime_ideal r p /\ ~(p = {ring_0 r}) /\
          s IN ring_carrier r /\ ~(s IN ideal_pow r p (m + 1)) /\
          x IN ring_carrier r /\ ring_mul r s x IN ideal_pow r p (m + n)
          ==> x IN ideal_pow r p n`,
    (* ANT/dedekind.ml *)
    ACCEPT_TAC DEDEKIND_IDEAL_POW_MUL_CANCEL) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DVR_IMP_DEDEKIND) THEN
  SUBGOAL_THEN `integral_domain(r:A ring) /\ noetherian_ring r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR; PID_IMP_INTEGRAL_DOMAIN; PID_IMP_NOETHERIAN_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0 r:A})` ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_MAXIMAL_IDEAL_NONZERO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = ring_carrier r:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL_ALT]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num r n IN ideal_pow r (m:A->bool) (e + 1))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `ideal_pow r (m:A->bool) e SUBSET ideal_pow r m (e + 1)`
    MP_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> is_eq(concl th) &&
                  is_comb(lhs(concl th)) &&
                  fst(strip_comb(lhs(concl th))) =
                  `ideal_generated:A ring->(A->bool)->A->bool`)) THEN
      MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; RING_IDEAL_IDEAL_POW];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `ideal_pow r (m:A->bool) (e + 1) SUBSET ideal_pow r m e`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN
      ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ideal_pow r (m:A->bool) e = ideal_pow r m (e + 1)` MP_TAC
    THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[DEDEKIND_IDEAL_POW_EQ] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. ring_sub r z (ring_1 r) IN ideal_pow r (m:A->bool) (k + d)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [UNDISCH_TAC `(z:A) IN principal_units r m k` THEN
      SIMP_TAC[principal_units; IN_ELIM_THM; ADD_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
     [UNDISCH_TAC `(z:A) IN principal_units r m k` THEN
      SIMP_TAC[principal_units; IN_ELIM_THM; ring_unit];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub r z (ring_1 r) IN ring_carrier r /\
      z = ring_add r (ring_1 r) (ring_sub r z (ring_1 r):A)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_1] THEN RING_TAC; ALL_TAC] THEN
    ABBREV_TAC `x = ring_sub r z (ring_1 r):A` THEN
    MP_TAC(ISPECL [`r:A ring`; `x:A`; `n:num`] RING_POW_ONE_ADD_EXPANSION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_mul r (ring_of_num r n) x IN
      ideal_pow r (m:A->bool) (e + (2 * (k + d) - e))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `(e:num) + (2 * (k + d) - e) = (k + d) + (k + d)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul r (ring_of_num r n) x:A =
        ring_neg r (ring_mul r (ring_mul r x x) y)`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ring_pow r (ring_add r (ring_1 r) x) n:A =
          ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_of_num r n) x))
                   (ring_mul r (ring_pow r x 2) y)` THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check
          (fun th -> concl th = `z:A = ring_add r (ring_1 r) x`)) THEN
        ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_POW_2] THEN
        MP_TAC(ISPECL [`r:A ring`; `n:num`] RING_OF_NUM) THEN
        SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN
        DISCH_TAC THEN RING_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC IN_RING_IDEAL_NEG THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
      SUBGOAL_THEN
       `ideal_pow r (m:A->bool) ((k + d) + (k + d)) =
        ideal_prod r (ideal_pow r m (k + d)) (ideal_pow r m (k + d))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC IDEAL_POW_ADD THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
        MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `ring_of_num r n:A`; `x:A`;
                   `e:num`; `2 * (k + d) - (e:num)`] lemma) THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL; RING_OF_NUM] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(k:num) + SUC d`;
                   `2 * (k + d) - (e:num)`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
    ANTS_TAC THENL [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] KRULL_INTERSECTION_DOMAIN) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_PROPER_IDEAL] THEN
  REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_sub r z (ring_1 r):A`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `j:num`; `(k:num) + j`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET; LE_ADD;
                 ARITH_RULE `(j:num) <= k + j`] THEN
    ASM SET_TAC[];
    SUBGOAL_THEN `(z:A) IN ring_carrier r` MP_TAC THENL
     [UNDISCH_TAC `(z:A) IN principal_units r m k` THEN
      SIMP_TAC[principal_units; IN_ELIM_THM; ring_unit];
      MESON_TAC[RING_SUB_EQ_0; RING_1]]]);;

let PRINCIPAL_UNITS_POW_STEP = prove
 (`!r (m:A->bool) n e j v.
        DVR r /\ maximal_ideal r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < j /\
        v IN principal_units r m (e + j)
        ==> ?s. s IN principal_units r m j /\
                ring_sub r (ring_pow r s n) v IN ideal_pow r m (e + j + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (v:A) /\ ring_sub r v (ring_1 r) IN ideal_pow r m (e + j)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(v:A) IN principal_units r m (e + j)` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?y:A. y IN ideal_pow r m j /\
          ring_sub r v (ring_1 r) = ring_mul r (ring_of_num r n) y`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `ring_of_num r n:A`;
                   `ideal_pow r (m:A->bool) j`] IDEAL_PROD_SCALE) THEN
    REWRITE_TAC[RING_OF_NUM; RING_IDEAL_IDEAL_POW] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM IDEAL_POW_ADD; RING_IDEAL_IMP_SUBSET] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s:A->bool. ring_sub r v (ring_1 r) IN s`) THEN
    ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add r (ring_1 r) y:A` THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRINCIPAL_UNITS_ONE_ADD THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `e:num < j` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A`; `n:num`] RING_POW_ONE_ADD_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_of_num r n) y))
                 (ring_mul r (ring_pow r y 2) w)) v:A =
    ring_mul r (ring_mul r y y) w`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_sub r v (ring_1 r):A = ring_mul r (ring_of_num r n) y` THEN
    ASM_SIMP_TAC[RING_POW_2] THEN
    MP_TAC(ISPECL [`r:A ring`; `n:num`] RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(e:num) + j + 1`; `(j:num) + j`]
    IDEAL_POW_ANTIMONO) THEN
  ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET] THEN
  ANTS_TAC THENL [UNDISCH_TAC `e:num < j` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
  SUBGOAL_THEN
   `ideal_pow r (m:A->bool) (j + j) =
    ideal_prod r (ideal_pow r m j) (ideal_pow r m j)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IDEAL_POW_ADD THEN ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET];
    MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN ASM_REWRITE_TAC[]]);;

let PRINCIPAL_UNITS_POW_SURJECTIVE = prove
 (`!r (m:A->bool) n e k w.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < k /\
        w IN principal_units r m (k + e)
        ==> ?u. u IN principal_units r m k /\ ring_pow r u n = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (w:A) /\ w IN ring_carrier r /\
    ring_sub r w (ring_1 r) IN ideal_pow r m (e + k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w:A) IN principal_units r m (k + e)` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
    REWRITE_TAC[ARITH_RULE `(k:num) + e = e + k`] THEN
    MESON_TAC[ring_unit];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i (u:A). u IN principal_units r m k /\
               ring_sub r (ring_pow r u n) w IN ideal_pow r m (e + k + i)`;
    `\i (u:A) u'. ring_sub r u' u IN ideal_pow r m (k + i)`]
   DEPENDENT_CHOICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `ring_1 r:A` THEN
      REWRITE_TAC[ADD_CLAUSES; RING_POW_ONE] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`]
          PRINCIPAL_UNITS_SUBGROUP) THEN
        SIMP_TAC[subgroup_of; UNIT_GROUP];
        SUBGOAL_THEN
         `ring_sub r (ring_1 r) w:A = ring_neg r (ring_sub r w (ring_1 r))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[RING_RULE
           `ring_sub r (ring_1 r) w = ring_neg r (ring_sub r w (ring_1 r)):A`];
          MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
          ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `u:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_unit r (u:A) /\ u IN ring_carrier r` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `(u:A) IN principal_units r m k` THEN
      REWRITE_TAC[principal_units; IN_ELIM_THM] THEN MESON_TAC[ring_unit];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit r (ring_pow r u n:A) /\ ring_pow r u n IN ring_carrier r /\
      ring_inv r (ring_pow r u n) IN ring_carrier r /\
      ring_mul r (ring_pow r u n) (ring_inv r (ring_pow r u n)) = ring_1 r`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_unit r (ring_pow r u n:A)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_POW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_pow r u n IN ring_carrier r /\
        ring_inv r (ring_pow r u n) IN ring_carrier r:A->bool`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_unit; RING_UNIT_INV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      TRANS_TAC EQ_TRANS
       `ring_mul r (ring_inv r (ring_pow r u n)) (ring_pow r u n):A` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL_LINV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul r w (ring_inv r (ring_pow r u n)) IN
      principal_units r (m:A->bool) (e + (k + i))`
    ASSUME_TAC THENL
     [REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_mul r w (ring_inv r (ring_pow r u n))) (ring_1 r):A =
        ring_mul r (ring_neg r (ring_sub r (ring_pow r u n) w))
                   (ring_inv r (ring_pow r u n))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sub r (ring_mul r w (ring_inv r (ring_pow r u n)))
                     (ring_mul r (ring_pow r u n)
                                 (ring_inv r (ring_pow r u n))):A` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[RING_RULE
           `ring_sub r (ring_mul r w z) (ring_mul r x z) =
            ring_mul r (ring_neg r (ring_sub r x w)) (z:A)`]];
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
        MATCH_MP_TAC IN_RING_IDEAL_NEG THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; ADD_ASSOC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `e:num`; `(k:num) + i`;
                   `ring_mul r w (ring_inv r (ring_pow r u n)):A`]
      PRINCIPAL_UNITS_POW_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_unit r (s:A) /\ s IN ring_carrier r /\
                  ring_sub r s (ring_1 r) IN ideal_pow r m (k + i)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(s:A) IN principal_units r m (k + i)` THEN
      REWRITE_TAC[principal_units; IN_ELIM_THM] THEN MESON_TAC[ring_unit];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul r u s:A` THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`]
        PRINCIPAL_UNITS_SUBGROUP) THEN
      REWRITE_TAC[subgroup_of; UNIT_GROUP] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`; `(k:num) + i`]
        PRINCIPAL_UNITS_ANTIMONO) THEN
      ASM_REWRITE_TAC[LE_ADD] THEN ASM SET_TAC[];
      SUBGOAL_THEN `ring_pow r s n IN ring_carrier r:A->bool` ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_sub r (ring_pow r (ring_mul r u s) n) w:A =
        ring_mul r (ring_pow r u n)
         (ring_sub r (ring_pow r s n)
                     (ring_mul r w (ring_inv r (ring_pow r u n))))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_MUL_POW] THEN
        TRANS_TAC EQ_TRANS
         `ring_sub r (ring_mul r (ring_pow r u n) (ring_pow r s n))
                     (ring_mul r w
                       (ring_mul r (ring_pow r u n)
                                   (ring_inv r (ring_pow r u n)))):A` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[RING_MUL_RID];
          ASM_SIMP_TAC[RING_RULE
           `ring_sub r (ring_mul r x y) (ring_mul r w (ring_mul r x z)) =
            ring_mul r x (ring_sub r y (ring_mul r w (z:A)))`]];
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
        FIRST_X_ASSUM(MP_TAC o check
          (fun th -> can (find_term ((=) `ring_pow r (s:A) n`)) (concl th) &&
                     can (find_term
                       ((=) `ideal_pow:A ring->(A->bool)->num->A->bool`))
                     (concl th))) THEN
        REWRITE_TAC[ADD1; ADD_ASSOC]];
      SUBGOAL_THEN
       `ring_sub r (ring_mul r u s) u:A =
        ring_mul r u (ring_sub r s (ring_1 r))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_RULE
         `ring_sub r (ring_mul r u s) u =
          ring_mul r u (ring_sub r s (ring_1 r)):A`];
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i. (f:num->A) i IN principal_units r m k /\ f i IN ring_carrier r /\
        ring_sub r (ring_pow r (f i) n) w IN ideal_pow r m (e + k + i) /\
        ring_sub r (f(SUC i)) (f i) IN ideal_pow r m (k + i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(f:num->A) i IN principal_units r m k` MP_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[principal_units; IN_ELIM_THM] THEN MESON_TAC[ring_unit]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (MP_TAC o SPEC `f:num->A`)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `(k:num) + i`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(i:num) <= k + i`] THEN
    MATCH_MP_TAC(SET_RULE `(x:A) IN s ==> s SUBSET t ==> x IN t`) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `a:A` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ring_sub r a (ring_1 r) IN ideal_pow r (m:A->bool) k`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub r a (ring_1 r):A =
        ring_add r (ring_sub r a ((f:num->A) k)) (ring_sub r (f k) (ring_1 r))`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
         `ring_add r (ring_sub r a b) (ring_sub r b (ring_1 r)) =
          ring_sub r a (ring_1 r):A`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
        ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
        SUBGOAL_THEN `(f:num->A) k IN principal_units r m k` MP_TAC THENL
         [ASM_REWRITE_TAC[]; SIMP_TAC[principal_units; IN_ELIM_THM]]];
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `k:num`;
                     `ring_sub r a (ring_1 r):A`] PRINCIPAL_UNITS_ONE_ADD) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [UNDISCH_TAC `e:num < k` THEN ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_RULE
       `ring_add r (ring_1 r) (ring_sub r a (ring_1 r)) = a:A`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `ring_pow r a n:A`; `w:A`] RING_SUB_EQ_0) THEN
  ASM_SIMP_TAC[RING_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "sep" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_POW] THEN
  X_GEN_TAC `i:num` THEN
  SUBGOAL_THEN
   `ring_sub r (ring_pow r a n) w:A =
    ring_add r (ring_sub r (ring_pow r a n) (ring_pow r ((f:num->A) i) n))
               (ring_sub r (ring_pow r (f i) n) w)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
     `ring_add r (ring_sub r x y) (ring_sub r y w) = ring_sub r x (w:A)`) THEN
    ASM_SIMP_TAC[RING_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_POW_SUB_IN_IDEAL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW];
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `i:num`; `(e:num) + k + i`]
      IDEAL_POW_ANTIMONO) THEN
    ASM_REWRITE_TAC[ARITH_RULE `(i:num) <= e + k + i`] THEN ASM SET_TAC[]]);;

let PRINCIPAL_UNITS_POW_EXP_SURJECTIVE = prove
 (`!r (m:A->bool) n e j k w.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e < j /\
        w IN principal_units r m (j + k * e)
        ==> ?u. u IN principal_units r m j /\ ring_pow r u (n EXP k) = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  REPLICATE_TAC 5 DISCH_TAC THEN
  SPEC_TAC(`w:A`,`w:A`) THEN SPEC_TAC(`k:num`,`k:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EXP] THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN EXISTS_TAC `w:A` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_POW_1 THEN
    UNDISCH_TAC `(w:A) IN principal_units r m j` THEN
    SIMP_TAC[principal_units; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `e:num`; `j + k * e:num`;
                 `w:A`] PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `e < (j:num)` THEN ARITH_TAC;
      SUBGOAL_THEN `(j + k * e) + e = j + SUC k * (e:num)` SUBST1_TAC THENL
       [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[EXP] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A) IN principal_units r m j` THEN
    SIMP_TAC[principal_units; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW]);;

let PRINCIPAL_UNITS_POW = prove
 (`!r (m:A->bool) n e k u.
        DVR r /\ maximal_ideal r m /\
        ideal_generated r {ring_of_num r n} = ideal_pow r m e /\ e <= k /\
        u IN principal_units r m k
        ==> ring_pow r u n IN principal_units r m (k + e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit r (u:A) /\ ring_sub r u (ring_1 r) IN ideal_pow r m k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(u:A) IN principal_units r m k` THEN
    REWRITE_TAC[principal_units; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_unit]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub r u (ring_1 r) IN ring_carrier r /\
    u = ring_add r (ring_1 r) (ring_sub r u (ring_1 r)):A`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN RING_TAC; ALL_TAC] THEN
  ABBREV_TAC `y = ring_sub r u (ring_1 r):A` THEN
  REWRITE_TAC[principal_units; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_UNIT_POW] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    concl th = `u = ring_add r (ring_1 r) y:A`)) THEN
  MP_TAC(ISPECL [`r:A ring`; `y:A`; `n:num`] RING_POW_ONE_ADD_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_sub r
     (ring_add r (ring_add r (ring_1 r) (ring_mul r (ring_of_num r n) y))
                 (ring_mul r (ring_pow r y 2) w)) (ring_1 r):A =
    ring_add r (ring_mul r (ring_of_num r n) y) (ring_mul r (ring_mul r y y) w)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_POW_2] THEN
    MP_TAC(ISPECL [`r:A ring`; `n:num`] RING_OF_NUM) THEN
    SPEC_TAC(`ring_of_num r n:A`,`c:A`) THEN GEN_TAC THEN
    DISCH_TAC THEN RING_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[IDEAL_POW_ADD] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th =
      `ideal_generated r {ring_of_num r n:A} = ideal_pow r m e`)) THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_pow r (m:A->bool) (k + k)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[IDEAL_POW_ADD] THEN MATCH_MP_TAC RING_MUL_IN_IDEAL_PROD THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC IDEAL_POW_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC]]);;

let DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS = prove
 (`!r k (h:A->B) m n.
        DVR r /\ maximal_ideal r m /\ field_of_fractions (r,k) h /\
        ~(n = 0) /\
        FINITE(group_carrier(quotient_group (unit_group r)
                 {ring_pow r x n | x | ring_unit r x}))
        ==> group_carrier(quotient_group (unit_group k)
                 {ring_pow k x n | x | ring_unit k x}) HAS_SIZE
            n * CARD(group_carrier(quotient_group (unit_group r)
                       {ring_pow r x n | x | ring_unit r x}))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `dedekind_domain (r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAXIMAL_IDEAL_0]) THEN
    ASM_MESON_TAC[DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [PID] o
      CONJUNCT1 o GEN_REWRITE_RULE I [DVR]) THEN
    DISCH_THEN(MP_TAC o SPEC `m:A->bool`) THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; principal_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(t:A = ring_0 r)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ideal_generated r {ring_0 r:A} = m` THEN
    REWRITE_TAC[IDEAL_GENERATED_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit k ((h:A->B) t) /\
    dedekind_valuation (r,k) (h:A->B) m (h t) = &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(h:A->B) t IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_MONOMORPHISM_EQ_0] THEN
    ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; IDEAL_VALUATION_PRIME];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(r:A ring)`; `unit_group(k:B ring)`; `h:A->B`;
                 `dedekind_valuation (r,k) (h:A->B) m`; `(h:A->B) t`;
                 `n:num`]
    ABELIAN_GROUP_POWERS_INDEX_VALUATION) THEN
  REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [(* h is injective on the units *)
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    MESON_TAC[RING_UNIT_IN_CARRIER];
    (* v is additive on k^x *)
    ASM_SIMP_TAC[FIELD_UNIT; DEDEKIND_VALUATION_MUL];
    (* the image of r^x is the kernel of v *)
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `m:A->bool`]
      DVR_DEDEKIND_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CONJ_ASSOC]]);;

let DVR_UNITS_MOD_POWERS = prove
 (`!r (m:A->bool) n.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        ~(n = 0)
        ==> group_carrier(quotient_group (unit_group r)
                            {ring_pow r x n | x | ring_unit r x}) HAS_SIZE
            CARD {z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} *
            CARD(ring_carrier(quotient_ring r
                   (ideal_generated r {ring_of_num r n}))) /\
            group_carrier(quotient_group (unit_group(fraction_ring r))
                            {ring_pow (fraction_ring r) x n | x |
                             ring_unit (fraction_ring r) x}) HAS_SIZE
            n * CARD {z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} *
                CARD(ring_carrier(quotient_ring r
                       (ideal_generated r {ring_of_num r n})))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT2 o
      GEN_REWRITE_RULE I [HAS_SIZE]) THEN
    MATCH_MP_TAC DVR_FIELD_OF_FRACTIONS_UNITS_MOD_POWERS THEN
    MAP_EVERY EXISTS_TAC
     [`ring_fractionate r {a:A | ring_regular r a}`; `m:A->bool`] THEN
    ASM_REWRITE_TAC[FIELD_OF_FRACTIONS_FRACTION_RING] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[DVR; PID]; ASM_MESON_TAC[HAS_SIZE]]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num r n:A = ring_0 r)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ_0; DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?e. ideal_generated r {ring_of_num r n:A} = ideal_pow r m e`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_IDEAL_MAXIMAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0;
                    RING_OF_NUM];
    ALL_TAC] THEN
  (* V = U^(e+1) is mapped onto W = U^(2e+1) by the n-th power *)
  SUBGOAL_THEN
   `{ring_pow r v n | v | v IN principal_units r m (e + 1)} =
    principal_units r (m:A->bool) ((e + 1) + e)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `w:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PRINCIPAL_UNITS_POW THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_TAC THEN
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `n:num`; `e:num`; `e + 1`;
                     `w:A`] PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
      ASM_REWRITE_TAC[ARITH_RULE `e < e + 1`] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(quotient_group (unit_group r)
             (principal_units r (m:A->bool) ((e + 1) + e))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `(e + 1) + e`]
      CARD_QUOTIENT_PRINCIPAL_UNITS) THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= (e + 1) + e`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier r /\ ring_pow r z n = ring_1 r} =
    {x:A | ring_unit r x /\ ring_pow r x n = ring_1 r}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(z:A) IN ring_carrier r` THEN
    ASM_SMT_TAC[RING_UNIT_POW_EQ; RING_UNIT_1; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(ring_carrier(quotient_ring r
           (ideal_generated r {ring_of_num r n:A}))) =
    CARD(ring_carrier(quotient_ring r m)) EXP e`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `0`; `e:num`]
      CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; IDEAL_POW_0] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; SIMPLE_IMAGE;
                 ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `e + 1`; `e:num`]
    CARD_QUOTIENT_PRINCIPAL_UNITS_ADD) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= e + 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`unit_group(r:A ring)`;
                 `principal_units r (m:A->bool) (e + 1)`;
                 `principal_units r (m:A->bool) ((e + 1) + e)`; `n:num`]
    ABELIAN_GROUP_POWERS_INDEX) THEN
  REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP;
              PRINCIPAL_UNITS_SUBGROUP] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC PRINCIPAL_UNITS_ANTIMONO THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC PRINCIPAL_UNITS_POW_EQ_1 THEN
      MAP_EVERY EXISTS_TAC [`m:A->bool`; `n:num`; `e:num`; `e + 1`] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC];
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  MATCH_MP_TAC FINITE_QUOTIENT_GROUP_MONO THEN
  EXISTS_TAC `principal_units r (m:A->bool) ((e + 1) + e)` THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
               PRINCIPAL_UNITS_SUBGROUP] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `{ring_pow r x n | x | ring_unit r x} =
      IMAGE (\x. group_pow (unit_group r) x n)
            (group_carrier(unit_group(r:A ring)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[UNIT_GROUP_POW; UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `unit_group(r:A ring)` THEN
    SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_UNIT_GROUP;
             CARRIER_SUBGROUP_OF];
    UNDISCH_TAC
     `{ring_pow r v n | v | v IN principal_units r m (e + 1)} =
      principal_units r (m:A->bool) ((e + 1) + e)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `e + 1`]
      PRINCIPAL_UNITS_SUBSET) THEN
    REWRITE_TAC[UNIT_GROUP] THEN SET_TAC[]]);;

let DVR_CARD_QUOTIENT_IDEAL_GENERATED = prove
 (`!r (m:A->bool) a.
        DVR r /\ maximal_ideal r m /\ FINITE(ring_carrier(quotient_ring r m)) /\
        a IN ring_carrier r /\ ~(a = ring_0 r)
        ==> CARD(ring_carrier(quotient_ring r (ideal_generated r {a}))) =
            CARD(ring_carrier(quotient_ring r m)) EXP
            ideal_valuation r m (ideal_generated r {a})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `?e. ideal_generated r {a:A} = ideal_pow r m e`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DVR_IDEAL_MAXIMAL_POW THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dedekind_domain (r:A ring) /\ prime_ideal r m /\ ~(m = {ring_0 r})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MAXIMAL_IDEAL_0]) THEN
    ASM_MESON_TAC[DVR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[IDEAL_VALUATION_IDEAL_POW; IDEAL_VALUATION_PRIME;
               PRIME_IMP_RING_IDEAL; MULT_CLAUSES] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `0`; `e:num`]
    CARD_IMAGE_RING_COSET_IDEAL_POW) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; IDEAL_POW_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_POW; SIMPLE_IMAGE;
               ETA_AX]);;

let DVR_UNIT_POWER_DEPTH = prove
 (`!r (m:A->bool) l e n u.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\ prime l /\
        ring_char(quotient_ring r m) = l /\
        ideal_generated r {ring_of_num r l} = ideal_pow r m e /\ ~(n = 0) /\
        u IN ring_carrier r /\
        ring_sub r u (ring_1 r) IN ideal_pow r m (1 + (index l n + 1) * e)
        ==> ?z. z IN principal_units r m 1 /\ ring_pow r z n = u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  SUBGOAL_THEN `local_ring(r:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. ring_of_num r k IN (m:A->bool) <=> l divides k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `l:num`)) THEN
    REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o SPEC `k:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o
      MATCH_MP RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l = 1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `l:num`] INDEX_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_unit r (ring_of_num r q:A)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num r q:A` o
      GEN_REWRITE_RULE I [EXTENSION]) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `l:num`; `e:num`; `1 + e`;
                 `index l n`; `u:A`] PRINCIPAL_UNITS_POW_EXP_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `e < 1 + e`] THEN
    SUBGOAL_THEN `(1 + e) + index l n * e = 1 + (index l n + 1) * e`
    SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `u = ring_add r (ring_1 r) (ring_sub r u (ring_1 r):A)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `(u:A) IN ring_carrier r` THEN RING_TAC; ALL_TAC] THEN
    MATCH_MP_TAC PRINCIPAL_UNITS_ONE_ADD THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `z1:A` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `q:num`; `0`; `1`; `z1:A`]
    PRINCIPAL_UNITS_POW_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IDEAL_POW_0; IDEAL_GENERATED_SING_EQ_CARRIER; RING_OF_NUM;
                 ARITH] THEN
    MP_TAC(ISPECL [`r:A ring`; `m:A->bool`; `1`; `1 + e`]
      PRINCIPAL_UNITS_ANTIMONO) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= 1 + e`] THEN ASM SET_TAC[];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `z:A` THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier r` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:A) IN principal_units r m 1` THEN
    SIMP_TAC[principal_units; IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n:num`)) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM RING_POW_POW]);;

(* ------------------------------------------------------------------------- *)
(* The units of Z_p = padic_integer_ring p, with maximal ideal m = (p)       *)
(* (INTEGER_ADIC_COMPLETION). The residue field R/m has p elements, so the   *)
(* ring_of_num c, c < p, represent the residues and x^p == x mod m. For p    *)
(* odd, a unit u is congruent modulo p-th powers to the 1-unit u^(1-p);      *)
(* writing u^(1-p) = (1 + p c)(1 + p^2 t) and taking the p-th root of        *)
(* 1 + p^2 t by Hensel gives u = (1 + p c) w^p. If 1 + p c = (1 + p d) w^p   *)
(* then w^p == 1, so w == 1 and w^p == 1 mod p^2, giving c == d mod p.       *)
(* ------------------------------------------------------------------------- *)

let PADIC_INTEGER_RING_RESIDUES = prove
 (`!p. prime p
       ==> (!x. x IN ring_carrier(padic_integer_ring p)
                ==> ?c. c < p /\
                        ring_sub (padic_integer_ring p) x
                         (ring_of_num (padic_integer_ring p) c) IN
                        ideal_generated (padic_integer_ring p)
                         {padic_integer_map p (&p)}) /\
           (!c d. c < p /\ d < p /\
                  ring_sub (padic_integer_ring p)
                   (ring_of_num (padic_integer_ring p) c)
                   (ring_of_num (padic_integer_ring p) d) IN
                  ideal_generated (padic_integer_ring p)
                   {padic_integer_map p (&p)}
                  ==> c = d) /\
           (!x. x IN ring_carrier(padic_integer_ring p)
                ==> ring_sub (padic_integer_ring p)
                     (ring_pow (padic_integer_ring p) x p) x IN
                    ideal_generated (padic_integer_ring p)
                     {padic_integer_map p (&p)})`,
  GEN_TAC THEN
  ABBREV_TAC `R = padic_integer_ring p` THEN
  ABBREV_TAC `m = ideal_generated R {padic_integer_map p (&p)}` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ring_ideal R (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  ABBREV_TAC `Q = quotient_ring R (m:(num->int->bool)->bool)` THEN
  SUBGOAL_THEN
   `field(Q:((num->int->bool)->bool)ring) /\ FINITE(ring_carrier Q) /\
    CARD(ring_carrier Q) = p /\ ring_char Q = p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[FIELD_QUOTIENT_RING];
      ASM_MESON_TAC[ISOMORPHIC_RING_FINITENESS; FINITE_INTEGER_MOD_RING];
      ASM_SMT_TAC[ISOMORPHIC_RING_CARD; FINITE_INTEGER_MOD_RING;
                    CARD_INTEGER_MOD_RING];
      ASM_MESON_TAC[ISOMORPHIC_RING_CHAR; INTEGER_MOD_RING_CHAR]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(R,Q) (ring_coset R (m:(num->int->bool)->bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_coset R (m:(num->int->bool)->bool) (ring_of_num R n) =
        ring_of_num Q n`
  (LABEL_TAC "ofnum") THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier R /\ y IN ring_carrier R
          ==> (ring_sub R x y IN m <=>
               ring_coset R (m:(num->int->bool)->bool) x = ring_coset R m y)`
  (LABEL_TAC "eq") THENL
   [ASM_SIMP_TAC[RING_COSET_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d. c < p /\ d < p /\
          ring_of_num (Q:((num->int->bool)->bool)ring) c = ring_of_num Q d
          ==> c = d`
  (LABEL_TAC "inj") THENL
   [ASM_REWRITE_TAC[RING_OF_NUM_EQ] THEN ASM_MESON_TAC[CONG; MOD_LT];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->int->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `IMAGE (ring_of_num (Q:((num->int->bool)->bool)ring)) {c | c < p} =
      ring_carrier Q`
    MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RING_OF_NUM] THEN
      MATCH_MP_TAC HAS_SIZE_CARD THEN
      MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
      REWRITE_TAC[HAS_SIZE_NUMSEG_LT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_coset R (m:(num->int->bool)->bool) x` o
      REWRITE_RULE[EXTENSION]) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `ring_coset R (m:(num->int->bool)->bool) x IN ring_carrier Q`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th; RING_OF_NUM]);
    MAP_EVERY X_GEN_TAC [`c:num`; `d:num`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "ofnum" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REMOVE_THEN "eq" (fun th -> ASM_MESON_TAC[th; RING_OF_NUM]);
    X_GEN_TAC `x:num->int->bool` THEN DISCH_TAC THEN
    USE_THEN "eq" (fun th -> ASM_SIMP_TAC[th; RING_POW]) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `CARD(ring_carrier(Q:((num->int->bool)->bool)ring)) = p`)) THEN
    MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_POW_CARD THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]);;

let PADIC_INTEGER_RING_UNIT_ONE_ADD = prove
 (`!p c. prime p
         ==> ring_unit (padic_integer_ring p)
              (ring_of_num (padic_integer_ring p) (1 + p * c))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = padic_integer_ring p` THEN
  ABBREV_TAC `m = ideal_generated R {padic_integer_map p (&p)}` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `local_ring(R:(num->int->bool)ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal R (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 R IN (m:(num->int->bool)->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; PROPER_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) = ring_of_num R p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    EXPAND_TAC "R" THEN
    REWRITE_TAC[padic_integer_ring; padic_integer_map; INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num R p IN (m:(num->int->bool)->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `padic_integer_map p (&p) = ring_of_num R p`)) THEN
    EXPAND_TAC "m" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_SING; SING_SUBSET; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:(num->int->bool)ring`; `m:(num->int->bool)->bool`]
    LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_of_num R (1 + p * c):num->int->bool`) THEN
  REWRITE_TAC[RING_OF_NUM] THEN
  MATCH_MP_TAC(TAUT `~p ==> (p <=> ~q) ==> q`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_1 R IN (m:(num->int->bool)->bool))` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_1 R:num->int->bool =
    ring_sub R (ring_of_num R (1 + p * c))
               (ring_mul R (ring_of_num R p) (ring_of_num R c))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
    MATCH_MP_TAC(RING_RULE
     `ring_1 r = ring_sub r (ring_add r (ring_1 r) x) (x:B)`) THEN
    SIMP_TAC[RING_MUL; RING_OF_NUM];
    MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[RING_OF_NUM]]);;

let PADIC_INTEGER_RING_ONE_UNITS_POW = prove
 (`!p y.
        prime p /\ y IN ring_carrier(padic_integer_ring p) /\
        ring_sub (padic_integer_ring p) y (ring_1(padic_integer_ring p)) IN
        ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)}
        ==> ring_sub (padic_integer_ring p)
             (ring_pow (padic_integer_ring p) y p)
             (ring_1(padic_integer_ring p)) IN
            ideal_pow (padic_integer_ring p)
             (ideal_generated (padic_integer_ring p)
               {padic_integer_map p (&p)}) 2`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = padic_integer_ring p` THEN
  ABBREV_TAC `m = ideal_generated R {padic_integer_map p (&p)}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_ideal R (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:(num->int->bool)->bool) SUBSET ring_carrier R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) = ring_of_num R p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    EXPAND_TAC "R" THEN
    REWRITE_TAC[padic_integer_ring; padic_integer_map; INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num R p IN (m:(num->int->bool)->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `padic_integer_map p (&p) = ring_of_num R p`)) THEN
    EXPAND_TAC "m" THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN
    ASM_REWRITE_TAC[IN_SING; SING_SUBSET; RING_OF_NUM];
    ALL_TAC] THEN
  (* y^p - 1 = (y - 1) * (1 + y + ... + y^(p-1)) *)
  MP_TAC(ISPECL [`R:(num->int->bool)ring`; `y:num->int->bool`; `p - 1`]
    RING_GEOM_SERIES) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `SUC(p - 1) = p` SUBST1_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `2 = 1 + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN ASM_SIMP_TAC[IDEAL_POW_1] THEN
  (* the geometric sum is in m: it is p plus a sum of elements of m *)
  SUBGOAL_THEN
   `!i. ring_sub R (ring_pow R y i) (ring_1 R) IN
        (m:(num->int->bool)->bool)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN
    MP_TAC(ISPECL [`R:(num->int->bool)ring`; `m:(num->int->bool)->bool`;
                   `ring_pow R (y:num->int->bool) i`; `ring_1 R:num->int->bool`]
      RING_COSET_EQ) THEN
    ASM_SIMP_TAC[RING_POW; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`R:(num->int->bool)ring`; `m:(num->int->bool)->bool`]
      RING_HOMOMORPHISM_RING_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) THEN
    SUBGOAL_THEN
     `ring_coset R m (y:num->int->bool) = ring_coset R m (ring_1 R)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_COSET_EQ; RING_1]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW th);
                                       RING_1; RING_POW_ONE]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum R (0..p-1) (\i. ring_pow R (y:num->int->bool) i) =
    ring_add R
     (ring_sum R (0..p-1) (\i. ring_sub R (ring_pow R y i) (ring_1 R)))
     (ring_of_num R p)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `CARD(0..p-1) = p` ASSUME_TAC THENL
     [REWRITE_TAC[CARD_NUMSEG] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_IMP_NZ) THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUM_SUB; FINITE_NUMSEG; RING_POW; RING_1;
                 RING_SUM_CONST; RING_MUL_RID; RING_OF_NUM] THEN
    MATCH_MP_TAC(RING_RULE `s = ring_add r (ring_sub r s n) (n:A)`) THEN
    REWRITE_TAC[RING_SUM; RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_RING_IDEAL_SUM THEN ASM_REWRITE_TAC[]);;

let PADIC_INTEGER_RING_PTH_ROOT = prove
 (`!p u.
        prime p /\ ODD p /\ u IN ring_carrier(padic_integer_ring p) /\
        ring_sub (padic_integer_ring p) u (ring_1(padic_integer_ring p)) IN
        ideal_pow (padic_integer_ring p)
         (ideal_generated (padic_integer_ring p)
           {padic_integer_map p (&p)}) 2
        ==> ?y. y IN ring_carrier(padic_integer_ring p) /\
                ring_sub (padic_integer_ring p) y
                         (ring_1(padic_integer_ring p)) IN
                ideal_generated (padic_integer_ring p)
                 {padic_integer_map p (&p)} /\
                ring_pow (padic_integer_ring p) y p = u`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = padic_integer_ring p` THEN
  ABBREV_TAC `m = ideal_generated R {padic_integer_map p (&p)}` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 2` THEN REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0) /\ 3 <= p` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `integral_domain(R:(num->int->bool)ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR_IMP_DEDEKIND; dedekind_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal R (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:(num->int->bool)->bool) SUBSET ring_carrier R`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) = ring_of_num R p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    EXPAND_TAC "R" THEN
    REWRITE_TAC[padic_integer_ring; padic_integer_map; INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(padic_integer_map p (&p) = ring_0 R)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `R:(num->int->bool)ring`;
                   `padic_integer_map p`; `&p:int`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_of_num (R:(num->int->bool)ring) p` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `padic_integer_map p (&p) = q`)) THEN
  SUBGOAL_THEN `(q:num->int->bool) IN ring_carrier R /\ q IN m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "q" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    UNDISCH_TAC `ideal_generated R {q:num->int->bool} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?s:num->int->bool. s IN ring_carrier R /\
        u = ring_add R (ring_1 R) (ring_mul R (ring_pow R q 2) s)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_sub R (u:num->int->bool) (ring_1 R) IN ideal_pow R m 2` THEN
    UNDISCH_TAC `ideal_generated R {q:num->int->bool} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW;
                 ring_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:num->int->bool` STRIP_ASSUME_TAC o
               CONJUNCT2) THEN
    EXISTS_TAC `s:num->int->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(RING_RULE
     `(u:A) = ring_add r (ring_1 r) (ring_sub r u (ring_1 r))`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 R IN (m:(num->int->bool)->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; PROPER_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:(num->int->bool)ring`; `m:(num->int->bool)->bool`;
                 `q:num->int->bool`; `s:num->int->bool`; `p:num`]
    RING_POLY_PTH_POWER_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:(1->num)->num->int->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fz")
     STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`R:(num->int->bool)ring`; `m:(num->int->bool)->bool`;
                 `f:(1->num)->num->int->bool`; `s:num->int->bool`]
    HENSEL_LEMMA_COMPLETE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->int->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_add R (ring_1 R) (ring_mul R q (b:num->int->bool))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL];
    SUBGOAL_THEN
     `ring_sub R (ring_add R (ring_1 R) (ring_mul R q b)) (ring_1 R) =
      ring_mul R q (b:num->int->bool)` SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r (ring_1 r) a) (ring_1 r) = (a:A)`) THEN
      ASM_SIMP_TAC[RING_MUL];
      ASM_SIMP_TAC[IN_RING_IDEAL_RMUL]];
    REMOVE_THEN "fz" (MP_TAC o SPEC `b:num->int->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_POW] THEN
    DISCH_THEN(MP_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`R:(num->int->bool)ring`;
      `ring_pow R (ring_add R (ring_1 R) (ring_mul R q (b:num->int->bool))) p`;
      `ring_add R (ring_1 R) (ring_mul R (ring_pow R q 2) (s:num->int->bool))`]
     RING_SUB_EQ_0) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC RING_POW ORELSE MATCH_MP_TAC RING_ADD ORELSE
             MATCH_MP_TAC RING_MUL ORELSE CONJ_TAC) THEN
      ASM_REWRITE_TAC[RING_1];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]);;

let PADIC_INTEGER_RING_UNIT_DECOMPOSITION = prove
 (`!p u. prime p /\ ODD p /\ ring_unit (padic_integer_ring p) u
         ==> ?c w. c < p /\ ring_unit (padic_integer_ring p) w /\
                   u = ring_mul (padic_integer_ring p)
                        (ring_of_num (padic_integer_ring p) (1 + p * c))
                        (ring_pow (padic_integer_ring p) w p)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = padic_integer_ring p` THEN
  ABBREV_TAC `m = ideal_generated R {padic_integer_map p (&p)}` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `p:num` PADIC_INTEGER_RING_RESIDUES) THEN
  MP_TAC(SPEC `p:num` PADIC_INTEGER_RING_PTH_ROOT) THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(LABEL_TAC "root") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "res")
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "fermat"))) THEN
  SUBGOAL_THEN `integral_domain(R:(num->int->bool)ring) /\ local_ring R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; dedekind_domain; DVR]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal R (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 R IN (m:(num->int->bool)->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[maximal_ideal; PROPER_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier R /\ ring_sub R x (ring_1 R) IN m
        ==> ring_unit R (x:num->int->bool)`
  (LABEL_TAC "one") THENL
   [X_GEN_TAC `x:num->int->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((x:num->int->bool) IN m)` MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(ring_1 R IN (m:(num->int->bool)->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_1 R:num->int->bool = ring_sub R x (ring_sub R x (ring_1 R))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_1 r = ring_sub r x (ring_sub r x (ring_1 r)):B`) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`R:(num->int->bool)ring`; `m:(num->int->bool)->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) = ring_of_num R p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    EXPAND_TAC "R" THEN
    REWRITE_TAC[padic_integer_ring; padic_integer_map; INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_of_num (R:(num->int->bool)ring) p` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `padic_integer_map p (&p) = q`)) THEN
  SUBGOAL_THEN `(q:num->int->bool) IN ring_carrier R /\ q IN m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "q" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    UNDISCH_TAC `ideal_generated R {q:num->int->bool} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:num->int->bool) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  (* u1 = u / u^p is a 1-unit since u^p == u (mod p) *)
  SUBGOAL_THEN
   `ring_inv R (ring_pow R (u:num->int->bool) p) IN ring_carrier R /\
    ring_mul R (ring_pow R u p) (ring_inv R (ring_pow R u p)) = ring_1 R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_POW; RING_MUL_RINV; RING_UNIT_POW];
    ALL_TAC] THEN
  ABBREV_TAC `v = ring_inv R (ring_pow R (u:num->int->bool) p)` THEN
  SUBGOAL_THEN
   `ring_mul R (u:num->int->bool) v IN ring_carrier R /\
    ring_sub R (ring_mul R u v) (ring_1 R) IN m`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_sub R (ring_mul R u v) (ring_1 R) =
      ring_add R
       (ring_mul R v (ring_neg R (ring_sub R (ring_pow R u p) u)))
       (ring_sub R (ring_mul R (ring_pow R u p) v) (ring_1 R)):num->int->bool`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r u v) (ring_1 r) =
        ring_add r (ring_mul r v (ring_neg r (ring_sub r a u)))
                   (ring_sub r (ring_mul r a v) (ring_1 r):B)`) THEN
      ASM_SIMP_TAC[RING_POW];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; IN_RING_IDEAL_0] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[IN_RING_IDEAL_NEG];
    ALL_TAC] THEN
  ABBREV_TAC `u1 = ring_mul R (u:num->int->bool) v` THEN
  (* u1 = 1 + q s and s == c (mod p) *)
  SUBGOAL_THEN
   `?s. s IN ring_carrier R /\
        ring_sub R u1 (ring_1 R) = ring_mul R q (s:num->int->bool)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_sub R u1 (ring_1 R) IN (m:(num->int->bool)->bool)` THEN
    UNDISCH_TAC `ideal_generated R {q:num->int->bool} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "res" (MP_TAC o SPEC `s:num->int->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add R (ring_1 R) (ring_mul R q (ring_of_num R c)) IN
    ring_carrier R /\
    ring_sub R (ring_add R (ring_1 R) (ring_mul R q (ring_of_num R c)))
     (ring_1 R) IN (m:(num->int->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_OF_NUM] THEN
    SUBGOAL_THEN
     `ring_sub R (ring_add R (ring_1 R) (ring_mul R q (ring_of_num R c)))
       (ring_1 R) = ring_mul R q (ring_of_num R c):num->int->bool`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_add r (ring_1 r) x) (ring_1 r) = x:B`) THEN
      ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[RING_OF_NUM]];
    ALL_TAC] THEN
  ABBREV_TAC
   `a = ring_add R (ring_1 R) (ring_mul R q (ring_of_num R c)):num->int->bool`
  THEN
  SUBGOAL_THEN `ring_unit R (a:num->int->bool)` ASSUME_TAC THENL
   [USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* u2 = u1 / a is in 1 + p^2 Z_p, hence a p-th power *)
  SUBGOAL_THEN
   `ring_inv R a IN ring_carrier R /\
    ring_mul R a (ring_inv R a) = ring_1 R:num->int->bool`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC `b = ring_inv R (a:num->int->bool)` THEN
  SUBGOAL_THEN
   `ring_mul R u1 b IN ring_carrier R /\
    ring_sub R (ring_mul R u1 b) (ring_1 R) IN
    ideal_pow R (m:(num->int->bool)->bool) 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `ring_sub R (ring_mul R u1 b) (ring_1 R) =
      ring_add R
       (ring_mul R b (ring_mul R q (ring_sub R s (ring_of_num R c))))
       (ring_sub R (ring_mul R a b) (ring_1 R)):num->int->bool`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `u1 = ring_add R (ring_1 R) (ring_mul R q (s:num->int->bool))`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ring_sub R u1 (ring_1 R) = ring_mul R q (s:num->int->bool)` THEN
        MATCH_MP_TAC(RING_RULE
         `ring_sub r u (ring_1 r) = x ==> u = ring_add r (ring_1 r) (x:B)`) THEN
        ASM_SIMP_TAC[RING_MUL];
        ALL_TAC] THEN
      EXPAND_TAC "a" THEN
      MATCH_MP_TAC(RING_RULE
       `ring_sub r (ring_mul r (ring_add r (ring_1 r) (ring_mul r q s)) b)
                   (ring_1 r) =
        ring_add r (ring_mul r b (ring_mul r q (ring_sub r s c)))
         (ring_sub r (ring_mul r (ring_add r (ring_1 r) (ring_mul r q c)) b)
                     (ring_1 r):B)`) THEN
      ASM_SIMP_TAC[RING_OF_NUM];
      ALL_TAC] THEN
    MATCH_MP_TAC IN_RING_IDEAL_ADD THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; IN_RING_IDEAL_0;
                 RING_IDEAL_IDEAL_POW] THEN
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW] THEN
    SUBGOAL_THEN `2 = 1 + 1` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RING_MUL_IN_IDEAL_POW THEN
    ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `u2 = ring_mul R u1 (b:num->int->bool)` THEN
  REMOVE_THEN "root" (MP_TAC o SPEC `u2:num->int->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:num->int->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_mul R y (u:num->int->bool)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:(num->int->bool)ring`; `y:num->int->bool`;
                 `u:num->int->bool`; `p:num`] RING_MUL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBST1_TAC(SYM(ASSUME `ring_mul R u1 b = u2:num->int->bool`)) THEN
  SUBST1_TAC(SYM(ASSUME `ring_mul R u v = u1:num->int->bool`)) THEN
  UNDISCH_TAC `ring_mul R (ring_pow R (u:num->int->bool) p) v = ring_1 R` THEN
  UNDISCH_TAC `ring_mul R (a:num->int->bool) b = ring_1 R` THEN
  MATCH_MP_TAC(RING_RULE
   `ring_mul r a b = ring_1 r ==> ring_mul r w v = ring_1 r ==>
    u = ring_mul r a (ring_mul r (ring_mul r (ring_mul r u v) b) (w:B))`) THEN
  ASM_SIMP_TAC[RING_POW]);;

let PADIC_INTEGER_RING_UNIT_DECOMPOSITION_UNIQUE = prove
 (`!p c d w.
        prime p /\ c < p /\ d < p /\ ring_unit (padic_integer_ring p) w /\
        ring_of_num (padic_integer_ring p) (1 + p * c) =
        ring_mul (padic_integer_ring p)
         (ring_of_num (padic_integer_ring p) (1 + p * d))
         (ring_pow (padic_integer_ring p) w p)
        ==> c = d`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `R = padic_integer_ring p` THEN
  REWRITE_TAC[RING_OF_NUM_ADD; RING_OF_NUM_MUL; RING_OF_NUM_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "E"))))) THEN
  ABBREV_TAC `m = ideal_generated R {padic_integer_map p (&p)}` THEN
  MP_TAC(SPEC `p:num` PADIC_INTEGER_RING_RESIDUES) THEN
  MP_TAC(SPECL [`p:num`; `w:num->int->bool`]
    PADIC_INTEGER_RING_ONE_UNITS_POW) THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(LABEL_TAC "pow") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (LABEL_TAC "fermat"))) THEN
  SUBGOAL_THEN `integral_domain(R:(num->int->bool)ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; dedekind_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal R (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `prime_ideal R (m:(num->int->bool)->bool) /\ ~(ring_1 R IN m)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_PRIME_IDEAL] THEN
    ASM_SMT_TAC[maximal_ideal; PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(padic_integer_map p (&p) = ring_0 R)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `R:(num->int->bool)ring`;
                   `padic_integer_map p`; `&p:int`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) = ring_of_num R p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    EXPAND_TAC "R" THEN
    REWRITE_TAC[padic_integer_ring; padic_integer_map; INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  ABBREV_TAC `q = ring_of_num (R:(num->int->bool)ring) p` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `padic_integer_map p (&p) = q`)) THEN
  SUBGOAL_THEN `(q:num->int->bool) IN ring_carrier R /\ q IN m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "q" THEN REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    UNDISCH_TAC `ideal_generated R {q:num->int->bool} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    EXPAND_TAC "q" THEN REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:num->int->bool) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  (* (1 + p d)(w^p - 1) = p (c - d) *)
  SUBGOAL_THEN
   `ring_mul R (ring_add R (ring_1 R) (ring_mul R q (ring_of_num R d)))
     (ring_sub R (ring_pow R w p) (ring_1 R)) =
    ring_mul R q (ring_sub R (ring_of_num R c) (ring_of_num R d)):
    num->int->bool`
  (LABEL_TAC "key") THENL
   [USE_THEN "E" MP_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `ring_add r (ring_1 r) (ring_mul r q c) =
      ring_mul r (ring_add r (ring_1 r) (ring_mul r q d)) z
      ==> ring_mul r (ring_add r (ring_1 r) (ring_mul r q d))
                     (ring_sub r z (ring_1 r)) =
          ring_mul r q (ring_sub r c (d:B))`) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
    ALL_TAC] THEN
  (* hence w^p == 1 (mod p), since 1 + p d is not in m *)
  SUBGOAL_THEN
   `ring_sub R (ring_pow R w p) (ring_1 R) IN (m:(num->int->bool)->bool)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`ring_add R (ring_1 R) (ring_mul R q (ring_of_num R d)):
       num->int->bool`;
      `ring_sub R (ring_pow R w p) (ring_1 R):num->int->bool`] o
     CONJUNCT2 o GEN_REWRITE_RULE I [prime_ideal]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_OF_NUM; RING_SUB;
                   RING_POW] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_SUB; RING_OF_NUM];
      MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN DISCH_TAC THEN
      UNDISCH_TAC `~(ring_1 R IN (m:(num->int->bool)->bool))` THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_1 R:num->int->bool =
        ring_sub R (ring_add R (ring_1 R) (ring_mul R q (ring_of_num R d)))
                   (ring_mul R q (ring_of_num R d))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `ring_1 r = ring_sub r (ring_add r (ring_1 r) x) (x:B)`) THEN
        ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
        ASM_REWRITE_TAC[RING_OF_NUM]]];
    ALL_TAC] THEN
  (* so w == w^p == 1 and w^p == 1 (mod p^2) *)
  SUBGOAL_THEN
   `ring_sub R w (ring_1 R) IN (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub R w (ring_1 R) =
      ring_sub R (ring_sub R (ring_pow R w p) (ring_1 R))
                 (ring_sub R (ring_pow R w p) w):num->int->bool`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_sub r w (ring_1 r) =
        ring_sub r (ring_sub r z (ring_1 r)) (ring_sub r z (w:B))`) THEN
      ASM_SIMP_TAC[RING_POW];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "pow" MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* p x in m^2 = (p^2) implies x in m *)
  SUBGOAL_THEN
   `!x. x IN ring_carrier R /\ ring_mul R q x IN ideal_pow R m 2
        ==> (x:num->int->bool) IN m`
  (LABEL_TAC "cancel") THENL
   [X_GEN_TAC `x:num->int->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC `ring_mul R q (x:num->int->bool) IN ideal_pow R m 2` THEN
    UNDISCH_TAC `ideal_generated R {q:num->int->bool} = m` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IN_IDEAL_GENERATED_SING_EQ; RING_POW;
                 ring_divides; RING_MUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->int->bool`
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    SUBGOAL_THEN
     `ring_mul R (ring_pow R q 2) z =
      ring_mul R q (ring_mul R q z):num->int->bool`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_pow r q 2) z = ring_mul r q (ring_mul r q (z:B))`) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN EXISTS_TAC `z:num->int->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`R:(num->int->bool)ring`; `q:num->int->bool`] THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  (* p (c - d) = (1 + p d)(w^p - 1) is in m^2, so c == d (mod p) *)
  USE_THEN "inj" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cancel" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_SUB; RING_OF_NUM] THEN
  REMOVE_THEN "key" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
  ASM_SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_ADD; RING_1; RING_MUL;
               RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* Q_p^x modulo p-th powers. With v the valuation of m on                    *)
(* Q_p = padic_number_field p (v(p) = 1, units of Z_p have v = 0), write     *)
(* v(x) = e p + i with i < p, so x = u p^i z^p for v(z) = e and a unit u of  *)
(* Z_p, and decompose u. Comparing valuations gives uniqueness. The count    *)
(* then follows from HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL, for the image of   *)
(* Q_p^x under any ring monomorphism h, and for h = I.                       *)
(* ------------------------------------------------------------------------- *)

let PADIC_NUMBER_FIELD_UNIT_REPRESENTATIVES = prove
 (`!p. prime p /\ ODD p
       ==> (!i c. ~(ring_of_num (padic_number_field p)
                     (p EXP i * (1 + p * c)) =
                    ring_0 (padic_number_field p))) /\
           (!x. x IN ring_carrier(padic_number_field p) /\
                ~(x = ring_0(padic_number_field p))
                ==> ?i c y. i < p /\ c < p /\
                            y IN ring_carrier(padic_number_field p) /\
                            ~(y = ring_0(padic_number_field p)) /\
                            x = ring_mul (padic_number_field p)
                                 (ring_of_num (padic_number_field p)
                                   (p EXP i * (1 + p * c)))
                                 (ring_pow (padic_number_field p) y p)) /\
           (!i c j d y.
                i < p /\ c < p /\ j < p /\ d < p /\
                y IN ring_carrier(padic_number_field p) /\
                ~(y = ring_0(padic_number_field p)) /\
                ring_of_num (padic_number_field p) (p EXP i * (1 + p * c)) =
                ring_mul (padic_number_field p)
                 (ring_of_num (padic_number_field p) (p EXP j * (1 + p * d)))
                 (ring_pow (padic_number_field p) y p)
                ==> i = j /\ c = d)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `R = padic_integer_ring p` THEN
  ABBREV_TAC `k = padic_number_field p` THEN
  ABBREV_TAC `h = padic_integer_inclusion p` THEN
  ABBREV_TAC `m = ideal_generated R {padic_integer_map p (&p)}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `field(k:((num->int->bool)#(num->int->bool)->bool)ring) /\
    ring_monomorphism(R,k)
     (h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `dedekind_domain(R:(num->int->bool)ring) /\ prime_ideal R m /\
    ring_ideal R (m:(num->int->bool)->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL] THEN
    EXPAND_TAC "m" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)
        (ring_of_num R n) = ring_of_num k n`
  (LABEL_TAC "ofnum") THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM);
    ALL_TAC] THEN
  SUBGOAL_THEN `padic_integer_map p (&p) = ring_of_num R p` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p}`]
      RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `p:num` o
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) THEN
    EXPAND_TAC "R" THEN
    REWRITE_TAC[padic_integer_ring; padic_integer_map; INTEGER_RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(padic_integer_map p (&p) = ring_0 R)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`integer_ring`; `R:(num->int->bool)ring`;
                   `padic_integer_map p`; `&p:int`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `padic_integer_map p (&p) = ring_of_num R p`)) THEN
  SUBGOAL_THEN `ring_of_num R p IN (m:(num->int->bool)->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC
     `ideal_generated R {ring_of_num R p} = (m:(num->int->bool)->bool)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IDEAL_GENERATED_SELF; RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(m = {ring_0 R:num->int->bool})` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `ring_of_num R p IN (m:(num->int->bool)->bool)`
    THEN ASM_REWRITE_TAC[IN_SING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num k p IN
    ring_carrier(k:((num->int->bool)#(num->int->bool)->bool)ring) /\
    ~(ring_of_num k p = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_OF_NUM] THEN
    USE_THEN "ofnum" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`R:(num->int->bool)ring`;
                   `k:((num->int->bool)#(num->int->bool)->bool)ring`;
                   `h:(num->int->bool)->
                      (num->int->bool)#(num->int->bool)->bool`;
                   `ring_of_num R p:num->int->bool`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
           y IN ring_carrier k /\ ~(y = ring_0 k)
           ==> dedekind_valuation (R,k) h m (ring_mul k x y) =
               dedekind_valuation (R,k) h m x +
               dedekind_valuation (R,k) h m y) /\
    (!x n. x IN ring_carrier k /\ ~(x = ring_0 k)
           ==> dedekind_valuation (R,k) h m (ring_pow k x n) =
               &n * dedekind_valuation (R,k) h m x) /\
    (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
         ==> dedekind_valuation (R,k) h m (ring_inv k x) =
             --(dedekind_valuation (R,k) h m x)) /\
    IMAGE h {u | ring_unit R u} =
    {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
         dedekind_valuation (R,k) h m x = &0} /\
    dedekind_valuation
     (R,k:((num->int->bool)#(num->int->bool)->bool)ring)
     (h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)
     (m:(num->int->bool)->bool) (ring_of_num k p) = &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[DEDEKIND_VALUATION_MUL];
      ASM_SIMP_TAC[DEDEKIND_VALUATION_POW];
      ASM_SIMP_TAC[DEDEKIND_VALUATION_INV];
      MP_TAC(ISPECL [`R:(num->int->bool)ring`;
                     `k:((num->int->bool)#(num->int->bool)->bool)ring`;
                     `h:(num->int->bool)->
                        (num->int->bool)#(num->int->bool)->bool`;
                     `m:(num->int->bool)->bool`]
        DVR_DEDEKIND_VALUATION) THEN
      ASM_SIMP_TAC[];
      USE_THEN "ofnum" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[DEDEKIND_VALUATION_IMAGE; RING_OF_NUM;
                   IDEAL_VALUATION_PRIME]];
    ALL_TAC] THEN
  ABBREV_TAC `v = dedekind_valuation
     (R,k:((num->int->bool)#(num->int->bool)->bool)ring)
     (h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)
     (m:(num->int->bool)->bool)` THEN
  (* the elements 1 + p c are units, of valuation 0 *)
  SUBGOAL_THEN
   `!c. ring_of_num k (1 + p * c) IN ring_carrier k /\
        ~(ring_of_num k (1 + p * c) = ring_0 k) /\
        (v:((num->int->bool)#(num->int->bool)->bool)->int)
        (ring_of_num k (1 + p * c)) = &0`
  (LABEL_TAC "onek") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `ring_of_num k (1 + p * c) IN
      IMAGE (h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)
            {u | ring_unit R u}`
    MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `ring_of_num R (1 + p * c):num->int->bool` THEN
      MP_TAC(SPECL [`p:num`; `c:num`] PADIC_INTEGER_RING_UNIT_ONE_ADD) THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  (* every integer is a valuation *)
  SUBGOAL_THEN
   `!e. ?z. z IN ring_carrier k /\ ~(z = ring_0 k) /\
            (v:((num->int->bool)#(num->int->bool)->bool)->int) z = e`
  (LABEL_TAC "vz") THENL
   [X_GEN_TAC `e:int` THEN ASM_CASES_TAC `&0 <= e:int` THENL
     [EXISTS_TAC
       `ring_pow (k:((num->int->bool)#(num->int->bool)->bool)ring)
                 (ring_of_num k p) (num_of_int e)`;
      EXISTS_TAC
       `ring_inv (k:((num->int->bool)#(num->int->bool)->bool)ring)
         (ring_pow k (ring_of_num k p) (num_of_int(--e)))`] THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; FIELD_POW_EQ_0; FIELD_INV_EQ_0;
                 INT_MUL_RID] THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_NEG_NEG;
                 INT_ARITH `~(&0 <= e) ==> &0 <= --e:int`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* the representatives are nonzero *)
    REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_POW; RING_OF_NUM; FIELD_POW_EQ_0];
    (* x = p^i (1 + p c) y^p with i = v(x) mod p *)
    X_GEN_TAC `x:(num->int->bool)#(num->int->bool)->bool` THEN STRIP_TAC THEN
    ABBREV_TAC `n = (v:((num->int->bool)#(num->int->bool)->bool)->int) x` THEN
    MP_TAC(SPECL [`n:int`; `&p:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ; INT_ABS_NUM] THEN
    ABBREV_TAC `qt = n div &p` THEN
    ABBREV_TAC `rm = n rem &p` THEN
    STRIP_TAC THEN
    MP_TAC(SPEC `rm:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `i = num_of_int rm` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i:num < p` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "vz" (X_CHOOSE_THEN `z:(num->int->bool)#(num->int->bool)->bool`
      STRIP_ASSUME_TAC o SPEC `qt:int`) THEN
    SUBGOAL_THEN
     `ring_mul k (ring_pow k (ring_of_num k p) i) (ring_pow k z p) IN
      ring_carrier k /\
      ~(ring_mul k (ring_pow k (ring_of_num k p) i) (ring_pow k z p) =
        ring_0 k) /\
      (v:((num->int->bool)#(num->int->bool)->bool)->int)
      (ring_mul k (ring_pow k (ring_of_num k p) i) (ring_pow k z p)) = n`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0;
                   INT_MUL_RID] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `y0 = ring_mul k (ring_pow k (ring_of_num k p) i)
            (ring_pow k (z:(num->int->bool)#(num->int->bool)->bool) p)` THEN
    SUBGOAL_THEN
     `?u. ring_unit R u /\
          x = ring_mul k
               ((h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool) u)
               y0`
    (X_CHOOSE_THEN `u:num->int->bool` STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN
       `ring_mul k x (ring_inv k y0) IN
        IMAGE (h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)
              {u | ring_unit R u}`
      MP_TAC THENL
       [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV; FIELD_MUL_EQ_0; FIELD_INV_EQ_0] THEN
        INT_ARITH_TAC;
        ALL_TAC] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:num->int->bool` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; FIELD_MUL_LINV; RING_INV;
                   RING_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`p:num`; `u:num->int->bool`]
      PADIC_INTEGER_RING_UNIT_DECOMPOSITION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `w:num->int->bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(w:num->int->bool) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool) w IN
      ring_carrier k /\ ~(h w = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool) w IN
        IMAGE h {u | ring_unit R u}`
      MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`i:num`; `c:num`;
      `ring_mul k
        ((h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool) w)
        z`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:((num->int->bool)#(num->int->bool)->bool)ring`;
                     `(h:(num->int->bool)->
                         (num->int->bool)#(num->int->bool)->bool)
                      w`;
                     `z:(num->int->bool)#(num->int->bool)->bool`]
        FIELD_MUL_EQ_0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)
      (ring_mul R (ring_of_num R (1 + p * c)) (ring_pow R w p)) =
      ring_mul k (ring_of_num k (1 + p * c)) (ring_pow k (h w) p)`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
        MATCH_MP RING_HOMOMORPHISM_POW th; RING_OF_NUM; RING_POW;
        ASSUME `(w:num->int->bool) IN ring_carrier R`]) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
    MP_TAC(ISPECL [`k:((num->int->bool)#(num->int->bool)->bool)ring`;
                   `(h:(num->int->bool)->
                       (num->int->bool)#(num->int->bool)->bool)
                    w`;
                   `z:(num->int->bool)#(num->int->bool)->bool`; `p:num`]
      RING_MUL_POW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "y0" THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r (ring_mul r n w) (ring_mul r t z) =
      ring_mul r (ring_mul r t n) (ring_mul r w (z:B))`) THEN
    ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
    (* uniqueness: compare valuations, then units *)
    REPEAT GEN_TAC THEN REWRITE_TAC[RING_OF_NUM_MUL; RING_OF_NUM_EXP] THEN
    REWRITE_TAC[IMP_CONJ] THEN REPLICATE_TAC 6 DISCH_TAC THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(AP_TERM
        `v:((num->int->bool)#(num->int->bool)->bool)->int` th)) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM; FIELD_MUL_EQ_0;
                 FIELD_POW_EQ_0; INT_MUL_RID; INT_ADD_RID] THEN
    DISCH_THEN(LABEL_TAC "veq") THEN DISCH_THEN(LABEL_TAC "E") THEN
    SUBGOAL_THEN
     `i:num = j /\ (v:((num->int->bool)#(num->int->bool)->bool)->int) y = &0`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
        EXISTS_TAC `&p:int` THEN CONJ_TAC THENL
         [REWRITE_TAC[INT_ARITH
           `abs(x - y:int) < z <=> x < y + z /\ y < x + z`] THEN
          REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_LT] THEN ASM_ARITH_TAC;
          REWRITE_TAC[int_congruent] THEN
          EXISTS_TAC
           `(v:((num->int->bool)#(num->int->bool)->bool)->int) y` THEN
          USE_THEN "veq" MP_TAC THEN INT_ARITH_TAC];
        DISCH_THEN SUBST_ALL_TAC THEN USE_THEN "veq" MP_TAC THEN
        REWRITE_TAC[INT_ARITH `x:int = x + y <=> y = &0`; INT_ENTIRE;
                    INT_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `i:num = j`)) THEN
    SUBGOAL_THEN
     `y IN IMAGE (h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool)
                 {u | ring_unit R u}`
    MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->int->bool`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    SUBGOAL_THEN `(w:num->int->bool) IN ring_carrier R` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_of_num k (1 + p * c) =
      ring_mul k (ring_of_num k (1 + p * d))
       (ring_pow k
         ((h:(num->int->bool)->(num->int->bool)#(num->int->bool)->bool) w) p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`k:((num->int->bool)#(num->int->bool)->bool)ring`;
        `ring_pow (k:((num->int->bool)#(num->int->bool)->bool)ring)
                  (ring_of_num k p) j`] THEN
      REMOVE_THEN "E" (fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_POW; RING_OF_NUM; RING_MUL;
                   FIELD_POW_EQ_0] THEN
      MATCH_MP_TAC(RING_RULE
       `ring_mul r (ring_mul r t n) w = ring_mul r t (ring_mul r n (w:B))`) THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(SPEC `p:num` PADIC_INTEGER_RING_UNIT_DECOMPOSITION_UNIQUE) THEN
    EXISTS_TAC `w:num->int->bool` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`R:(num->int->bool)ring`;
                   `k:((num->int->bool)#(num->int->bool)->bool)ring`;
                   `h:(num->int->bool)->
                      (num->int->bool)#(num->int->bool)->bool`;
                   `ring_of_num R (1 + p * c):num->int->bool`;
                   `ring_mul R (ring_of_num R (1 + p * d)) (ring_pow R w p):
                    num->int->bool`]
      RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_OF_NUM; RING_POW;
      ASSUME `(w:num->int->bool) IN ring_carrier R`]) THEN
    ASM_REWRITE_TAC[]]);;

let PADIC_NUMBER_FIELD_UNITS_MOD_PTH_POWERS_IMAGE = prove
 (`!p (c:C ring) h.
        prime p /\ ODD p /\ ring_monomorphism(padic_number_field p,c) h
        ==> group_carrier
             (FST(quotient_module
               (subgroup_generated (unit_group c)
                  (IMAGE h (ring_carrier(padic_number_field p) DELETE
                            ring_0(padic_number_field p))),
                \j x. group_zpow (unit_group c) x j)
               (IMAGE (\x. ring_pow c x p)
                  (IMAGE h (ring_carrier(padic_number_field p) DELETE
                            ring_0(padic_number_field p))))))
            HAS_SIZE p EXP 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[quotient_module; FST] THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_UNIT_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nz" o CONJUNCT1) THEN
  ABBREV_TAC `k = padic_number_field p` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
          (ring_carrier k DELETE ring_0 k) subgroup_of unit_group c`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_carrier k DELETE ring_0 k =
      group_carrier
       (unit_group(k:((num->int->bool)#(num->int->bool)->bool)ring))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT_GROUP] THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `unit_group(k:((num->int->bool)#(num->int->bool)->bool)ring)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k
        ==> (h:((num->int->bool)#(num->int->bool)->bool)->C) z IN
            ring_carrier c`
  ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  (* the images of the representatives are units *)
  SUBGOAL_THEN
   `!i j. ring_unit (c:C ring)
           ((h:((num->int->bool)#(num->int->bool)->bool)->C)
            (ring_of_num k (p EXP i * (1 + p * j))))`
  (LABEL_TAC "hunit") THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `k:((num->int->bool)#(num->int->bool)->bool)ring` THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:num#num`,`:K`]
    HAS_SIZE_QUOTIENT_GROUP_TRANSVERSAL) THEN
  MAP_EVERY EXISTS_TAC
   [`\z:num#num. (h:((num->int->bool)#(num->int->bool)->bool)->C)
                 (ring_of_num k (p EXP FST z * (1 + p * SND z)))`;
    `{i:num | i < p} CROSS {j:num | j < p}`] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               GROUP_DIV_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[group_div; UNIT_GROUP] THEN
  REPEAT CONJ_TAC THENL
   [(* the p-th powers form a normal subgroup *)
    SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
             ABELIAN_UNIT_GROUP] THEN
    SUBGOAL_THEN
     `IMAGE (\x. ring_pow c x p)
       (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
              (ring_carrier k DELETE ring_0 k)) =
      IMAGE (\x. group_pow (subgroup_generated (unit_group c)
                             (IMAGE h (ring_carrier k DELETE ring_0 k))) x p)
            (group_carrier (subgroup_generated (unit_group c)
                             (IMAGE h (ring_carrier k DELETE ring_0 k))))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW_SUBGROUP_GENERATED; UNIT_GROUP_POW;
                   CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC
     `subgroup_generated (unit_group c)
       (IMAGE (h:((num->int->bool)#(num->int->bool)->bool)->C)
              (ring_carrier k DELETE ring_0 k))` THEN
    SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; ABELIAN_SUBGROUP_GENERATED;
             ABELIAN_UNIT_GROUP; CARRIER_SUBGROUP_OF];
    (* there are p^2 index pairs *)
    REWRITE_TAC[EXP_2] THEN MATCH_MP_TAC HAS_SIZE_CROSS THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LT];
    (* the representatives lie in the image *)
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN
    ASM_REWRITE_TAC[IN_DELETE; RING_OF_NUM];
    (* every element is a representative times a p-th power *)
    REWRITE_TAC[FORALL_IN_IMAGE; IN_DELETE] THEN
    X_GEN_TAC `x:(num->int->bool)#(num->int->bool)->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_UNIT_REPRESENTATIVES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x:(num->int->bool)#(num->int->bool)->bool` o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`i:num`; `j:num`; `y:(num->int->bool)#(num->int->bool)->bool`] THEN
    STRIP_TAC THEN EXISTS_TAC `(i:num,j:num)` THEN
    ASM_REWRITE_TAC[IN_CROSS; IN_ELIM_THM; FST; SND] THEN
    REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN
    EXISTS_TAC `(h:((num->int->bool)#(num->int->bool)->bool)->C) y` THEN
    CONJ_TAC THENL
     [ALL_TAC; EXISTS_TAC `y:(num->int->bool)#(num->int->bool)->bool` THEN
      ASM_REWRITE_TAC[]] THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_OF_NUM; RING_POW]) THEN
    USE_THEN "hunit" (MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r a g = ring_1 r ==> ring_mul r (ring_mul r a b) g = b:B`) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; RING_OF_NUM];
    (* the representatives are distinct modulo p-th powers *)
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
    REWRITE_TAC[IN_IMAGE; IN_DELETE; LEFT_AND_EXISTS_THM] THEN
    REWRITE_TAC[RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `w:C` THEN
    X_GEN_TAC `y:(num->int->bool)#(num->int->bool)->bool` THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th =
      `w = (h:((num->int->bool)#(num->int->bool)->bool)->C) y`)) THEN
    MP_TAC(SPEC `p:num` PADIC_NUMBER_FIELD_UNIT_REPRESENTATIVES) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    EXISTS_TAC `y:(num->int->bool)#(num->int->bool)->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:((num->int->bool)#(num->int->bool)->bool)ring`; `c:C ring`;
      `h:((num->int->bool)#(num->int->bool)->bool)->C`;
      `ring_of_num (k:((num->int->bool)#(num->int->bool)->bool)ring)
                   (p EXP i * (1 + p * j))`;
      `ring_mul k (ring_of_num k (p EXP i' * (1 + p * j')))
                  (ring_pow k (y:(num->int->bool)#(num->int->bool)->bool) p)`]
     RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
      MATCH_MP RING_HOMOMORPHISM_POW th; RING_OF_NUM; RING_POW]) THEN
    USE_THEN "hunit" (MP_TAC o SPECL [`i':num`; `j':num`]) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_MUL_RINV) THEN
    UNDISCH_TAC
     `ring_mul c ((h:((num->int->bool)#(num->int->bool)->bool)->C)
                   (ring_of_num k (p EXP i * (1 + p * j))))
                 (ring_inv c (h (ring_of_num k (p EXP i' * (1 + p * j'))))) =
      ring_pow c (h y) p` THEN
    MATCH_MP_TAC(RING_RULE
     `ring_mul r a g = z ==> ring_mul r b g = ring_1 r
      ==> a = ring_mul r b (z:B)`) THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; RING_OF_NUM]]);;
