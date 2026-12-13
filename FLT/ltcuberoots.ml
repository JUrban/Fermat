(* ========================================================================= *)
(* The field of the Langlands-Tunnell setting contains the cube roots of     *)
(* unity, and its sextic subfield K6 has no real embedding                   *)
(* (Langlands-Tunnell).                                                      *)
(*                                                                           *)
(* The setting (FLT/ltgalois.ml, lthltreduction.ml): L is a number           *)
(* field, Galois over its prime subfield Q0 = subfield_generated L {}, G =   *)
(* galois_group(Q0,L) I, e is a group homomorphism from G to GL2(F_3) =      *)
(* general_linear_group(integer_mod_ring 3), and lt_det_dictionary_row L e   *)
(* holds: for a prime l <> 3 and a prime Q of O_L over l with trivial        *)
(* inertia group, the determinant of e at the Frobenius element of Q is l in *)
(* F_3. lt_det_ker L e is the kernel of the determinant of e, lt_quat_h L e  *)
(* the subgroup that e maps into the quaternion group, K =                   *)
(* subfield_generated L (fixed_field L (lt_det_ker L e)) and K6 =            *)
(* subfield_generated L (fixed_field L (lt_quat_h L e)). Below "z is a root  *)
(* of X^2 + X + 1" stands for z IN ring_carrier L and ring_add L (ring_add L *)
(* (ring_mul L z z) z) (ring_1 L) = ring_0 L.                                *)
(*                                                                           *)
(* Main results, for a homomorphism e (it need not be onto):                 *)
(*   LT_CUBE_ROOT_OF_UNITY: there is a root z of X^2 + X + 1 in L that is    *)
(*     fixed by lt_det_ker L e                                               *)
(*   LT_DET_KER_EQ_CUBE_ROOT_STABILIZER: for every root z of X^2 + X + 1 in  *)
(*     L, lt_det_ker L e is the set of the g in G with g z = z (the          *)
(*     determinant of e is the cyclotomic character modulo 3)                *)
(*   LT_DET_KER_FIXED_FIELD, LT_DET_KER_FIXED_FIELD_CYCLOTOMIC: K =          *)
(*     subfield_generated L {z}; K has an element z of ring_order 3 with     *)
(*     subfield_generated K {z} = K (the form in which the files             *)
(*     ANT/cyclotomic_*.ml treat cyclotomic fields)                          *)
(*   LT_K6_NO_REAL_EMBEDDING: real_embeddings K6 = {}                        *)
(*   LT_QUAT_H_FIXED_FIELD_NO_REAL_EMBEDDING: the same for the fixed field   *)
(*     of every subset H of lt_quat_h L e (for example a quadratic extension *)
(*     of K6 inside L, the fixed field of a cyclic subgroup of order 4)      *)
(*   LT_FIXED_FIELD_NO_REAL_EMBEDDING, LT_SUBFIELD_NO_REAL_EMBEDDING: the    *)
(*     same for the fixed field of every subset of lt_det_ker L e, and for   *)
(*     subfield_generated L s for every s that contains the fixed field of   *)
(*     lt_det_ker L e                                                        *)
(*   LT_COMPLEX_CONJUGATION_DET: if c in G is complex conjugation with       *)
(*     respect to a homomorphism g of L into the complex numbers (g(c x) =   *)
(*     cnj(g x)), the determinant of e c is 2 = -1 in F_3 (e is odd)         *)
(* and for an isomorphism e onto GL2(F_3) (the dictionary row is not used):  *)
(*   LT_K6_DEGREES: [K:Q0] = 2, [K6:Q0] = 6, [K6:K] = 3, and K6 is Galois    *)
(*     over Q0 with a group of 6 elements (LTCR_GROUP_ORDERS: G, lt_det_ker  *)
(*     L e and lt_quat_h L e have 48, 24 and 8 elements).                    *)
(*                                                                           *)
(* General lemmas (first section; library notions only):                     *)
(*   RING_ORDER_EQ_3: in an integral domain of characteristic not dividing   *)
(*     3, ring_order r z = 3 iff z is a root of X^2 + X + 1 (the case p = 3  *)
(*     of the theorem for a prime p of Library/ringtheory.ml)                *)
(*   REAL_EMBEDDINGS_SUBFIELD_GENERATED_CUBE_ROOT_OF_UNITY: a field          *)
(*     subfield_generated l s with a root of X^2 + X + 1 has no real         *)
(*     embedding (an instance of the theorem of ANT/infinite_places.ml for   *)
(*     a ring with such a root)                                              *)
(*   HAS_SIZE_GROUP_ISOMORPHISM_PREIMAGE: the preimage of a set of n         *)
(*     elements under a group isomorphism has n elements (from the theorem   *)
(*     on preimages under a bijection of Library/card.ml)                    *)
(*   NUMBER_FIELD_CUBE_ROOT_OF_UNITY_PRIME_NORMS: a number field in which    *)
(*     all but finitely many primes P have N(P) == 1 (mod 3) contains a root *)
(*     of X^2 + X + 1.                                                       *)
(* The other general facts of the proofs are library theorems: a complex     *)
(* root of X^2 + X + 1 is not real (Multivariate/complex_algebra.ml); the    *)
(* pointwise stabilizer of a set that the Galois group maps into itself is a *)
(* normal subgroup (Library/galois.ml); a prime Q of O_k over the prime p of *)
(* the integers of the prime subfield contains the rational prime q iff p =  *)
(* (q) (ANT/relative_split.ml); and the normal subgroup lemma of the route   *)
(* below: for l / k Galois, normal subgroups n1, n2 of the Galois group and  *)
(* a finite set t of primes of O_k, if for the unramified primes p outside t *)
(* and the primes Q above them the Frobenius element of Q lies in n2         *)
(* whenever it lies in n1, then n1 is a subset of n2                         *)
(* (ANT/frobenius_density.ml).                                               *)
(*                                                                           *)
(* Route. (1) Norms. For a prime Q of O_L over an unramified prime p <> (3)  *)
(* of the integers of Q0, the dictionary row gives det e (Frob_Q) = N(p) in  *)
(* F_3 (LTCR_DICTIONARY_ROW_NORM: the nonzero primes of the integers of Q0   *)
(* are the (l), RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL of               *)
(* ANT/relative_split.ml, of norm l, PRIME_SUBFIELD_IDEAL_NORM_INTEGER of    *)
(* ANT/ring_of_integers.ml, and the inertia group is trivial by              *)
(* NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP of ANT/nf_decomposition.ml;         *)
(* LTCR_FROBENIUS_IN_DET_KER is the form for a rational prime l: Frob_Q lies *)
(* in lt_det_ker L e iff l == 1 (mod 3)). Frob_Q has order f, the residue    *)
(* degree (NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS), and N(Q) = N(p)^f    *)
(* (RING_OF_INTEGERS_IDEAL_NORM_PRIME), so N(Q) == 1 (mod 3)                 *)
(* (LTCR_PRIME_NORM_MOD_3); the other primes of O_L lie over (3) or over the *)
(* finitely many ramified primes (FINITE_RAMIFIED of ANT/splitting_types.ml, *)
(* NUMBER_FIELD_PRIME_IDEALS_ABOVE), which gives                             *)
(* LTCR_PRIME_NORMS_MOD_3_COFINITE.                                          *)
(* (2) The root. If -3 is not a square in L, FIELD_EXTENSION_SQRT of         *)
(* ANT/quadratic.ml adjoins a square root a; l = L(a) is finite and Galois   *)
(* over L (KUMMER_EXTENSION_ABELIAN of Library/galois.ml, n = 2) and a       *)
(* number field (NUMBER_FIELD_FINITE_EXTENSION). w = (a - 1) / 2 has w^3 =   *)
(* 1, so the Frobenius element of a prime Q of O_l over a prime P of O_L not *)
(* containing 3 maps w to w^N(P)                                             *)
(* (NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY of                          *)
(* FLT/cyclotomic_reciprocity.ml: roots of unity are distinct modulo         *)
(* Q), which is w for N(P) == 1 (mod 3); then it fixes a = 2 w + 1 and is    *)
(* the identity (GALOIS_EXTENSION_SIMPLE_EQ). By the normal subgroup lemma,  *)
(* with n1 the whole group and n2 trivial, the Galois group of l over L is   *)
(* trivial, so a lies in the image of L (GALOIS_EXTENSION_EQ_FIXED_FIELD): a *)
(* contradiction. So -3 = y^2 in L and z = (y - 1) / 2.                      *)
(* (3) The stabilizer. Frob_Q z = z^N(p), which is z iff N(p) == 1 (mod 3)   *)
(* iff det e (Frob_Q) = 1 (LTCR_FROBENIUS_CUBE_ROOT). The stabilizer of z in *)
(* G is the pointwise stabilizer of the set of the roots of X^2 + X + 1 in   *)
(* L, a normal subgroup, and lt_det_ker L e is normal                        *)
(* (LT_DET_KER_NORMAL_SUBGROUP); the normal subgroup lemma, applied both     *)
(* ways with t = {(3)}, gives the equality. The normal subgroup lemma is a   *)
(* consequence of the Frobenius density theorem (ANT/frobenius_density.ml):  *)
(* every s in the group generates a conjugate of the group generated by      *)
(* Frob_Q for infinitely many p.                                             *)
(* (4) K is the fixed field of the group of subfield_generated L {z}         *)
(* (IN_GALOIS_GROUP_SUBFIELD_GENERATED, GALOIS_CORRESPONDENCE of             *)
(* Library/galois.ml). A real embedding would map z to a real root of X^2 +  *)
(* X + 1; and complex conjugation c moves z, as g(c z) = cnj(g z) is not g   *)
(* z, so c is not in lt_det_ker L e.                                         *)
(* (5) Degrees. G has 48 elements (LT_GL2_F3_HAS_SIZE of                     *)
(* FLT/ltlift.ml), lt_det_ker L e is the preimage of the 24 matrices of      *)
(* determinant 1 (CARD_SUBGROUP_GL_MOD_3_INTER_SL of                         *)
(* Library/linear_groups_mod_3.ml) and lt_quat_h L e the preimage of the 8   *)
(* matrices of the quaternion group (LT_G4_Q8_EXPLICIT of                    *)
(* FLT/ltresidual.ml, SL2_MOD_3_QUATERNION_HAS_SIZE); lt_quat_h L e is       *)
(* a normal subgroup (LT_G4_QUAT_H_SUBGROUP, LT_G4_QUAT_H_NORMAL of          *)
(* FLT/ltresidual.ml); the degrees are those of the Galois                   *)
(* correspondence (GALOIS_CORRESPONDENCE_DEGREE,                             *)
(* GALOIS_EXTENSION_NORMAL_SUBGROUP, GALOIS_EXTENSION_EQ_CARD).              *)
(*                                                                           *)
(* The file needs FLT/ltresidual.ml (first, so that the files that it        *)
(* loads are read as in a fresh load of it), ANT/frobenius_density.ml and    *)
(* Library/linear_groups_mod_3.ml. Of the general lemmas the first three are *)
(* corollaries of library theorems.                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 21 theorems of this file are kept.  *)

needs "FLT/ltresidual.ml";;
needs "ANT/frobenius_density.ml";;
needs "Library/linear_groups_mod_3.ml";;
needs "ANT/infinite_places_lemmas.ml";;

let ltcuberoots_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let REAL_EMBEDDINGS_SUBFIELD_GENERATED_CUBE_ROOT_OF_UNITY = prove
 (`!(l:A ring) s z.
        z IN ring_carrier(subfield_generated l s) /\
        ring_add l (ring_add l (ring_mul l z z) z) (ring_1 l) = ring_0 l
        ==> real_embeddings(subfield_generated l s) = {}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_EMBEDDINGS_EMPTY_PRIMITIVE_CUBE_ROOT_OF_UNITY THEN
  EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]);;

let HAS_SIZE_GROUP_ISOMORPHISM_PREIMAGE = prove
 (`!(G:A group) (G':B group) f t n.
        group_isomorphism(G,G') f /\ t SUBSET group_carrier G' /\
        t HAS_SIZE n
        ==> {x | x IN group_carrier G /\ f x IN t} HAS_SIZE n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GROUP_ISOMORPHISM_SUBSET] THEN STRIP_TAC THEN
  UNDISCH_TAC `(t:B->bool) HAS_SIZE n` THEN MATCH_MP_TAC EQ_IMP THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_HAS_SIZE_CONG THEN
  MATCH_MP_TAC CARD_EQ_PREIMAGE THEN ASM SET_TAC[]);;

(* If -3 is not a square in L, the Frobenius elements of L(a) over L, a^2 =  *)
(* -3, are trivial at the primes P with N(P) == 1 (mod 3): they fix w = (a - *)
(* 1) / 2, a cube root of unity, hence a.                                    *)

let NUMBER_FIELD_CUBE_ROOT_OF_UNITY_PRIME_NORMS = prove
 (`!L:A ring.
        number_field L /\
        FINITE {P | prime_ideal (ring_of_integers L) P /\
                    ~(P = {ring_0 L}) /\
                    ~(ideal_norm (ring_of_integers L) P MOD 3 = 1)}
        ==> ?z. z IN ring_carrier L /\
                ring_add L (ring_add L (ring_mul L z z) z) (ring_1 L) =
                ring_0 L`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_CASES_TAC
   `?y:A. y IN ring_carrier L /\
          ring_pow L y 2 = ring_neg L (ring_of_num L 3)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_mul L y y:A = ring_neg L (ring_of_num L 3)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM RING_POW_2]; ALL_TAC] THEN
    ABBREV_TAC `i:A = ring_inv L (ring_of_num L 2)` THEN
    SUBGOAL_THEN
     `(i:A) IN ring_carrier L /\
      ring_mul L (ring_of_num L 2) i = ring_1 L`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "i" THEN
      ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV;
                   NUMBER_FIELD_RING_OF_NUM_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    EXISTS_TAC `ring_mul L i (ring_sub L y (ring_1 L)):A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1] THEN
    MP_TAC(ISPECL [`L:A ring`; `y:A`; `i:A`] (RING_RULE
     `!r (y:A) i.
        ring_mul r (ring_of_num r 2) i = ring_1 r /\
        ring_mul r y y = ring_neg r (ring_of_num r 3)
        ==> ring_add r
             (ring_add r
               (ring_mul r (ring_mul r i (ring_sub r y (ring_1 r)))
                           (ring_mul r i (ring_sub r y (ring_1 r))))
               (ring_mul r i (ring_sub r y (ring_1 r))))
             (ring_1 r) =
            ring_0 r`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:A ring`; `ring_neg L (ring_of_num L 3):A`]
    FIELD_EXTENSION_SQRT) THEN
  ASM_SIMP_TAC[RING_NEG; RING_OF_NUM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`l:(((1->num)->A)->bool) ring`; `h:A->((1->num)->A)->bool`;
    `a:((1->num)->A)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th; RING_OF_NUM;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `subfield_generated l
      ((a:((1->num)->A)->bool) INSERT IMAGE h (ring_carrier(L:A ring))) = l`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET; SUBSET] THEN
    X_GEN_TAC `y:((1->num)->A)->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:((1->num)->A)->bool` o check
     (fun th -> is_forall(concl th) &&
                not (is_imp(snd(dest_forall(concl th))) &&
                     is_neg(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_ADD_IN_SUBFIELD_GENERATED THEN CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_MUL_IN_SUBFIELD_GENERATED THEN CONJ_TAC] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->((1->num)->A)->bool`; `L:A ring`;
    `l:(((1->num)->A)->bool) ring`; `a:((1->num)->A)->bool`; `2`]
   KUMMER_EXTENSION_ABELIAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `{x:A | x IN ring_carrier L /\ ring_pow L x 2 = ring_1 L} =
        {ring_1 L, ring_neg L (ring_1 L)}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
        X_GEN_TAC `x:A` THEN
        ASM_CASES_TAC `(x:A) IN ring_carrier L` THENL
         [MP_TAC(ISPECL [`L:A ring`; `x:A`] (INTEGRAL_DOMAIN_RULE
           `!r x:A. integral_domain r /\ x IN ring_carrier r
                    ==> (ring_pow r x 2 = ring_1 r <=>
                         x = ring_1 r \/ x = ring_neg r (ring_1 r))`)) THEN
          ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
          ASM_SMT_TAC[RING_1; RING_NEG]];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(ring_1 L = ring_neg L (ring_1 L:A))` ASSUME_TAC THENL
       [REWRITE_TAC[RING_RULE
         `!r:A ring. ring_1 r = ring_neg r (ring_1 r) <=>
                     ring_of_num r 2 = ring_0 r`] THEN
        ASM_SIMP_TAC[NUMBER_FIELD_RING_OF_NUM_EQ_0; ARITH_EQ];
        ASM_SIMP_TAC[HAS_SIZE; FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES;
                     IN_INSERT; NOT_IN_EMPTY] THEN
        CONV_TAC NUM_REDUCE_CONV];
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `ring_neg L (ring_of_num L 3):A` THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th; RING_OF_NUM;
                     RING_NEG; MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th])];
    STRIP_TAC] THEN
  SUBGOAL_THEN `number_field(l:(((1->num)->A)->bool) ring)` ASSUME_TAC THENL
   [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN
    MAP_EVERY EXISTS_TAC [`L:A ring`; `h:A->((1->num)->A)->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `i:((1->num)->A)->bool = ring_inv l (ring_of_num l 2)` THEN
  SUBGOAL_THEN
   `(i:((1->num)->A)->bool) IN ring_carrier l /\
    ring_mul l (ring_of_num l 2) i = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN
    ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV;
                 NUMBER_FIELD_RING_OF_NUM_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ABBREV_TAC
   `w:((1->num)->A)->bool = ring_mul l i (ring_sub l a (ring_1 l))` THEN
  SUBGOAL_THEN
   `(w:((1->num)->A)->bool) IN ring_carrier l /\
    ring_pow l w 3 = ring_1 l /\
    ring_add l (ring_add l w w) (ring_1 l) = a`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1] THEN
    SUBGOAL_THEN
     `ring_mul l a (a:((1->num)->A)->bool) = ring_neg l (ring_of_num l 3)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GSYM RING_POW_2]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`l:(((1->num)->A)->bool) ring`; `a:((1->num)->A)->bool`;
      `i:((1->num)->A)->bool`] (RING_RULE
     `!r (y:A) i.
        ring_mul r (ring_of_num r 2) i = ring_1 r /\
        ring_mul r y y = ring_neg r (ring_of_num r 3)
        ==> ring_pow r (ring_mul r i (ring_sub r y (ring_1 r))) 3 =
            ring_1 r /\
            ring_add r
             (ring_add r (ring_mul r i (ring_sub r y (ring_1 r)))
                         (ring_mul r i (ring_sub r y (ring_1 r))))
             (ring_1 r) = y`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:A->((1->num)->A)->bool`; `L:A ring`;
    `l:(((1->num)->A)->bool) ring`;
    `group_carrier(galois_group(L:A ring,l:(((1->num)->A)->bool) ring)
                   (h:A->((1->num)->A)->bool))`;
    `{I:(((1->num)->A)->bool)->(((1->num)->A)->bool)}`;
    `{P | prime_ideal (ring_of_integers L) P /\
          ~(P = {ring_0 (L:A ring)}) /\
          ~(ideal_norm (ring_of_integers L) P MOD 3 = 1)}`]
   NUMBER_FIELD_FROBENIUS_NORMAL_SUBGROUPS_SUBSET) THEN
  MATCH_MP_TAC(TAUT `a /\ ~b ==> (a ==> b) ==> c`) THEN
  ASM_REWRITE_TAC[CARRIER_NORMAL_SUBGROUP_OF] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC
     `galois_group(L:A ring,l:(((1->num)->A)->bool) ring)
                  (h:A->((1->num)->A)->bool)`
     TRIVIAL_NORMAL_SUBGROUP_OF) THEN
    REWRITE_TAC[GALOIS_GROUP];
    REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
    MAP_EVERY X_GEN_TAC [`p:A->bool`; `Q:(((1->num)->A)->bool)->bool`] THEN
    STRIP_TAC THEN
    ABBREV_TAC
     `fr = frobenius_element (L:A ring,l:(((1->num)->A)->bool) ring)
            (h:A->((1->num)->A)->bool) (ring_of_integers l) Q` THEN
    SUBGOAL_THEN `ideal_norm (ring_of_integers L) (p:A->bool) MOD 3 = 1`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_of_num L 3 IN (p:A->bool))` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`ring_of_integers L:A ring`; `p:A->bool`; `3`]
        RING_OF_INT_IN_PRIME_IDEAL) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS; PRIME_3] THEN
      DISCH_THEN(MP_TAC o SPEC
       `&(ideal_norm (ring_of_integers L) (p:A->bool)):int`) THEN
      REWRITE_TAC[RING_OF_INT_OF_NUM; GSYM num_divides] THEN
      MP_TAC(ISPECL [`ring_of_integers L:A ring`; `p:A->bool`]
        IDEAL_NORM_IN_IDEAL) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL; RING_OF_INTEGERS_FINITE_QUOTIENT;
                   RING_OF_INTEGERS] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC[DIVIDES_MOD; ARITH_EQ];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`h:A->((1->num)->A)->bool`; `L:A ring`;
      `l:(((1->num)->A)->bool) ring`; `p:A->bool`;
      `Q:(((1->num)->A)->bool)->bool`; `w:((1->num)->A)->bool`; `3`]
     NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN
    SUBGOAL_THEN
     `ring_pow l (w:((1->num)->A)->bool)
        (ideal_norm (ring_of_integers L) (p:A->bool)) = w`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
       `n MOD 3 = 1 ==> n = 3 * n DIV 3 + 1`)) THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_ONE; RING_POW_1;
                   RING_MUL_LID];
      DISCH_TAC] THEN
    MP_TAC(ISPECL
     [`h:A->((1->num)->A)->bool`; `L:A ring`;
      `l:(((1->num)->A)->bool) ring`; `a:((1->num)->A)->bool`]
     GALOIS_EXTENSION_SIMPLE_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `a:((1->num)->A)->bool`)) THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,l)
        (fr:(((1->num)->A)->bool)->(((1->num)->A)->bool))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD; RING_1;
                   MATCH_MP RING_HOMOMORPHISM_1 th]);
    REWRITE_TAC[SUBSET; IN_SING] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`h:A->((1->num)->A)->bool`; `L:A ring`;
      `l:(((1->num)->A)->bool) ring`] GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `a:((1->num)->A)->bool` o MATCH_MP
     (SET_RULE `s = t ==> !x:C. x IN s ==> x IN t`)) THEN
    CONV_TAC(LAND_CONV(REWRITE_CONV[fixed_field; IN_ELIM_THM; IN_IMAGE])) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `f:(((1->num)->A)->bool)->(((1->num)->A)->bool)` THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(SUBST1_TAC o C MATCH_MP th)) THEN
      REWRITE_TAC[I_THM];
      DISCH_THEN(X_CHOOSE_THEN `y:A`
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC))] THEN
    UNDISCH_TAC
     `~(?y:A. y IN ring_carrier L /\
              ring_pow L y 2 = ring_neg L (ring_of_num L 3))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`L:A ring`; `l:(((1->num)->A)->bool) ring`;
      `h:A->((1->num)->A)->bool`; `ring_pow L (y:A) 2`;
      `ring_neg L (ring_of_num L 3):A`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[RING_POW; RING_NEG; RING_OF_NUM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th; RING_OF_NUM;
                   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th])]);;

(* ------------------------------------------------------------------------- *)
(* The dictionary row at a prime of the integers of the prime subfield, and  *)
(* the norms of the primes of L.                                             *)
(* ------------------------------------------------------------------------- *)

let LTCR_DICTIONARY_ROW_NORM = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) p Q.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        lt_det_dictionary_row L e /\
        prime_ideal (ring_of_integers(subfield_generated L {})) p /\
        ~(p = {ring_0 L}) /\
        prime_ideal (ring_of_integers L) Q /\ IMAGE I p SUBSET Q /\
        ramification_index
          (ring_of_integers(subfield_generated L {}),ring_of_integers L)
          I Q = 1 /\
        ~(ring_of_num L 3 IN Q)
        ==> ring_matrix_det (integer_mod_ring 3)
              (e(frobenius_element(subfield_generated L {},L) I
                   (ring_of_integers L) Q)) =
            ring_of_num (integer_mod_ring 3)
              (ideal_norm (ring_of_integers(subfield_generated L {})) p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(L:B ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `p:B->bool`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `&l:int`] PRIME_SUBFIELD_IDEAL_NORM_INTEGER) THEN
  ASM_REWRITE_TAC[INT_OF_NUM_EQ; RING_OF_INT_OF_NUM; INT_ABS_NUM;
                  NUM_OF_INT_OF_NUM] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `l:num`]
    RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [lt_det_dictionary_row]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ring_of_num L l IN {ring_0 (L:B ring)}` THEN
    ASM_SIMP_TAC[IN_SING; NUMBER_FIELD_RING_OF_NUM_EQ_0];
    MP_TAC(ISPECL
     [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
      `ideal_generated (ring_of_integers(subfield_generated L {}))
         {ring_of_num L l:B}`; `Q:B->bool`]
     NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]]);;

let LTCR_PRIME_NORM_MOD_3 = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) p Q.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        prime_ideal (ring_of_integers(subfield_generated L {})) p /\
        ~(p = {ring_0 L}) /\
        prime_ideal (ring_of_integers L) Q /\ IMAGE I p SUBSET Q /\
        ramification_index
          (ring_of_integers(subfield_generated L {}),ring_of_integers L)
          I Q = 1 /\
        ~(ring_of_num L 3 IN Q)
        ==> ideal_norm (ring_of_integers L) Q MOD 3 = 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`; `p:B->bool`; `Q:B->bool`]
    LTCR_DICTIONARY_ROW_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = galois_group(subfield_generated L {},L) (I:B->B)` THEN
  ABBREV_TAC
   `fr = frobenius_element(subfield_generated L {},L) (I:B->B)
           (ring_of_integers L) Q` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`; `p:B->bool`;
    `Q:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `fr:B->B` o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`; `p:B->bool`;
    `Q:B->bool`] NUMBER_FIELD_DECOMPOSITION_GROUP_FROBENIUS) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`subfield_generated L {}:B ring`; `L:B ring`; `I:B->B`; `p:B->bool`;
    `Q:B->bool`] RING_OF_INTEGERS_IDEAL_NORM_PRIME) THEN
  ASM_SIMP_TAC[SUBFIELD_GENERATED; FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_I] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`G:(B->B)group`; `fr:B->B`] GROUP_POW_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `\g. ring_matrix_det (integer_mod_ring 3) ((e:(B->B)->int^2^2) g)`) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th;
                 MATCH_MP GROUP_HOMOMORPHISM_OF_ID th]) THEN
  SUBGOAL_THEN
   `(e:(B->B)->int^2^2) fr IN
    group_carrier(general_linear_group(integer_mod_ring 3))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_homomorphism]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW
    (ISPEC `integer_mod_ring 3` (INST_TYPE [`:2`,`:N`]
       GROUP_HOMOMORPHISM_RING_MATRIX_DET))] THEN
  ASM_REWRITE_TAC[UNIT_GROUP_POW; GENERAL_LINEAR_GROUP; RING_MATRIX_DET_1;
                  GSYM RING_OF_NUM_EXP] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ; INTEGER_MOD_RING_CHAR] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV);;

let LTCR_PRIME_NORMS_MOD_3_COFINITE = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> FINITE {P | prime_ideal (ring_of_integers L) P /\
                        ~(P = {ring_0 L}) /\
                        ~(ideal_norm (ring_of_integers L) P MOD 3 = 1)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `field(subfield_generated (L:B ring) {}) /\
    ring_homomorphism(subfield_generated L {},L) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
                 RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `3`] RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN
  ASM_REWRITE_TAC[PRIME_3] THEN
  ABBREV_TAC
   `p3 = ideal_generated (ring_of_integers(subfield_generated L {}))
           {ring_of_num L 3:B}` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `UNIONS (IMAGE
      (\p. {P | prime_ideal (ring_of_integers L) P /\
                IMAGE (I:B->B) p SUBSET P})
      (p3 INSERT
       {p | prime_ideal (ring_of_integers(subfield_generated L {})) p /\
            ~(p = {ring_0 (L:B ring)}) /\
            ~(unramified
               (ring_of_integers(subfield_generated L {}),
                ring_of_integers L) (I:B->B) p)}))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FORALL_IN_INSERT;
                IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[FINITE_INSERT] THEN
      MP_TAC(ISPECL
       [`subfield_generated L {}:B ring`; `L:B ring`; `I:B->B`]
       FINITE_RAMIFIED) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      MP_TAC(ISPECL
       [`subfield_generated L {}:B ring`; `L:B ring`; `I:B->B`;
        `p3:B->bool`] NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)];
      X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`subfield_generated L {}:B ring`; `L:B ring`; `I:B->B`;
        `p:B->bool`] NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
      ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)]];
    GEN_REWRITE_TAC I [SUBSET] THEN
    REWRITE_TAC[IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE; IN_INSERT] THEN
    X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`subfield_generated L {}:B ring`; `L:B ring`; `I:B->B`; `P:B->bool`]
     RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED);
                    EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `p:B->bool` STRIP_ASSUME_TAC) (LABEL_TAC "uniq")) THEN
    EXISTS_TAC `p:B->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~a /\ b ==> F) ==> a \/ ~b`) THEN STRIP_TAC THEN
    UNDISCH_TAC `~(ideal_norm (ring_of_integers L) (P:B->bool) MOD 3 = 1)` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC LTCR_PRIME_NORM_MOD_3 THEN
    MAP_EVERY EXISTS_TAC [`e:(B->B)->int^2^2`; `p:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[unramified];
      DISCH_TAC THEN
      REMOVE_THEN "uniq" (MP_TAC o SPECL [`p:B->bool`; `p3:B->bool`]) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `P:B->bool`) THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL]]]);;

let LTCR_CUBE_ROOT_EXISTS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> ?z. z IN ring_carrier L /\
                ring_add L (ring_add L (ring_mul L z z) z) (ring_1 L) =
                ring_0 L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `L:B ring` NUMBER_FIELD_CUBE_ROOT_OF_UNITY_PRIME_NORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC LTCR_PRIME_NORMS_MOD_3_COFINITE THEN
  EXISTS_TAC `e:(B->B)->int^2^2` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius elements and a root z of X^2 + X + 1; lt_det_ker L e is the *)
(* stabilizer of z, and its fixed field is generated by z.                   *)
(* ------------------------------------------------------------------------- *)

let LTCR_FROBENIUS_CUBE_ROOT = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) z p Q.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        lt_det_dictionary_row L e /\
        z IN ring_carrier L /\
        ring_add L (ring_add L (ring_mul L z z) z) (ring_1 L) = ring_0 L /\
        prime_ideal (ring_of_integers(subfield_generated L {})) p /\
        ~(p = {ring_0 L}) /\
        ~(p = ideal_generated (ring_of_integers(subfield_generated L {}))
                 {ring_of_num L 3}) /\
        prime_ideal (ring_of_integers L) Q /\ IMAGE I p SUBSET Q /\
        ramification_index
          (ring_of_integers(subfield_generated L {}),ring_of_integers L)
          I Q = 1
        ==> (frobenius_element(subfield_generated L {},L) I
               (ring_of_integers L) Q z = z <=>
             ring_matrix_det (integer_mod_ring 3)
              (e(frobenius_element(subfield_generated L {},L) I
                   (ring_of_integers L) Q)) =
             ring_1(integer_mod_ring 3))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `ring_char(L:B ring) = 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[number_field]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `z:B`] (INTEGRAL_DOMAIN_RULE
   `!r z:A. integral_domain r /\ ~(ring_char r divides 3) /\
            z IN ring_carrier r /\
            ring_add r (ring_add r (ring_mul r z z) z) (ring_1 r) = ring_0 r
            ==> ring_pow r z 3 = ring_1 r /\
                ~(z = ring_1 r) /\ ~(ring_mul r z z = z)`)) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; DIVIDES_ZERO; ARITH_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num L 3 IN (Q:B->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:B ring`; `3`; `p:B->bool`; `Q:B->bool`]
      RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL_BELOW) THEN
    ASM_REWRITE_TAC[PRIME_3] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`; `p:B->bool`; `Q:B->bool`]
    LTCR_DICTIONARY_ROW_NORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
    `p:B->bool`; `Q:B->bool`; `z:B`; `3`]
   NUMBER_FIELD_FROBENIUS_ELEMENT_ROOT_OF_UNITY) THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED); ARITH_EQ;
               FIELD_SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_I] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `IMAGE (I:B->B) p SUBSET Q` THEN
    UNDISCH_TAC `~(ring_of_num L 3 IN (Q:B->bool))` THEN
    REWRITE_TAC[IMAGE_I] THEN SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`L:B ring`; `z:B`; `3`;
    `ideal_norm (ring_of_integers(subfield_generated L {})) (p:B->bool)`]
   RING_POW_MOD_ORDER_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ; INTEGER_MOD_RING_CHAR] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL
   [`ideal_norm (ring_of_integers(subfield_generated L {})) (p:B->bool)`;
    `3`] MOD_LT_EQ) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`ideal_norm (ring_of_integers(subfield_generated L {}))
              (p:B->bool) MOD 3`,`m:num`) THEN
  REWRITE_TAC[ARITH_RULE `m < 3 <=> m = 0 \/ m = 1 \/ m = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_POW_0; RING_POW_1; RING_POW_2; ARITH_EQ] THEN
  ASM_MESON_TAC[]);;

let LT_DET_KER_EQ_CUBE_ROOT_STABILIZER = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) z.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        z IN ring_carrier L /\
        ring_add L (ring_add L (ring_mul L z z) z) (ring_1 L) = ring_0 L
        ==> lt_det_ker L e =
            {g | g IN group_carrier
                       (galois_group(subfield_generated L {},L) I) /\
                 g z = z}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_DET_KER_NORMAL_SUBGROUP) THEN
  ABBREV_TAC `G = galois_group(subfield_generated L {},L) (I:B->B)` THEN
  ABBREV_TAC
   `s = {x:B | x IN ring_carrier L /\
               ring_add L (ring_add L (ring_mul L x x) x) (ring_1 L) =
               ring_0 L}` THEN
  SUBGOAL_THEN `!f:B->B. f IN group_carrier G ==> IMAGE f s SUBSET s`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(L,L) (f:B->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(AP_TERM `f:B->B` (ASSUME
     `ring_add L (ring_add L (ring_mul L x x) x) (ring_1 L) =
      ring_0 (L:B ring)`)) THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_MUL th;
                   MATCH_MP RING_HOMOMORPHISM_1 th;
                   MATCH_MP RING_HOMOMORPHISM_0 th;
                   RING_ADD; RING_MUL; RING_1]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{g:B->B | g IN group_carrier G /\ !x. x IN s ==> g x = x} =
    {g | g IN group_carrier G /\ g z = z}`
  (LABEL_TAC "stab") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `g:B->B` THEN
    ASM_CASES_TAC `(g:B->B) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    EQ_TAC THENL
     [DISCH_THEN MATCH_MP_TAC THEN EXPAND_TAC "s" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      DISCH_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism(L,L) (g:B->B)` ASSUME_TAC THENL
     [ASM_MESON_TAC[GALOIS_GROUP_RING_HOMOMORPHISM]; ALL_TAC] THEN
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`L:B ring`; `x:B`; `z:B`] (INTEGRAL_DOMAIN_RULE
     `!r x z:A.
        integral_domain r /\
        x IN ring_carrier r /\ z IN ring_carrier r /\
        ring_add r (ring_add r (ring_mul r z z) z) (ring_1 r) = ring_0 r /\
        ring_add r (ring_add r (ring_mul r x x) x) (ring_1 r) = ring_0 r
        ==> x = z \/ x = ring_neg r (ring_add r (ring_1 r) z)`)) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                   MATCH_MP RING_HOMOMORPHISM_NEG th;
                   MATCH_MP RING_HOMOMORPHISM_1 th;
                   RING_ADD; RING_1]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`; `s:B->bool`]
   GALOIS_GROUP_POINTWISE_STABILIZER_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!p Q. prime_ideal (ring_of_integers(subfield_generated L {})) p /\
          ~(p = {ring_0 (L:B ring)}) /\
          ~(p IN {ideal_generated
                    (ring_of_integers(subfield_generated L {}))
                    {ring_of_num L 3}}) /\
          unramified
           (ring_of_integers(subfield_generated L {}),ring_of_integers L)
           (I:B->B) p /\
          prime_ideal (ring_of_integers L) Q /\ IMAGE I p SUBSET Q
          ==> frobenius_element(subfield_generated L {},L) I
                (ring_of_integers L) Q IN group_carrier G /\
              (frobenius_element(subfield_generated L {},L) I
                (ring_of_integers L) Q IN lt_det_ker L (e:(B->B)->int^2^2) <=>
               frobenius_element(subfield_generated L {},L) I
                (ring_of_integers L) Q IN
               {g | g IN group_carrier G /\ !x. x IN s ==> g x = x})`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_SING] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ramification_index
       (ring_of_integers(subfield_generated L {}),ring_of_integers L)
       (I:B->B) Q = 1`
    ASSUME_TAC THENL [ASM_SMT_TAC[unramified]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`; `p:B->bool`;
        `Q:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
      DISCH_THEN(MP_TAC o SPEC
       `frobenius_element(subfield_generated L {},L) (I:B->B)
          (ring_of_integers L) Q` o CONJUNCT1 o CONJUNCT2) THEN
      SIMP_TAC[];
      DISCH_TAC] THEN
    USE_THEN "stab" SUBST1_TAC THEN
    ASM_REWRITE_TAC[lt_det_ker; IN_ELIM_THM] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LTCR_FROBENIUS_CUBE_ROOT THEN
    EXISTS_TAC `p:B->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "stab" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
      `lt_det_ker L (e:(B->B)->int^2^2)`;
      `{g:B->B | g IN group_carrier G /\ !x. x IN s ==> g x = x}`;
      `{ideal_generated (ring_of_integers(subfield_generated L {}))
          {ring_of_num L 3:B}}`]
     NUMBER_FIELD_FROBENIUS_NORMAL_SUBGROUPS_SUBSET);
    MP_TAC(ISPECL
     [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
      `{g:B->B | g IN group_carrier G /\ !x. x IN s ==> g x = x}`;
      `lt_det_ker L (e:(B->B)->int^2^2)`;
      `{ideal_generated (ring_of_integers(subfield_generated L {}))
          {ring_of_num L 3:B}}`]
     NUMBER_FIELD_FROBENIUS_NORMAL_SUBGROUPS_SUBSET)] THEN
  ASM_REWRITE_TAC[FINITE_SING; CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let LT_CUBE_ROOT_OF_UNITY = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> ?z. z IN ring_carrier L /\
                (!g. g IN lt_det_ker L e ==> g z = z) /\
                ring_add L (ring_add L (ring_mul L z z) z) (ring_1 L) =
                ring_0 L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`] LTCR_CUBE_ROOT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`; `z:B`]
    LT_DET_KER_EQ_CUBE_ROOT_STABILIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* No real embeddings; complex conjugation has determinant -1.               *)
(* ------------------------------------------------------------------------- *)

let LT_SUBFIELD_NO_REAL_EMBEDDING = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) s.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        fixed_field L (lt_det_ker L e) SUBSET s
        ==> real_embeddings(subfield_generated L s) = {}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`] LT_CUBE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC REAL_EMBEDDINGS_SUBFIELD_GENERATED_CUBE_ROOT_OF_UNITY THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  ASM_REWRITE_TAC[fixed_field; IN_ELIM_THM]);;

let LT_FIXED_FIELD_NO_REAL_EMBEDDING = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) H.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        H SUBSET lt_det_ker L e
        ==> real_embeddings(subfield_generated L (fixed_field L H)) = {}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_SUBFIELD_NO_REAL_EMBEDDING THEN
  EXISTS_TAC `e:(B->B)->int^2^2` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN ASM_REWRITE_TAC[]);;

let LT_QUAT_H_FIXED_FIELD_NO_REAL_EMBEDDING = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) H.
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        H SUBSET lt_quat_h L e
        ==> real_embeddings(subfield_generated L (fixed_field L H)) = {}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_FIXED_FIELD_NO_REAL_EMBEDDING THEN
  EXISTS_TAC `e:(B->B)->int^2^2` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LT_QUAT_H_ID) THEN
  ASM SET_TAC[]);;

let LT_K6_NO_REAL_EMBEDDING = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_homomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e
        ==> real_embeddings
             (subfield_generated L (fixed_field L (lt_quat_h L e))) = {}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LT_QUAT_H_FIXED_FIELD_NO_REAL_EMBEDDING THEN
  EXISTS_TAC `e:(B->B)->int^2^2` THEN ASM_REWRITE_TAC[SUBSET_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The degrees of the fixed fields, for an isomorphism e onto GL2(F_3).      *)
(* ------------------------------------------------------------------------- *)

let LTCR_GROUP_ORDERS = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> group_carrier(galois_group(subfield_generated L {},L) I)
            HAS_SIZE 48 /\
            lt_det_ker L e HAS_SIZE 24 /\
            lt_quat_h L e HAS_SIZE 8`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  ABBREV_TAC `G = galois_group(subfield_generated L {},L) (I:B->B)` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CARD_EQ_GROUP_ISOMORPHIC_IMAGE o check
     (fun th -> fst(dest_const(fst(strip_comb(concl th)))) =
                "group_isomorphism")) THEN
    DISCH_THEN(fun th ->
      REWRITE_TAC[MATCH_MP CARD_HAS_SIZE_CONG th; LT_GL2_F3_HAS_SIZE]);
    SUBGOAL_THEN
     `lt_det_ker L (e:(B->B)->int^2^2) =
      {g | g IN group_carrier G /\
           e g IN
           {m:int^2^2 |
              m IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
              ring_matrix_det (integer_mod_ring 3) m = &1}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[lt_det_ker; EXTENSION; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
      CONV_TAC INT_REDUCE_CONV THEN
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
       [group_homomorphism]) THEN
      SET_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_GROUP_ISOMORPHISM_PREIMAGE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC
     `group_carrier(general_linear_group(integer_mod_ring 3):(int^2^2)group)`
     CARD_SUBGROUP_GL_MOD_3_INTER_SL) THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN ANTS_TAC THENL
     [EXISTS_TAC `ring_mat2 (&1:int) (&0) (&0) (&2)` THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
      CONV_TAC(DEPTH_CONV RING_MAT2_MOD_3_CONV) THEN
      REWRITE_TAC[IN_INTEGER_MOD_RING_3_CARRIER;
                  RING_UNIT_INTEGER_MOD_RING_3; INTEGER_MOD_RING_CLAUSES] THEN
      CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(general_linear_group(integer_mod_ring 3):(int^2^2)group)
      INTER group_carrier(special_linear_group(integer_mod_ring 3)) =
      {m:int^2^2 |
         m IN group_carrier(general_linear_group(integer_mod_ring 3)) /\
         ring_matrix_det (integer_mod_ring 3) m = &1}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; SPECIAL_LINEAR_GROUP;
                  GENERAL_LINEAR_GROUP; INTEGER_MOD_RING_CLAUSES] THEN
      CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC LT_GL2_F3_HAS_SIZE THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `group_carrier(general_linear_group(integer_mod_ring 3):
                      (int^2^2)group)` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ASM_ARITH_TAC];
    SUBGOAL_THEN
     `lt_quat_h L (e:(B->B)->int^2^2) =
      {g | g IN group_carrier G /\
           e g IN
       {ring_mat2 (&1:int) (&0) (&0) (&1),
       ring_mat2 (&2:int) (&0) (&0) (&2),
       ring_mat2 (&0:int) (&1) (&2) (&0), ring_mat2 (&0:int) (&2) (&1) (&0),
       ring_mat2 (&1:int) (&1) (&1) (&2), ring_mat2 (&1:int) (&2) (&2) (&2),
       ring_mat2 (&2:int) (&1) (&1) (&1), ring_mat2 (&2:int) (&2) (&2) (&1)}}`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN
      REWRITE_TAC[EXTENSION; lt_quat_h; lt_sylow_h; lt_det_ker; IN_INTER;
                  IN_ELIM_THM; GSYM LT_G4_Q8_EXPLICIT; IN_IMAGE;
                  INTEGER_MOD_RING] THEN
      CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_GROUP_ISOMORPHISM_PREIMAGE THEN
    EXISTS_TAC `general_linear_group(integer_mod_ring 3):(int^2^2)group` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_IMP_SUBSET THEN
      REWRITE_TAC[LT_G4_QUAT8_SUBGROUP];
      ALL_TAC] THEN
    MP_TAC SL2_MOD_3_QUATERNION_HAS_SIZE THEN
    REWRITE_TAC[SL2_MOD_3_QUATERNION_ELEMENTS] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INSERT; NOT_IN_EMPTY] THEN SMT_TAC[]]);;

let LT_K6_DEGREES = prove
 (`!(L:B ring) (e:(B->B)->int^2^2).
        number_field L /\ galois_extension(subfield_generated L {},L) I /\
        group_isomorphism
         (galois_group(subfield_generated L {},L) I,
          general_linear_group(integer_mod_ring 3)) e
        ==> extension_degree
             (subfield_generated L {},
              subfield_generated L (fixed_field L (lt_det_ker L e))) I = 2 /\
            extension_degree
             (subfield_generated L {},
              subfield_generated L (fixed_field L (lt_quat_h L e))) I = 6 /\
            extension_degree
             (subfield_generated L (fixed_field L (lt_det_ker L e)),
              subfield_generated L (fixed_field L (lt_quat_h L e))) I = 3 /\
            galois_extension
             (subfield_generated L {},
              subfield_generated L (fixed_field L (lt_quat_h L e))) I /\
            group_carrier
             (galois_group
               (subfield_generated L {},
                subfield_generated L (fixed_field L (lt_quat_h L e))) I)
            HAS_SIZE 6`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  MP_TAC(ISPECL [`L:B ring`; `e:(B->B)->int^2^2`] LTCR_GROUP_ORDERS) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_DET_KER_NORMAL_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LT_G4_QUAT_H_NORMAL) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP LT_QUAT_H_ID) THEN
  ABBREV_TAC `n = lt_det_ker L (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `q = lt_quat_h L (e:(B->B)->int^2^2)` THEN
  ABBREV_TAC `G = galois_group(subfield_generated L {},L) (I:B->B)` THEN
  SUBGOAL_THEN `(n:(B->B)->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:(B->B)->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NORMAL_SUBGROUP_CONJUGATION; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
    `n:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
    `q:(B->B)->bool`] GALOIS_GROUP_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
    `fixed_field L (n:(B->B)->bool)`] GALOIS_CORRESPONDENCE_DEGREE) THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
    `fixed_field L (q:(B->B)->bool)`] GALOIS_CORRESPONDENCE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated L (fixed_field L (n:(B->B)->bool))) =
    fixed_field L n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD]; ALL_TAC] THEN
  ABBREV_TAC `Kq = subfield_generated L (fixed_field L (n:(B->B)->bool))` THEN
  ABBREV_TAC `K6 = subfield_generated L (fixed_field L (q:(B->B)->bool))` THEN
  SUBGOAL_THEN
   `finite_extension(Kq:B ring,L) I /\ galois_extension(Kq,L) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
        `fixed_field L (n:(B->B)->bool)`]
       FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL
       [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
        `fixed_field L (n:(B->B)->bool)`]
       GALOIS_EXTENSION_SUBFIELD_GENERATED) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:B->B`; `Kq:B ring`; `L:B ring`; `fixed_field L (q:(B->B)->bool)`]
   GALOIS_CORRESPONDENCE_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_I] THEN
    MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
    `fixed_field L (q:(B->B)->bool)`] GALOIS_EXTENSION_NORMAL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`I:B->B`; `subfield_generated L {}:B ring`; `L:B ring`;
    `fixed_field L (q:(B->B)->bool)`] FINITE_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:B->B`; `subfield_generated L {}:B ring`; `K6:B ring`]
    GALOIS_EXTENSION_EQ_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_GALOIS_GROUP] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_numeral(rand(concl th))))) THEN
  ARITH_TAC);;

the_interface := ltcuberoots_saved_interface;;
