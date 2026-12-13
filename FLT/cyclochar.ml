(* ========================================================================= *)
(* The mod-n cyclotomic character and Frobenius at primes not dividing n.    *)
(* For a field k and n <> 0,                                                 *)
(*                                                                           *)
(*   cyclotomic_character k n f =                                            *)
(*     @c. c IN group_carrier(unit_group(integer_mod_ring n)) /\             *)
(*         !x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k              *)
(*             ==> f x = ring_pow k x (num_of_int c)                         *)
(*                                                                           *)
(* is the action of f on the n-th roots of unity of k: if k is an integral   *)
(* domain with z of order n (ring_order k z = n), then for every ring        *)
(* automorphism f it is the unique unit c mod n with f z = z^c               *)
(* (CYCLOTOMIC_CHARACTER, CYCLOTOMIC_CHARACTER_UNIQUE). The setting of       *)
(* FLT/qbar.ml: k0 = subfield_generated k {}, G =                            *)
(* galois_group(k0,k) I, v a valuation subring of k with maximal ideal m     *)
(* over a prime p, D_V and I_V its decomposition and inertia groups.         *)
(*                                                                           *)
(*   chi_n is a homomorphism on every Galois group of k, continuous for the  *)
(*   Krull topology and the discrete units, with kernel Gal(k/Q(z))          *)
(*   (CYCLOTOMIC_CHARACTER_HOMOMORPHISM, _CONTINUOUS, _KERNEL)               *)
(*   for k of characteristic 0 Galois over k0, chi_n maps G onto the units   *)
(*   (CYCLOTOMIC_CHARACTER_EPIMORPHISM, QBAR_CYCLOTOMIC_CHARACTER)           *)
(*   in k = Q(z), a prime P of O_k over p not dividing n is unramified and   *)
(*   Frob_P z = z^p (CYCLOTOMIC_FIELD_INERTIA_GROUP,                         *)
(*   CYCLOTOMIC_FIELD_FROBENIUS_ELEMENT)                                     *)
(*   for v over p not dividing n: I_V fixes the n-th roots of unity          *)
(*   (QBAR_CYCLOTOMIC_INERTIA), Q(z) is unramified below v with Frob z = z^p *)
(*   (QBAR_CYCLOTOMIC_UNRAMIFIED), chi_n(f) = p mod n for every f IN G with  *)
(*   f(x) == x^p (mod m) on O_k, the coset of QBAR_FROBENIUS_COSET           *)
(*   (QBAR_CYCLOTOMIC_FROBENIUS), and one f IN D_V does this for every n     *)
(*   prime to p (QBAR_FROBENIUS_ROOTS_OF_UNITY)                              *)
(*                                                                           *)
(* Routes: n-th roots of unity are algebraic integers                        *)
(* (ROOT_OF_UNITY_IN_RING_OF_INTEGERS) and stay distinct modulo an ideal j   *)
(* of an integral domain with n NOTIN j (ROOTS_OF_UNITY_EQ_MOD_IDEAL: if     *)
(* x y^(n-1) = 1 + t with t IN j, then (1 + t)^n = 1 + n t + t^2 w           *)
(* forces t = 0), so a congruence f(x) == x^q (mod m) on O_k gives f x = x^q *)
(* on the n-th roots of unity (QBAR_CYCLOTOMIC_CONGRUENCE); q = 1 is inertia *)
(* and q = p is Frobenius. Continuity: the fibres of chi_n are the sets      *)
(* {f | f z = z^c}, open in the pointwise topology. Surjectivity: Q(z) is a  *)
(* finite Galois subfield (QBAR_CYCLOTOMIC_SUBFIELD) whose Galois group      *)
(* gives every unit (CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS, from the          *)
(* irreducibility of Phi_n over Q in ANT/cyclotomic_field.ml), and G         *)
(* restricts onto it (QBAR_RESTRICTION). The finite Frobenius:               *)
(* FROBENIUS_ELEMENT, the image of k0 in O_k / P having p elements           *)
(* (NUMBER_FIELD_RESIDUE_PRIME_FIELD_CARD).                                  *)
(*                                                                           *)
(* References: Neukirch, Algebraic Number Theory, Chap. I, section 10,       *)
(* Proposition (10.3) and its proof, pp. 60-62 (the n-th roots of unity stay *)
(* distinct modulo a prime over p not dividing n); Neukirch, Schmidt and     *)
(* Wingberg, Cohomology of Number Fields, Chap. VII, section 3, Definition   *)
(* (7.3.6), p. 397 (the cyclotomic character).                               *)
(*                                                                           *)
(* Uses: ANT/cyclotomic_galois.ml, then FLT/qbar.ml (which loads             *)
(* ANT/valuation_residue.ml and FLT/infgalois.ml): the ANT files come        *)
(* before infgalois.ml's Multivariate.                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 9 theorems of this file are kept.    *)

needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "FLT/qbar.ml";;
needs "ANT/cyclotomic_character.ml";;

(* ------------------------------------------------------------------------- *)
(* The mod-n cyclotomic character.                                           *)
(* ------------------------------------------------------------------------- *)

let CYCLOTOMIC_CHARACTER_CONTINUOUS_KRULL = prove
 (`!(h:B->A) k' k n z.
        integral_domain k /\ z IN ring_carrier k /\ ring_order k z = n /\
        ~(n = 0)
        ==> continuous_map
             (krull_topology(k',k) h,
              discrete_topology(group_carrier(unit_group(integer_mod_ring n))))
             (cyclotomic_character k n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY_FIBRES] THEN
  REWRITE_TAC[krull_topology; TOPSPACE_POINTWISE_TOPOLOGY] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:A->A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `f:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    ALL_TAC] THEN
  X_GEN_TAC `c:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{f | f IN group_carrier(galois_group(k',k) (h:B->A)) /\
         cyclotomic_character k n f = c} =
    {f | f IN group_carrier(galois_group(k',k) h) /\
         f z = ring_pow k z (num_of_int c)}`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:A->A` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC `(f:A->A) IN group_carrier(galois_group(k',k) (h:B->A))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CYCLOTOMIC_CHARACTER_UNIQUE THEN
    ASM_MESON_TAC[GALOIS_GROUP_RING_AUTOMORPHISM];
    REWRITE_TAC[OPEN_IN_POINTWISE_TOPOLOGY_POINT]]);;

let CYCLOTOMIC_CHARACTER_KERNEL_Q = prove
 (`!(k:A ring) n z.
        field k /\ z IN ring_carrier k /\ ring_order k z = n /\ ~(n = 0)
        ==> group_kernel
             (galois_group(subfield_generated k {},k) I,
              unit_group(integer_mod_ring n))
             (cyclotomic_character k n) =
            group_carrier(galois_group(subfield_generated k {z},k) I)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `f:A->A` THEN
  MP_TAC(ISPECL [`I:A->A`; `f:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `ring_carrier(subfield_generated k {z:A})`]
    IN_GALOIS_GROUP_INTERMEDIATE) THEN
  REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; IMAGE_I] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; SING_SUBSET; EMPTY_SUBSET] THEN
    MP_TAC(ISPEC `subfield_generated k {z:A}` RING_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[group_kernel; IN_ELIM_THM; UNIT_GROUP] THEN
  ASM_CASES_TAC
   `(f:A->A) IN
    group_carrier(galois_group(subfield_generated k {},k) I)`
  THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `f:A->A`;
                 `ring_1(integer_mod_ring n)`] CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      MP_TAC(ISPEC `unit_group(integer_mod_ring n)` GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 UNIT_GROUP)]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `1:num`] RING_POW_MOD_ORDER) THEN
  ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN SUBST1_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->A`] SUBFIELD_OF_FIXPOINTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ring_endomorphism] THEN
      FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `{x:A | x IN ring_carrier k /\ f x = x}`;
                   `{z:A}`] SUBFIELD_GENERATED_MINIMAL) THEN
    ASM_REWRITE_TAC[SING_SUBSET; EMPTY_SUBSET; IN_ELIM_THM] THEN SET_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING;
                                                                 NOT_IN_EMPTY]]);;

let QBAR_CYCLOTOMIC_SUBFIELD = prove
 (`!(k:A ring) z n.
        ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        z IN ring_carrier k /\ ring_order k z = n /\ ~(n = 0)
        ==> ring_carrier(subfield_generated k {z}) IN
            finite_galois_subfields(subfield_generated k {},k) I /\
            subfield_generated k (ring_carrier(subfield_generated k {z})) =
            subfield_generated k {z} /\
            number_field(subfield_generated k {z}) /\
            z IN ring_carrier(subfield_generated k {z}) /\
            ring_order (subfield_generated k {z}) z = n /\
            subfield_generated (subfield_generated k {z}) {z} =
            subfield_generated k {z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier(subfield_generated k {z})` ASSUME_TAC
  THENL [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC[IN_SING;
                                                                      NOT_IN_EMPTY];
         ALL_TAC] THEN
  SUBGOAL_THEN `number_field(subfield_generated k {z:A})` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `z:A`] FINITE_GALOIS_SUBFIELDS_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `e:A->bool`] QBAR_FINITE_GALOIS_SUBFIELD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated k (e:A->bool)`; `{z:A}`]
      NUMBER_FIELD_SUBFIELD_GENERATED) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
               SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  REWRITE_TAC[IN_FINITE_GALOIS_SUBFIELDS; IMAGE_I] THEN
  ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED;
               SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBFIELD_GENERATED_MINIMAL THEN
    ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED; SING_SUBSET; EMPTY_SUBSET] THEN
    MP_TAC(ISPEC `subfield_generated k {z:A}` RING_0) THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED];
    UNDISCH_TAC `number_field(subfield_generated k {z:A})` THEN
    SIMP_TAC[number_field; PRIME_SUBFIELD_SUBFIELD_GENERATED];
    MP_TAC(ISPECL [`subfield_generated k {z:A}`; `z:A`; `n:num`]
      CYCLOTOMIC_FIELD_GALOIS_EXTENSION) THEN
    ASM_SIMP_TAC[RING_ORDER_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT;
                 PRIME_SUBFIELD_SUBFIELD_GENERATED]]);;

let QBAR_CYCLOTOMIC_CHARACTER = prove
 (`!(k:A ring) n.
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraic_extension(subfield_generated k {},k) I /\ ~(n = 0)
        ==> group_epimorphism
             (galois_group(subfield_generated k {},k) I,
              unit_group(integer_mod_ring n))
             (cyclotomic_character k n) /\
            continuous_map
             (krull_topology(subfield_generated k {},k) I,
              discrete_topology(group_carrier(unit_group(integer_mod_ring n))))
             (cyclotomic_character k n) /\
            !f x. f IN group_carrier
                        (galois_group(subfield_generated k {},k) I) /\
                  x IN ring_carrier k /\ ring_pow k x n = ring_1 k
                  ==> f x = ring_pow k x
                    (num_of_int(cyclotomic_character k n f))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ASM_REWRITE_TAC[NUMBER_RULE `((0:num) divides n) <=> n = 0`] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `field(k:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension(subfield_generated k {},k) (I:A->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[galois_extension; ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION;
                 SEPARABLE_EXTENSION_CHAR0; RING_CHAR_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CYCLOTOMIC_CHARACTER_EPIMORPHISM THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[GALOIS_IMP_NORMAL_EXTENSION];
    MATCH_MP_TAC CYCLOTOMIC_CHARACTER_CONTINUOUS_KRULL THEN
    EXISTS_TAC `z:A` THEN ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `f:A->A`]
      CYCLOTOMIC_CHARACTER) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Inertia and Frobenius at a valuation over p not dividing n.               *)
(* ------------------------------------------------------------------------- *)

let QBAR_CYCLOTOMIC_CONGRUENCE = prove
 (`!(k:A ring) v m p n f q.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!a. ring_of_int k a IN m <=> &p divides a) /\ ~(p divides n) /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x q) IN m)
        ==> !x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k
                ==> f x = ring_pow k x q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((p:num) divides 0)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subring_generated k v) = (v:A->bool) /\
    ring_carrier(ring_of_integers k) SUBSET v`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 VALUATION_SUBRING_RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(k,k) (f:A->A)` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM);
    ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->A) x IN ring_carrier(ring_of_integers k) /\
    ring_pow k x q IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS (ASSUME
       `(f:A->A) IN group_carrier
          (galois_group(subfield_generated k {},k) I)`)) THEN
      UNDISCH_TAC `(x:A) IN ring_carrier(ring_of_integers k)` THEN SET_TAC[];
      MP_TAC(ISPECL [`ring_of_integers k:A ring`; `x:A`; `q:num`] RING_POW) THEN
      ASM_REWRITE_TAC[RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subring_generated k (v:A->bool)`; `m:A->bool`; `n:num`;
                 `(f:A->A) x`; `ring_pow k (x:A) q`]
    ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN;
               MAXIMAL_IMP_RING_IDEAL; RING_OF_NUM_SUBRING_GENERATED;
               RING_POW_SUBRING_GENERATED; RING_SUB_SUBRING_GENERATED;
               CONJUNCT2 SUBRING_GENERATED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM num_divides];
    ASM SET_TAC[];
    ASM SET_TAC[];
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_POW
      (ASSUME `ring_homomorphism(k,k) (f:A->A)`))] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ASM_SIMP_TAC[RING_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[RING_POW_MUL; RING_POW_ONE]]);;

let QBAR_CYCLOTOMIC_INERTIA = prove
 (`!(k:A ring) v m p n f.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        (!a. ring_of_int k a IN m <=> &p divides a) /\ ~(p divides n) /\
        f IN group_carrier
              (inertia_group(subfield_generated k {},k) I
                 (ring_of_integers k)
                 (m INTER ring_carrier(ring_of_integers k)))
        ==> (!x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k
                 ==> f x = x) /\
            ((?z. z IN ring_carrier k /\ ring_order k z = n)
             ==> cyclotomic_character k n f = ring_1(integer_mod_ring n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  SUBGOAL_THEN
   `f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
    !x. x IN ring_carrier(ring_of_integers k)
        ==> ring_sub k ((f:A->A) x) (ring_pow k x 1) IN m`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `f IN group_carrier
            (inertia_group(subfield_generated k {},k) I
               (ring_of_integers k)
               (m INTER ring_carrier(ring_of_integers (k:A ring))))` THEN
    MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                   `k:A ring`; `ring_of_integers k:A ring`;
                   `m INTER ring_carrier(ring_of_integers (k:A ring))`]
      (CONJUNCT1 INERTIA_GROUP)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_OF_INTEGERS_SUBRING; GALOIS_GROUP_RING_OF_INTEGERS;
                  DECOMPOSITION_GROUP_RING_OF_INTEGERS] THEN
      MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN
      MATCH_MP_TAC VALUATION_SUBRING_CONTRACTION_RING_OF_INTEGERS THEN
      EXISTS_TAC `v:A->bool` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `f:A->A`)) (concl th))) THEN
    ASM_SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n:num`;
                 `f:A->A`; `1:num`] QBAR_CYCLOTOMIC_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_POW_1]; DISCH_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((p:num) divides 0)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `f:A->A`;
                 `ring_1(integer_mod_ring n)`] CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      MP_TAC(ISPEC `unit_group(integer_mod_ring n)` GROUP_ID) THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2 UNIT_GROUP)]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INTEGER_MOD_RING; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `1:num`] RING_POW_MOD_ORDER) THEN
  ASM_SIMP_TAC[RING_POW_1] THEN DISCH_THEN(K ALL_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[]);;

let QBAR_CYCLOTOMIC_FROBENIUS = prove
 (`!(k:A ring) v m p n z f.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        prime p /\ (!a. ring_of_int k a IN m <=> &p divides a) /\
        ~(p divides n) /\ z IN ring_carrier k /\ ring_order k z = n /\
        f IN group_carrier(galois_group(subfield_generated k {},k) I) /\
        (!x. x IN ring_carrier(ring_of_integers k)
             ==> ring_sub k (f x) (ring_pow k x p) IN m)
        ==> (!x. x IN ring_carrier k /\ ring_pow k x n = ring_1 k
                 ==> f x = ring_pow k x p) /\
            cyclotomic_character k n f = &p rem &n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `m:A->bool`; `p:num`; `n:num`;
                 `f:A->A`; `p:num`] QBAR_CYCLOTOMIC_CONGRUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `~((p:num) divides 0)` THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `z:A`; `f:A->A`; `&p rem &n:int`]
    CYCLOTOMIC_CHARACTER_UNIQUE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM);
      ASM_SIMP_TAC[UNIT_GROUP_INTEGER_MOD_RING; INT_OF_NUM_REM] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN EXISTS_TAC `p MOD n` THEN
      ASM_SIMP_TAC[MOD_LT_EQ; COPRIME_LMOD; PRIME_COPRIME_EQ]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_REM; NUM_OF_INT_OF_NUM] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`; `p:num`] RING_POW_MOD_ORDER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `z:A`] RING_POW_RING_ORDER) THEN
  ASM_REWRITE_TAC[]);;
