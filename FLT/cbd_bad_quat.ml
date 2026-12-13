(* ========================================================================= *)
(* cbd_bad_quat.ml -- the quaternion algebra of a non-norm in degree 2, and  *)
(* the centralizer of an elliptic element of GL2 of a local field (the       *)
(* matching functions at the non-split bad places of GL2;                    *)
(* Langlands-Tunnell).                                                       *)
(*                                                                           *)
(* Setting: local_cyclic_pair (rk,fk) (rl,fl) j s 2; z a unit of rk;         *)
(* beta(z) = [[0,1],[j z,0]]. Its twisted centralizer is the unit group of   *)
(* the quaternion algebra D_z = {[[a,b],[j(z) s(b),s(a)]] : a, b in rl},     *)
(* with determinant a s(a) - j(z) b s(b).                                    *)
(*                                                                           *)
(*   GL2_ELLIPTIC_CENTRALIZER_COMPACT   c in GL2(rk) with non-square         *)
(*       discriminant: the elements of its centralizer with |det| = 1 or     *)
(*       |det| = |t| (t a uniformizer) form a compact set, open in the       *)
(*       centralizer, and every element of the centralizer is a scalar       *)
(*       times one of them. (The centralizer is {u + v c}; the determinant   *)
(*       is an anisotropic binary form, bounded below on the unit sphere     *)
(*       by compactness.)                                                    *)
(*   QUATERNION_TWISTED_CENTRALIZER   beta(z) in GL2(rl), N(beta(z)) = z,    *)
(*       and the twisted centralizer of beta(z) is D_z meet GL2(rl).         *)
(*   QUATERNION_TWISTED_CENTRALIZER_ELLIPTIC   z not a norm: trace and       *)
(*       determinant of an element lie in j(rk), and it is a scalar of       *)
(*       a unit of rk or its discriminant is no square in rk. (The norm form *)
(*       is anisotropic when z is not a norm: Hilbert 90 is not needed,      *)
(*       only the product formula j(Nm x) = x s(x).)                         *)
(*   QUATERNION_TWISTED_CENTRALIZER_COMPACT   the same three statements as   *)
(*       for the elliptic centralizer, with scalars j(a), a a unit of rk.    *)
(*   QUATERNION_TWISTED_CENTRALIZER_CONJUGATE   elements with equal trace    *)
(*       and determinant are conjugate in the group (u = y + x - trace x     *)
(*       intertwines; if it is 0, an element anticommuting with the          *)
(*       traceless part of x does).                                          *)
(*   QUATERNION_TWISTED_CENTRALIZER_EMBED   every c in GL2(rk) with          *)
(*       non-square discriminant has its trace and determinant taken by an   *)
(*       element of the group. (With rl = rk(th), th^2 = j D0: solve         *)
(*       disc(c) = D0 a^2 + z Nm(b); by the product of the norm groups of    *)
(*       two different quadratic extensions, which comes from the local      *)
(*       norm index LOCAL_NORM_INDEX of ANT/local_reciprocity.ml applied     *)
(*       to quadratic_ring rk (0,d) of Elliptic/algebra.ml.)                 *)
(*                                                                           *)
(* The theorems of cbd_bad_localpair.ml and the lemmas of                    *)
(* cbd_bad_normclass.ml are used. The general lemmas form the first section. *)
(* No new definitions.                                                       *)
(* ========================================================================= *)

let cbd_bad_quat_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_normclass.ml";;
type_invention_error := false;;
needs "ANT/local_reciprocity.ml";;
type_invention_error := false;;
needs "Elliptic/algebra.ml";;
type_invention_error := true;;
let cbd_bad_quat_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* The sphere of radius r > 0 of a nonarchimedean absolute value is open     *)
(* and closed.                                                               *)
let CBDALG_CLOPEN_IN_NONARCHIMEDEAN_SPHERE = prove
 (`!(k:A ring) (f:A->real) r.
        field k /\ nonarchimedean_absolute_value k f /\ &0 < r
        ==> open_in (mtopology(absolute_value_metric k f))
                    {x | x IN ring_carrier k /\ f x = r} /\
            closed_in (mtopology(absolute_value_metric k f))
                      {x | x IN ring_carrier k /\ f x = r}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `{x:A | x IN ring_carrier k /\ f x = r} =
    mcball (absolute_value_metric k f) (ring_0 k,r) DIFF
    mball (absolute_value_metric k f) (ring_0 k,r)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `r:real`]
      MCBALL_ABSOLUTE_VALUE_METRIC_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `r:real`]
      MBALL_ABSOLUTE_VALUE_METRIC_0) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_DIFF THEN
      ASM_SIMP_TAC[OPEN_IN_NONARCHIMEDEAN_MCBALL;
                   CLOSED_IN_NONARCHIMEDEAN_MBALL];
      MATCH_MP_TAC CLOSED_IN_DIFF THEN
      REWRITE_TAC[CLOSED_IN_MCBALL; OPEN_IN_MBALL]]]);;

(* ------------------------------------------------------------------------- *)
(* A normal subgroup of index 2.                                             *)
(* ------------------------------------------------------------------------- *)

let CBDALG_QUOTIENT_GROUP_SIZE_2 = prove
 (`!(G:A group) n.
        n normal_subgroup_of G /\
        group_carrier(quotient_group G n) HAS_SIZE 2
        ==> (?x. x IN group_carrier G /\ ~(x IN n)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G /\
                   ~(x IN n) /\ ~(y IN n)
                   ==> group_mul G x y IN n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [normal_subgroup_of]) THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G
          ==> right_coset G n x IN group_carrier(quotient_group G n) /\
              (right_coset G n x = n <=> x IN n)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RIGHT_COSET_EQ_SUBGROUP] THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(n:A->bool) IN group_carrier(quotient_group G n)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `quotient_group G (n:A->bool)` GROUP_ID) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONV_RULE HAS_SIZE_CONV o
    check (fun th -> can (term_match [] `(s:(A->bool)->bool) HAS_SIZE 2`)
                         (concl th))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A->bool`; `b:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "car")) THEN
  SUBGOAL_THEN
   `!c:A->bool. c IN group_carrier(quotient_group G n) /\ ~(c = n)
                ==> group_mul (quotient_group G n) c c = n`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (quotient_group G n) c c IN
      group_carrier(quotient_group G (n:A->bool)) /\
      ~(group_mul (quotient_group G n) c c = c)`
    MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL] THEN
      MP_TAC(ISPECL [`quotient_group G (n:A->bool)`; `c:A->bool`]
       (GROUP_RULE
         `!G x:A. group_mul G x x = x <=> x = group_id G`)) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID];
      ALL_TAC] THEN
    UNDISCH_TAC `(c:A->bool) IN group_carrier(quotient_group G n)` THEN
    UNDISCH_TAC `(n:A->bool) IN group_carrier(quotient_group G n)` THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `?c:A->bool. c IN group_carrier(quotient_group G n) /\ ~(c = n)`
    MP_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A->bool` MP_TAC) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP (CONJUNCT1 QUOTIENT_GROUP) th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    EXISTS_TAC `x:A` THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `right_coset G n (group_mul G x y:A) = n` MP_TAC THENL
     [ALL_TAC; ASM_SIMP_TAC[GROUP_MUL]] THEN
    ASM_SIMP_TAC[GSYM QUOTIENT_GROUP_MUL] THEN
    SUBGOAL_THEN `right_coset G n (y:A) = right_coset G n x`
    SUBST1_TAC THENL
     [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN
     `right_coset G n (x:A) IN {a:A->bool,b} /\
      right_coset G n (y:A) IN {a,b} /\ (n:A->bool) IN {a,b} /\
      ~(right_coset G n x = n) /\ ~(right_coset G n y = n)`
    MP_TAC THENL
     [USE_THEN "car" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The quadratic extension k(sqrt d) of a field of characteristic 0 as       *)
(* quadratic_ring k (0,d) (Elliptic/algebra.ml): a Galois extension of       *)
(* degree 2 with abelian group, whose norm group is the set of nonzero       *)
(* values of x^2 - d y^2.                                                    *)
(* ------------------------------------------------------------------------- *)

let CBDALG_FIELD_QUADRATIC_RING_NONSQUARE = prove
 (`!(k:A ring) d.
        field k /\ d IN ring_carrier k /\
        ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = d)
        ==> field(quadratic_ring k (ring_0 k,d))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FIELD_QUADRATIC_RING_ROOTFREE THEN
  ASM_REWRITE_TAC[RING_0] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_POW] THEN
  ASM_MESON_TAC[]);;

let CBDALG_QUADRATIC_RING_GALOIS = prove
 (`!(k:A ring) d.
        field k /\ ring_char k = 0 /\ d IN ring_carrier k /\
        ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = d)
        ==> finite_extension (k,quadratic_ring k (ring_0 k,d))
                             (\x. x,ring_0 k) /\
            galois_extension (k,quadratic_ring k (ring_0 k,d))
                             (\x. x,ring_0 k) /\
            extension_degree (k,quadratic_ring k (ring_0 k,d))
                             (\x. x,ring_0 k) = 2 /\
            abelian_group
             (galois_group (k,quadratic_ring k (ring_0 k,d))
                           (\x. x,ring_0 k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] CBDALG_FIELD_QUADRATIC_RING_NONSQUARE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`]
    RING_MONOMORPHISM_QUADRATIC_RING) THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`]
    QUADRATIC_RING_FREE_BASIS) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  ABBREV_TAC `q = quadratic_ring (k:A ring) (ring_0 k,d)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `field_extension (k,q) (\x:A. x,ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `finite_extension (k,q) (\x:A. x,ring_0 k)` ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_IMP_FINITE_EXTENSION THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree (k,q) (\x:A. x,ring_0 k) = 2`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `\i. if i = 0 then (ring_1 k:A,ring_0 k:A)
                    else (ring_0 k,ring_1 k)` THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `separable_extension (k,q) (\x:A. x,ring_0 k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SEPARABLE_EXTENSION_CHAR0 THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:A. x,ring_0 (k:A ring)`; `k:A ring`; `q:(A#A)ring`]
    QUADRATIC_IMP_GALOIS_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC GROUP_PRIME_ORDER_ABELIAN THEN EXISTS_TAC `2` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN ASM_REWRITE_TAC[PRIME_2]);;

let CBDALG_FIELD_NORM_FORM_ZERO = prove
 (`!f d x y:A.
        field f /\ d IN ring_carrier f /\ x IN ring_carrier f /\
        y IN ring_carrier f /\
        ring_sub f (ring_pow f x 2) (ring_mul f d (ring_pow f y 2)) =
        ring_0 f /\
        ~(y = ring_0 f)
        ==> ring_pow f (ring_mul f x (ring_inv f y)) 2 = d`,
  FIELD_TAC);;

let CBDALG_FIELD_NORM_FORM_SWAP = prove
 (`!f c d x y:A.
        field f /\ c IN ring_carrier f /\ d IN ring_carrier f /\
        x IN ring_carrier f /\ y IN ring_carrier f /\
        ~(y = ring_0 f) /\
        c = ring_sub f (ring_pow f x 2) (ring_mul f d (ring_pow f y 2))
        ==> d = ring_sub f (ring_pow f (ring_mul f x (ring_inv f y)) 2)
                           (ring_mul f c (ring_pow f (ring_inv f y) 2))`,
  FIELD_TAC);;

let CBDALG_RING_NORM_FORM_CLAUSES = prove
 (`!(r:A ring) d.
        d IN ring_carrier r
        ==> (!x y. x IN ring_carrier r /\ y IN ring_carrier r
                   ==> ring_sub r
                         (ring_sub r (ring_pow r x 2)
                            (ring_mul r (ring_0 r) (ring_mul r x y)))
                         (ring_mul r d (ring_pow r y 2)) =
                       ring_sub r (ring_pow r x 2)
                                  (ring_mul r d (ring_pow r y 2))) /\
            (!x. x IN ring_carrier r
                 ==> ring_sub r (ring_pow r x 2)
                                (ring_mul r d (ring_pow r (ring_0 r) 2)) =
                     ring_pow r x 2) /\
            ring_sub r (ring_pow r (ring_0 r) 2)
                       (ring_mul r d (ring_pow r (ring_0 r) 2)) =
            ring_0 r`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CBDALG_QUADRATIC_RING_NORM_GROUP = prove
 (`!(k:A ring) d.
        field k /\ d IN ring_carrier k /\
        ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = d)
        ==> norm_group (k,quadratic_ring k (ring_0 k,d)) (\x. x,ring_0 k) =
            {c | ~(c = ring_0 k) /\
                 ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                       c = ring_sub k (ring_pow k x 2)
                                      (ring_mul k d (ring_pow k y 2))}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] CBDALG_FIELD_QUADRATIC_RING_NONSQUARE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`] QUADRATIC_RING_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k
            ==> algebra_norm (k,quadratic_ring k (ring_0 k,d))
                             (\x. x,ring_0 k) (x,y) =
                ring_sub k (ring_pow k x 2) (ring_mul k d (ring_pow k y 2))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `d:A`; `(x:A,y:A)`]
      QUADRATIC_NORM_ALGEBRA_NORM) THEN
    ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[quadratic_norm] THEN
    ASM_SIMP_TAC[CBDALG_RING_NORM_FORM_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[norm_group; EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `c:A` THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `c:A = algebra_norm (k,quadratic_ring k (ring_0 k,d))
                         (\x. x,ring_0 k) (x,y)` THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      ASM_CASES_TAC `y:A = ring_0 k` THENL
       [UNDISCH_TAC
         `ring_sub k (ring_pow k x 2) (ring_mul k d (ring_pow k y 2)):A =
          ring_0 k` THEN
        ASM_SIMP_TAC[CBDALG_RING_NORM_FORM_CLAUSES; FIELD_POW_EQ_0] THEN
        ASM_MESON_TAC[];
        MP_TAC(ISPECL [`k:A ring`; `d:A`; `x:A`; `y:A`]
          CBDALG_FIELD_NORM_FORM_ZERO) THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[RING_MUL; RING_INV]];
      MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:A` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
    UNDISCH_TAC
     `~(ring_sub k (ring_pow k (ring_0 k) 2)
          (ring_mul k d (ring_pow k (ring_0 k) 2)):A = ring_0 k)` THEN
    ASM_SIMP_TAC[CBDALG_RING_NORM_FORM_CLAUSES; RING_0]]);;

(* ------------------------------------------------------------------------- *)
(* The local norm index for quadratic extensions in elementary form, and     *)
(* the product of the norm groups of two different quadratic extensions.     *)
(* ------------------------------------------------------------------------- *)

let CBDALG_LOCAL_QUADRATIC_NORM_INDEX = prove
 (`!(k:A ring) d.
        local_field k /\ ring_char k = 0 /\ d IN ring_carrier k /\
        ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = d)
        ==> norm_group (k,quadratic_ring k (ring_0 k,d)) (\x. x,ring_0 k)
            subgroup_of unit_group k /\
            group_carrier
             (quotient_group (unit_group k)
               (norm_group (k,quadratic_ring k (ring_0 k,d))
                           (\x. x,ring_0 k))) HAS_SIZE 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:A`] CBDALG_QUADRATIC_RING_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NORM_GROUP_SUBGROUP] THEN
  MP_TAC(ISPECL [`k:A ring`; `quadratic_ring k (ring_0 k:A,d)`;
                 `\x:A. x,ring_0 (k:A ring)`] LOCAL_NORM_INDEX) THEN
  ASM_REWRITE_TAC[]);;

(* The labelled assumption lab: !x. P x ==> Q x, at the assumption tm =     *)
(* P a: gives Q a to ttac. (MP_TAC(SPEC a th) THEN ASM_REWRITE_TAC[] would   *)
(* rewrite the instance to T with the assumption itself.)                    *)
let CBDALG_INST_THEN (lab:string) (tm:term) (ttac:thm_tactic) : tactic =
  USE_THEN lab (fun th ->
    FIRST_ASSUM(fun a ->
      if aconv (concl a) tm then ttac(MATCH_MP th a)
      else failwith "CBDALG_INST_THEN"));;

let CBDALG_LOCAL_QUADRATIC_NORM_GROUPS_PRODUCT = prove
 (`!(k:A ring) d0 d1.
        local_field k /\ ring_char k = 0 /\
        d0 IN ring_carrier k /\ d1 IN ring_carrier k /\
        ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = d0) /\
        ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = d1) /\
        ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = ring_mul k d0 d1)
        ==> !c. ring_unit k c
                ==> ?a b. a IN norm_group
                                (k,quadratic_ring k (ring_0 k,d0))
                                (\x. x,ring_0 k) /\
                          b IN norm_group
                                (k,quadratic_ring k (ring_0 k,d1))
                                (\x. x,ring_0 k) /\
                          c = ring_mul k a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_FIELD_IMP_FIELD) THEN
  ABBREV_TAC
   `ng = \d:A. norm_group (k,quadratic_ring k (ring_0 k,d))
                          (\x. x,ring_0 k)` THEN
  SUBGOAL_THEN
   `norm_group (k,quadratic_ring k (ring_0 k:A,d0)) (\x. x,ring_0 k) =
    ng d0 /\
    norm_group (k,quadratic_ring k (ring_0 k:A,d1)) (\x. x,ring_0 k) =
    ng d1`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "ng" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `nsq = \d:A. d IN ring_carrier k /\
                ~(?e. e IN ring_carrier k /\ ring_pow k e 2 = d)` THEN
  SUBGOAL_THEN
   `(nsq:A->bool) d0 /\ nsq d1 /\ nsq(ring_mul k d0 d1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "nsq" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:A. nsq d ==> d IN ring_carrier k /\ ring_unit k d`
  (LABEL_TAC "nsq") THENL
   [X_GEN_TAC `d:A` THEN EXPAND_TAC "nsq" THEN STRIP_TAC THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN EXISTS_TAC `ring_0 k:A` THEN
    ASM_SIMP_TAC[RING_0; FIELD_POW_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  (* The facts about the norm group of a non-square.                         *)
  SUBGOAL_THEN
   `!d:A. nsq d
          ==> ((!x. x IN ng d ==> ring_unit k x) /\
               ring_1 k IN ng d /\
               (!x. x IN ng d ==> ring_inv k x IN ng d) /\
               (!x y. x IN ng d /\ y IN ng d ==> ring_mul k x y IN ng d) /\
               (?x. ring_unit k x /\ ~(x IN ng d)) /\
               (!x y. ring_unit k x /\ ring_unit k y /\
                      ~(x IN ng d) /\ ~(y IN ng d)
                      ==> ring_mul k x y IN ng d)) /\
              (!c. c IN ng d <=>
                   ~(c = ring_0 k) /\
                   ?x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                         c = ring_sub k (ring_pow k x 2)
                                        (ring_mul k d (ring_pow k y 2)))`
  (LABEL_TAC "ng") THENL
   [X_GEN_TAC `d:A` THEN EXPAND_TAC "nsq" THEN EXPAND_TAC "ng" THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `d:A`]
        CBDALG_LOCAL_QUADRATIC_NORM_INDEX) THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC
       `n = norm_group (k,quadratic_ring k (ring_0 k:A,d))
                       (\x. x,ring_0 k)` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`unit_group (k:A ring)`; `n:A->bool`]
        CBDALG_QUOTIENT_GROUP_SIZE_2) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP] THEN
      UNDISCH_TAC `(n:A->bool) subgroup_of unit_group k` THEN
      REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
      STRIP_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`k:A ring`; `d:A`]
        CBDALG_QUADRATIC_RING_NORM_GROUP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  (* Squares are norms; the symmetry of the norm residue relation.           *)
  SUBGOAL_THEN
   `!(d:A) (e:A). nsq d /\ ring_unit k e
                  ==> ring_pow k e 2 IN (ng:A->A->bool) d`
  (LABEL_TAC "sq") THENL
   [REPEAT STRIP_TAC THEN
    CBDALG_INST_THEN "ng" `(nsq:A->bool) d`
     (fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    CBDALG_INST_THEN "nsq" `(nsq:A->bool) d` STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k /\ ~(e = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_unit k (e:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_POW_EQ_0] THEN
    MAP_EVERY EXISTS_TAC [`e:A`; `ring_0 k:A`] THEN
    ASM_SIMP_TAC[RING_0; CBDALG_RING_NORM_FORM_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:A) (c:A). nsq a /\ nsq c /\ c IN (ng:A->A->bool) a
                  ==> a IN ng c`
  (LABEL_TAC "swap") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    CBDALG_INST_THEN "nsq" `(nsq:A->bool) a` STRIP_ASSUME_TAC THEN
    CBDALG_INST_THEN "nsq" `(nsq:A->bool) c` STRIP_ASSUME_TAC THEN
    SUBGOAL_THEN `~(a:A = ring_0 k)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `a:A`] FIELD_UNIT) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CBDALG_INST_THEN "ng" `(nsq:A->bool) a`
     (MP_TAC o SPEC `c:A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "ceq" o SYM)))))) THEN
    CBDALG_INST_THEN "ng" `(nsq:A->bool) c`
     (fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(y:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(nsq:A->bool) c` THEN EXPAND_TAC "nsq" THEN
      REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[] THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "ceq" (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[CBDALG_RING_NORM_FORM_CLAUSES];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul k x (ring_inv k y):A`; `ring_inv k y:A`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MATCH_MP_TAC CBDALG_FIELD_NORM_FORM_SWAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The two norm groups are different.                                      *)
  SUBGOAL_THEN
   `?g:A. ring_unit k g /\
          ~(g IN (ng:A->A->bool) d0 <=> g IN ng (d1:A))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "same" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    CBDALG_INST_THEN "ng" `(nsq:A->bool) (ring_mul k d0 d1)`
     (MP_TAC o el 4 o CONJUNCTS o CONJUNCT1) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `c:A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `?e:A. e IN ring_carrier k /\ ring_pow k e 2 = c` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
      UNDISCH_THEN `ring_pow k (e:A) 2 = c` (SUBST_ALL_TAC o SYM) THEN
      USE_THEN "sq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_unit k (ring_pow k (e:A) 2)` THEN
      ASM_SIMP_TAC[FIELD_UNIT; FIELD_POW_EQ_0; RING_POW; ARITH_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(nsq:A->bool) c` ASSUME_TAC THENL
     [EXPAND_TAC "nsq" THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "swap" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CBDALG_INST_THEN "nsq" `(nsq:A->bool) d0` STRIP_ASSUME_TAC THEN
    CBDALG_INST_THEN "nsq" `(nsq:A->bool) d1` STRIP_ASSUME_TAC THEN
    CBDALG_INST_THEN "ng" `(nsq:A->bool) c` (fun th ->
      LABEL_TAC "cmul" (el 3 (CONJUNCTS(CONJUNCT1 th))) THEN
      LABEL_TAC "cnon" (el 5 (CONJUNCTS(CONJUNCT1 th)))) THEN
    CBDALG_INST_THEN "same" `ring_unit k (c:A)` MP_TAC THEN
    ASM_CASES_TAC `(c:A) IN ng(d0:A)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THENL
     [USE_THEN "cmul" MATCH_MP_TAC THEN CONJ_TAC THEN
      USE_THEN "swap" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "cnon" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN DISCH_TAC THENL
       [UNDISCH_TAC `~((c:A) IN ng(d0:A))`;
        UNDISCH_TAC `~((c:A) IN ng(d1:A))`] THEN
      REWRITE_TAC[] THEN
      USE_THEN "swap" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* Two different subgroups of index 2 generate the group.                  *)
  X_GEN_TAC `c:A` THEN DISCH_TAC THEN
  CBDALG_INST_THEN "ng" `(nsq:A->bool) d0` (fun th ->
    LABEL_TAC "one0" (el 1 (CONJUNCTS(CONJUNCT1 th))) THEN
    LABEL_TAC "inv0" (el 2 (CONJUNCTS(CONJUNCT1 th))) THEN
    LABEL_TAC "non0" (el 5 (CONJUNCTS(CONJUNCT1 th)))) THEN
  CBDALG_INST_THEN "ng" `(nsq:A->bool) d1` (fun th ->
    LABEL_TAC "one1" (el 1 (CONJUNCTS(CONJUNCT1 th))) THEN
    LABEL_TAC "inv1" (el 2 (CONJUNCTS(CONJUNCT1 th))) THEN
    LABEL_TAC "non1" (el 5 (CONJUNCTS(CONJUNCT1 th)))) THEN
  SUBGOAL_THEN `ring_unit k (ring_inv k g:A) /\
                (c:A) IN ring_carrier k /\ (g:A) IN ring_carrier k /\
                ~(g = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_INV] THEN
    UNDISCH_TAC `ring_unit k (g:A)` THEN UNDISCH_TAC `ring_unit k (c:A)` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `g:A`] (prove
   (`!f c g:A.
        field f /\ c IN ring_carrier f /\ g IN ring_carrier f /\
        ~(g = ring_0 f)
        ==> c = ring_mul f (ring_mul f c (ring_inv f g)) g /\
            c = ring_mul f g (ring_mul f c (ring_inv f g)) /\
            c = ring_mul f c (ring_1 f) /\ c = ring_mul f (ring_1 f) c /\
            ring_inv f (ring_inv f g) = g`,
    FIELD_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,i) -> LABEL_TAC l (el i (CONJUNCTS th)))
     ["e1",0; "e2",1; "e3",2; "e4",3; "e5",4]) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o MATCH_MP (TAUT
   `~(p <=> q) ==> p /\ ~q \/ ~p /\ q`)) THENL
   [ASM_CASES_TAC `(c:A) IN ng(d1:A)` THENL
     [MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `c:A`] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "e4" ACCEPT_TAC;
      MAP_EVERY EXISTS_TAC [`g:A`; `ring_mul k c (ring_inv k g):A`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        USE_THEN "non1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "inv1" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
        USE_THEN "e5" SUBST1_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "e2" ACCEPT_TAC]];
    ASM_CASES_TAC `(c:A) IN ng(d0:A)` THENL
     [MAP_EVERY EXISTS_TAC [`c:A`; `ring_1 k:A`] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "e3" ACCEPT_TAC;
      MAP_EVERY EXISTS_TAC [`ring_mul k c (ring_inv k g):A`; `g:A`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "non0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "inv0" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
        USE_THEN "e5" SUBST1_TAC THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        USE_THEN "e1" ACCEPT_TAC]]]);;

(* ========================================================================= *)
(* The elliptic centralizer and the quaternion algebra.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Balls and lower bounds in a local field with an absolute value (these     *)
(* rest on the statements of cbd_bad_localpair.ml).                          *)
(* ------------------------------------------------------------------------- *)

(* Every closed ball of a local field is compact.                            *)
let CBDALG_LOCAL_FIELD_COMPACT_BALL = prove
 (`!(k:A ring) (f:A->real) r.
        local_field_absolute_value k f
        ==> compact_in (mtopology(absolute_value_metric k f))
                       {x | x IN ring_carrier k /\ f x <= r}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPEC `k:A ring` LOCAL_UNIFORMIZER_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `t:A`) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MATCH_MP_TAC LOCAL_UNIFORMIZER_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`inv((f:A->real) t)`; `r:real`] REAL_ARCH_POW) THEN
  ASM_SIMP_TAC[REAL_INV_1_LT] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  ABBREV_TAC `c:A = ring_pow k (ring_inv k t) m` THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier k /\ &0 < (f:A->real) c /\ r < f c`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[RING_POW; RING_INV; ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_INV;
                 FIELD_NONTRIVIAL; REAL_POW_LT; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&0 < (f:A->real) (ring_0 k)` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC CLOSED_COMPACT_IN THEN
  EXISTS_TAC
   `IMAGE (\x:A. ring_mul k c x)
          (mcball (absolute_value_metric k f) (ring_0 k,&1))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `mtopology(absolute_value_metric k (f:A->real))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST] THEN
    FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring]) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `&1`]
      MCBALL_ABSOLUTE_VALUE_METRIC_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    EXISTS_TAC `ring_mul k (ring_inv k c) x:A` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_INV] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `c:A`; `x:A`] (prove
       (`!f c x:A.
            field f /\ c IN ring_carrier f /\ x IN ring_carrier f /\
            ~(c = ring_0 f)
            ==> x = ring_mul f c (ring_mul f (ring_inv f c) x)`,
        FIELD_TAC))) THEN
      ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `inv((f:A->real) c) * f c` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_LE_REFL]]];
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `r:real`]
      MCBALL_ABSOLUTE_VALUE_METRIC_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CLOSED_IN_MCBALL]]);;

(* A continuous function without zeros on the unit ball is bounded below     *)
(* there in absolute value.                                                  *)
let CBDALG_LOCAL_FIELD_LOWER_BOUND_UNIT_BALL = prove
 (`!(k:A ring) (f:A->real) (g:A->A).
        local_field_absolute_value k f /\
        continuous_map (mtopology(absolute_value_metric k f),
                        mtopology(absolute_value_metric k f)) g /\
        (!x. x IN ring_carrier k /\ f x <= &1 ==> ~(g x = ring_0 k))
        ==> ?c. &0 < c /\
                !x. x IN ring_carrier k /\ f x <= &1 ==> c <= f(g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `&1`]
    MCBALL_ABSOLUTE_VALUE_METRIC_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o GSYM o
    REWRITE_RULE[EXTENSION; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL
   [`mtopology(absolute_value_metric k (f:A->real))`;
    `\x:A. (f:A->real) (g x)`;
    `mcball (absolute_value_metric k (f:A->real)) (ring_0 k,&1)`]
   CONTINUOUS_MAP_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `ring_0 k:A` THEN
      ASM_SIMP_TAC[RING_0; ABSOLUTE_VALUE_0; REAL_POS];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      SUBGOAL_THEN `(\x:A. (f:A->real) (g x)) = f o g` SUBST1_TAC THENL
       [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `mtopology(absolute_value_metric k (f:A->real))` THEN
      ASM_SIMP_TAC[CONTINUOUS_MAP_ABSOLUTE_VALUE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(f:A->real) (g(x0:A))` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
  ASM_SIMP_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE o
    check (fun th -> is_comb(concl th) && rand(concl th) = `g:A->A`)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_ring]) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Squares of the base field scale an element into the window                *)
(* where |x| = 1 or |x| = |t|, t a uniformizer.                              *)
let CBDALG_LOCAL_FIELD_SQUARE_WINDOW = prove
 (`!(k:A ring) (f:A->real) t b.
        local_field_absolute_value k f /\ local_uniformizer k t /\
        b IN ring_carrier k /\ ~(b = ring_0 k)
        ==> ?a. ring_unit k a /\
                (f(ring_mul k (ring_pow k (ring_inv k a) 2) b) = &1 \/
                 f(ring_mul k (ring_pow k (ring_inv k a) 2) b) = f t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `ring_unit k (t:A)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOCAL_UNIFORMIZER_UNIT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`local_valuation k (b:A)`; `&2:int`] INT_DIVISION) THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_NUM] THEN
  ABBREV_TAC `m:int = local_valuation k (b:A) div &2` THEN
  ABBREV_TAC `e:int = local_valuation k (b:A) rem &2` THEN
  STRIP_TAC THEN
  ABBREV_TAC `a:A = group_zpow (unit_group k) t m` THEN
  SUBGOAL_THEN `ring_unit k (a:A)` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    MP_TAC(ISPECL [`unit_group (k:A ring)`; `t:A`; `m:int`] GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ~(a = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (a:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier k /\ ~(t = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (t:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:A->real) a = f t zpow m` ASSUME_TAC THENL
   [USE_THEN "val" (MP_TAC o SPEC `a:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`; `m:int`] LOCAL_VALUATION_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `t:A`] LOCAL_UNIFORMIZER_VALUATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[INT_MUL_RID];
    ALL_TAC] THEN
  (* The general fact "val" would loop as a rewrite (at f t): it is removed
     and only its instance at b is kept.                                     *)
  REMOVE_THEN "val" (MP_TAC o SPEC `b:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_INV;
               FIELD_NONTRIVIAL; RING_POW; RING_INV] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `local_valuation k (b:A)`)) THEN
  SUBGOAL_THEN `~((f:A->real) t = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `m * &2 + e:int = (m + m) + e`] THEN
  ASM_SIMP_TAC[REAL_ZPOW_ADD] THEN
  SUBGOAL_THEN `~((f:A->real) t zpow m = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ZPOW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `inv((f:A->real) t zpow m) pow 2 *
    ((f t zpow m * f t zpow m) * f t zpow e) = f t zpow e`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `e:int = &0 \/ e = &1` STRIP_ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[REAL_ZPOW_0];
    ASM_REWRITE_TAC[REAL_ZPOW_1]]);;

(* ------------------------------------------------------------------------- *)
(* Compact subsets of GL_2 of a local field: a closed set with bounded       *)
(* entries and determinant bounded away from 0 is compact.                   *)
(* ------------------------------------------------------------------------- *)

let CBDALG_REAL_INV_MUL_LE = prove
 (`!e d y b. &0 < e /\ e <= d /\ &0 <= y /\ y <= b
             ==> inv d * y <= inv e * b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]);;

let CBDALG_GL2_COMPACT_IN_BOUNDED_CLOSED = prove
 (`!(k:A ring) (f:A->real) (u:A^2^2->bool) b e.
        local_field_absolute_value k f /\
        closed_in (general_linear_topology k
                    (mtopology(absolute_value_metric k f))) u /\
        &0 < e /\
        (!x. x IN u
             ==> f(x$1$1) <= b /\ f(x$1$2) <= b /\
                 f(x$2$1) <= b /\ f(x$2$2) <= b /\
                 e <= f(ring_matrix_det k x))
        ==> compact_in (general_linear_topology k
                         (mtopology(absolute_value_metric k f))) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC `bb = abs b + inv e * abs b` THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `bb:real`]
    CBDALG_LOCAL_FIELD_COMPACT_BALL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `mtopology(absolute_value_metric k (f:A->real))`;
    `{x:A | x IN ring_carrier k /\ f x <= bb}`]
   (INST_TYPE [`:2`,`:N`] COMPACT_IN_GENERAL_LINEAR_ENTRIES_IN)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[CLOSED_COMPACT_IN]
   `!top (c:A^2^2->bool) k.
        c SUBSET k /\ closed_in top c
        ==> compact_in top k ==> compact_in top c`) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(x:A^2^2) IN group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP CLOSED_IN_SUBSET o
      check (fun th -> is_comb(concl th) &&
                       rand(concl th) = `u:A^2^2->bool`)) THEN
    REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY; SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A^2^2`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(x:A^2^2) IN group_carrier(general_linear_group k)` THEN
  SUBST1_TAC(ISPEC `x:A^2^2` RING_MAT2_EXPAND) THEN
  SPEC_TAC(`(x:A^2^2)$2$2`,`d:A`) THEN SPEC_TAC(`(x:A^2^2)$2$1`,`c:A`) THEN
  SPEC_TAC(`(x:A^2^2)$1$2`,`q:A`) THEN SPEC_TAC(`(x:A^2^2)$1$1`,`p:A`) THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_MATRIX_INV_MAT2] THEN
  ABBREV_TAC
   `dt:A = ring_sub k (ring_mul k p d) (ring_mul k q c)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(dt:A) IN ring_carrier k` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; RING_MAT2_COMPONENT;
              IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV; RING_NEG; ABSOLUTE_VALUE_MUL;
               ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_NEG] THEN
  SUBGOAL_THEN
   `&0 <= (f:A->real) p /\ &0 <= f q /\ &0 <= f c /\ &0 <= f d`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. &0 <= y /\ y <= b
        ==> y <= bb /\ inv((f:A->real) dt) * y <= bb`
  (fun th -> ASM_SIMP_TAC[th]) THEN
  X_GEN_TAC `y:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:real`; `(f:A->real) dt`; `y:real`; `abs b`]
    CBDALG_REAL_INV_MUL_LE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv e * abs b` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_ABS_POS];
    EXPAND_TAC "bb" THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The window (|det| = 1 or |det| = p) of a closed set h of GL_2 with        *)
(* bounded entries there is compact, and it is open in h.                    *)
(* ------------------------------------------------------------------------- *)

let CBDALG_GL2_WINDOW_COMPACT_OPEN = prove
 (`!(k:A ring) (f:A->real) (h:A^2^2->bool) p b.
        local_field_absolute_value k f /\
        closed_in (general_linear_topology k
                    (mtopology(absolute_value_metric k f))) h /\
        &0 < p /\
        (!x. x IN h /\
             (f(ring_matrix_det k x) = &1 \/ f(ring_matrix_det k x) = p)
             ==> f(x$1$1) <= b /\ f(x$1$2) <= b /\
                 f(x$2$1) <= b /\ f(x$2$2) <= b)
        ==> compact_in (general_linear_topology k
                         (mtopology(absolute_value_metric k f)))
              {x | x IN h /\
                   (f(ring_matrix_det k x) = &1 \/
                    f(ring_matrix_det k x) = p)} /\
            open_in (subtopology (general_linear_topology k
                         (mtopology(absolute_value_metric k f))) h)
              {x | x IN h /\
                   (f(ring_matrix_det k x) = &1 \/
                    f(ring_matrix_det k x) = p)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ABBREV_TAC
   `sp = {y:A | y IN ring_carrier k /\ f y = &1} UNION
         {y | y IN ring_carrier k /\ f y = p}` THEN
  SUBGOAL_THEN
   `open_in (mtopology(absolute_value_metric k (f:A->real))) sp /\
    closed_in (mtopology(absolute_value_metric k (f:A->real))) sp`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "sp" THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_IN_UNION; MATCH_MP_TAC CLOSED_IN_UNION] THEN
    ASM_SIMP_TAC[CBDALG_CLOPEN_IN_NONARCHIMEDEAN_SPHERE; REAL_LT_01];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology k (mtopology(absolute_value_metric k f)),
      mtopology(absolute_value_metric k f))
     (ring_matrix_det k:A^2^2->A)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`;
                   `mtopology(absolute_value_metric k (f:A->real))`]
      CBDALG_CONTINUOUS_MAP_GL2_TRACE_DET) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x:A^2^2 | x IN topspace(general_linear_topology k
                  (mtopology(absolute_value_metric k f))) /\
               ring_matrix_det k x IN sp} INTER h =
    {x | x IN h /\
         (f(ring_matrix_det k x) = &1 \/ f(ring_matrix_det k x) = p)}`
  (LABEL_TAC "win") THENL
   [EXPAND_TAC "sp" THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM;
                RING_MATRIX_DET] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CLOSED_IN_SUBSET o
      check (fun th -> is_comb(concl th) &&
                       rand(concl th) = `h:A^2^2->bool`)) THEN
    SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CBDALG_GL2_COMPACT_IN_BOUNDED_CLOSED THEN
    MAP_EVERY EXISTS_TAC [`b:real`; `min (&1) p`] THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN CONJ_TAC THENL
     [REMOVE_THEN "win" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC CLOSED_IN_INTER THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `mtopology(absolute_value_metric k (f:A->real))` THEN
      ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
    REMOVE_THEN "win" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC
     `{x:A^2^2 | x IN topspace(general_linear_topology k
                    (mtopology(absolute_value_metric k f))) /\
                 ring_matrix_det k x IN sp}` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `mtopology(absolute_value_metric k (f:A->real))` THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* A lower bound for an anisotropic binary form of degree 2: if the form q   *)
(* satisfies |q(u,v)| = |u|^2 |g1(v/u)| and |q(u,v)| = |v|^2 |g2(u/v)| with  *)
(* g1, g2 continuous and without zeros on the unit ball, then                *)
(* c max(|u|,|v|)^2 <= |q(u,v)| for some c > 0 (compactness of the ball).    *)
(* ------------------------------------------------------------------------- *)

let CBDALG_REAL_SQUARE_BOUND = prove
 (`!x b. x pow 2 <= b ==> x <= &1 + b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_POW_2] THEN
  MP_TAC(SPEC `x - &1` REAL_LE_SQUARE) THEN
  MP_TAC(SPEC `x:real` REAL_LE_SQUARE) THEN REAL_ARITH_TAC);;

let CBDALG_REAL_ENTRY_BOUND = prove
 (`!m cm a u v.
        &0 <= u /\ u <= m /\ &0 <= v /\ v <= m /\ &0 <= a /\ &1 + a <= cm
        ==> u <= m * cm /\ v * a <= m * cm /\ u + v * a <= m * cm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`v:real`; `m:real`; `a:real`] REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`m:real`; `&1 + a`; `cm:real`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`m:real`; `a:real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let CBDALG_LOCAL_FIELD_BINARY_FORM_LOWER_BOUND = prove
 (`!(k:A ring) (f:A->real) (q:A->A->A) (g1:A->A) (g2:A->A).
        local_field_absolute_value k f /\
        continuous_map (mtopology(absolute_value_metric k f),
                        mtopology(absolute_value_metric k f)) g1 /\
        continuous_map (mtopology(absolute_value_metric k f),
                        mtopology(absolute_value_metric k f)) g2 /\
        (!w. w IN ring_carrier k ==> ~(g1 w = ring_0 k)) /\
        (!w. w IN ring_carrier k ==> ~(g2 w = ring_0 k)) /\
        (!u v. u IN ring_carrier k /\ v IN ring_carrier k
               ==> q u v IN ring_carrier k) /\
        (!u v. u IN ring_carrier k /\ v IN ring_carrier k /\
               ~(u = ring_0 k)
               ==> f(q u v) =
                   f u pow 2 * f(g1(ring_mul k v (ring_inv k u)))) /\
        (!u v. u IN ring_carrier k /\ v IN ring_carrier k /\
               ~(v = ring_0 k)
               ==> f(q u v) =
                   f v pow 2 * f(g2(ring_mul k u (ring_inv k v))))
        ==> ?c. &0 < c /\
                !u v. u IN ring_carrier k /\ v IN ring_carrier k
                      ==> c * f u pow 2 <= f(q u v) /\
                          c * f v pow 2 <= f(q u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `g1:A->A`]
    CBDALG_LOCAL_FIELD_LOWER_BOUND_UNIT_BALL) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `g2:A->A`]
    CBDALG_LOCAL_FIELD_LOWER_BOUND_UNIT_BALL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min c1 c2:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  SUBGOAL_THEN
   `!x y:A. x IN ring_carrier k /\ y IN ring_carrier k /\ f y <= f x /\
            ~(x = ring_0 k)
            ==> ring_mul k y (ring_inv k x) IN ring_carrier k /\
                f(ring_mul k y (ring_inv k x)) <= &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL;
                 ABSOLUTE_VALUE_INV] THEN
    SUBGOAL_THEN `&0 < (f:A->real) x` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k ==> &0 <= f x /\ &0 <= f x pow 2`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (f:A->real) x` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_POW_LE]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (f:A->real) (q (u:A) (v:A))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH
   `(f:A->real) v <= f u \/ f u <= f v`) THENL
   [ASM_CASES_TAC `u:A = ring_0 k` THENL
     [SUBGOAL_THEN `(f:A->real) u = &0 /\ f v = &0` MP_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[ABSOLUTE_VALUE_0]; DISCH_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `v:A`) THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
        UNDISCH_TAC `&0 <= (f:A->real) (q (u:A) (v:A))` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real) (q (u:A) (v:A)) =
      f u pow 2 * f((g1:A->A) (ring_mul k v (ring_inv k u)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `c1 <= (f:A->real) ((g1:A->A) (ring_mul k v (ring_inv k u)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `c * x <= x * y /\ c * z <= c * x
      ==> c * x <= x * y /\ c * z <= x * y`) THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[]]];
    ASM_CASES_TAC `v:A = ring_0 k` THENL
     [SUBGOAL_THEN `(f:A->real) v = &0 /\ f u = &0` MP_TAC THENL
       [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[ABSOLUTE_VALUE_0]; DISCH_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
        UNDISCH_TAC `&0 <= (f:A->real) (q (u:A) (v:A))` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->real) (q (u:A) (v:A)) =
      f v pow 2 * f((g2:A->A) (ring_mul k u (ring_inv k v)))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `c2 <= (f:A->real) ((g2:A->A) (ring_mul k u (ring_inv k v)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH
     `c * x <= x * y /\ c * z <= c * x
      ==> c * z <= x * y /\ c * x <= x * y`) THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling an element of GL_2 by a scalar matrix.                            *)
(* ------------------------------------------------------------------------- *)

let CBDALG_GL2_SCALAR_SCALE = prove
 (`!(r:A ring) a (x:A^2^2).
        ring_unit r a /\ x IN group_carrier(general_linear_group r)
        ==> ring_matrix_mul r (ring_matrix_scalar r (ring_inv r a)) x IN
            group_carrier(general_linear_group r) /\
            ring_matrix_det r
              (ring_matrix_mul r (ring_matrix_scalar r (ring_inv r a)) x) =
            ring_mul r (ring_pow r (ring_inv r a) 2) (ring_matrix_det r x) /\
            x = ring_matrix_mul r (ring_matrix_scalar r a)
                  (ring_matrix_mul r (ring_matrix_scalar r (ring_inv r a)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix r (x:A^2^2) /\ a IN ring_carrier r /\
    ring_inv r a IN ring_carrier r /\ ring_unit r (ring_inv r a)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_GENERAL_LINEAR_GROUP; RING_UNIT_IN_CARRIER;
                  RING_INV; RING_UNIT_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MUL_GENERAL_LINEAR_GROUP THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
    ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR_MUL; DIMINDEX_2];
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                 RING_MATRIX_SCALAR_MUL; RING_MUL_RINV;
                 RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The centralizer of an elliptic element of GL_2 of a local field: the      *)
(* elements u + v c, with determinant the anisotropic form                   *)
(* u^2 + u v trace(c) + v^2 det(c).                                          *)
(* ------------------------------------------------------------------------- *)

let CBDALG_RING_ELLIPTIC_C21 = prove
 (`!(r:A ring) c11 c12 c22.
        c11 IN ring_carrier r /\ c12 IN ring_carrier r /\
        c22 IN ring_carrier r
        ==> ring_sub r (ring_pow r (ring_add r c11 c22) 2)
              (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r c11 c22)
                             (ring_mul r c12 (ring_0 r)))) =
            ring_pow r (ring_sub r c11 c22) 2`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CBDALG_FIELD_ELLIPTIC_COORDS = prove
 (`!f c11 c12 c21 c22 x11 x12 x21 x22:A.
        field f /\
        c11 IN ring_carrier f /\ c12 IN ring_carrier f /\
        c21 IN ring_carrier f /\ c22 IN ring_carrier f /\
        x11 IN ring_carrier f /\ x12 IN ring_carrier f /\
        x21 IN ring_carrier f /\ x22 IN ring_carrier f /\
        ~(c21 = ring_0 f) /\
        ring_add f (ring_mul f x11 c11) (ring_mul f x12 c21) =
        ring_add f (ring_mul f c11 x11) (ring_mul f c12 x21) /\
        ring_add f (ring_mul f x21 c11) (ring_mul f x22 c21) =
        ring_add f (ring_mul f c21 x11) (ring_mul f c22 x21)
        ==> x11 = ring_add f
                    (ring_sub f x11
                       (ring_mul f (ring_mul f x21 (ring_inv f c21)) c11))
                    (ring_mul f (ring_mul f x21 (ring_inv f c21)) c11) /\
            x12 = ring_mul f (ring_mul f x21 (ring_inv f c21)) c12 /\
            x21 = ring_mul f (ring_mul f x21 (ring_inv f c21)) c21 /\
            x22 = ring_add f
                    (ring_sub f x11
                       (ring_mul f (ring_mul f x21 (ring_inv f c21)) c11))
                    (ring_mul f (ring_mul f x21 (ring_inv f c21)) c22)`,
  FIELD_TAC);;

let CBDALG_RING_ELLIPTIC_DET = prove
 (`!(r:A ring) c11 c12 c21 c22 u v.
        c11 IN ring_carrier r /\ c12 IN ring_carrier r /\
        c21 IN ring_carrier r /\ c22 IN ring_carrier r /\
        u IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_sub r
              (ring_mul r (ring_add r u (ring_mul r v c11))
                          (ring_add r u (ring_mul r v c22)))
              (ring_mul r (ring_mul r v c12) (ring_mul r v c21)) =
            ring_add r
             (ring_add r (ring_pow r u 2)
                (ring_mul r (ring_mul r u v) (ring_add r c11 c22)))
             (ring_mul r (ring_pow r v 2)
                (ring_sub r (ring_mul r c11 c22) (ring_mul r c12 c21)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CBDALG_FIELD_ELLIPTIC_ANISOTROPIC = prove
 (`!f t d u v:A.
        field f /\ ~(ring_char f divides 2) /\ ~(ring_char f divides 4) /\
        t IN ring_carrier f /\ d IN ring_carrier f /\
        u IN ring_carrier f /\ v IN ring_carrier f /\
        ring_add f
          (ring_add f (ring_pow f u 2) (ring_mul f (ring_mul f u v) t))
          (ring_mul f (ring_pow f v 2) d) = ring_0 f /\
        ~(v = ring_0 f)
        ==> ring_pow f
             (ring_mul f
               (ring_add f (ring_mul f (ring_of_num f 2) u)
                           (ring_mul f v t))
               (ring_inv f v)) 2 =
            ring_sub f (ring_pow f t 2) (ring_mul f (ring_of_num f 4) d)`,
  FIELD_TAC);;

let CBDALG_FIELD_ELLIPTIC_HOMOGENEOUS_1 = prove
 (`!f t d u v:A.
        field f /\ t IN ring_carrier f /\ d IN ring_carrier f /\
        u IN ring_carrier f /\ v IN ring_carrier f /\ ~(u = ring_0 f)
        ==> ring_add f
             (ring_add f (ring_pow f u 2) (ring_mul f (ring_mul f u v) t))
             (ring_mul f (ring_pow f v 2) d) =
            ring_mul f (ring_pow f u 2)
             (ring_add f
               (ring_add f (ring_1 f)
                  (ring_mul f (ring_mul f v (ring_inv f u)) t))
               (ring_mul f
                  (ring_mul f (ring_mul f v (ring_inv f u))
                              (ring_mul f v (ring_inv f u))) d))`,
  FIELD_TAC);;

let CBDALG_FIELD_ELLIPTIC_HOMOGENEOUS_2 = prove
 (`!f t d u v:A.
        field f /\ t IN ring_carrier f /\ d IN ring_carrier f /\
        u IN ring_carrier f /\ v IN ring_carrier f /\ ~(v = ring_0 f)
        ==> ring_add f
             (ring_add f (ring_pow f u 2) (ring_mul f (ring_mul f u v) t))
             (ring_mul f (ring_pow f v 2) d) =
            ring_mul f (ring_pow f v 2)
             (ring_add f
               (ring_add f
                  (ring_mul f (ring_mul f u (ring_inv f v))
                              (ring_mul f u (ring_inv f v)))
                  (ring_mul f (ring_mul f u (ring_inv f v)) t))
               d)`,
  FIELD_TAC);;

let CBDALG_RING_ELLIPTIC_FORM_CLAUSES = prove
 (`!(r:A ring) t d w.
        t IN ring_carrier r /\ d IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_add r
             (ring_add r (ring_1 r) (ring_mul r w t))
             (ring_mul r (ring_mul r w w) d) =
            ring_add r
             (ring_add r (ring_pow r (ring_1 r) 2)
                         (ring_mul r (ring_mul r (ring_1 r) w) t))
             (ring_mul r (ring_pow r w 2) d) /\
            ring_add r
             (ring_add r (ring_mul r w w) (ring_mul r w t)) d =
            ring_add r
             (ring_add r (ring_pow r w 2)
                         (ring_mul r (ring_mul r w (ring_1 r)) t))
             (ring_mul r (ring_pow r (ring_1 r) 2) d) /\
            ring_add r
             (ring_add r (ring_pow r w 2)
                         (ring_mul r (ring_mul r w (ring_0 r)) t))
             (ring_mul r (ring_pow r (ring_0 r) 2) d) =
            ring_pow r w 2`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let GL2_ELLIPTIC_CENTRALIZER_COMPACT = prove
 (`!(rk:A ring) (fk:A->real) (c:A^2^2) t. local_field_absolute_value rk fk /\
       ring_char rk = 0 /\ c IN group_carrier(general_linear_group
       rk:(A^2^2)group) /\ ~(?x. x IN ring_carrier rk /\ ring_pow rk x 2 =
       ring_sub rk (ring_pow rk (ring_matrix_trace rk (c)) 2) (ring_mul rk
       (ring_of_num rk 4) (ring_matrix_det rk (c)))) /\ local_uniformizer rk t
   ==> compact_in (general_linear_topology rk (mtopology(absolute_value_metric
       rk fk)):(A^2^2)topology) {x | x IN group_centralizer
       (general_linear_group rk:(A^2^2)group) {c} /\ (fk(ring_matrix_det rk
       (x)) = &1 \/ fk(ring_matrix_det rk (x)) = fk t)} /\ open_in (subtopology
       (general_linear_topology rk (mtopology(absolute_value_metric rk
       fk)):(A^2^2)topology) (group_centralizer (general_linear_group
       rk:(A^2^2)group) {c})) {x | x IN group_centralizer (general_linear_group
       rk:(A^2^2)group) {c} /\ (fk(ring_matrix_det rk (x)) = &1 \/
       fk(ring_matrix_det rk (x)) = fk t)} /\ (!x. x IN group_centralizer
       (general_linear_group rk:(A^2^2)group) {c}
   ==> ?a y. ring_unit rk a /\ y IN group_centralizer (general_linear_group
       rk:(A^2^2)group) {c} /\ (fk(ring_matrix_det rk (y)) = &1 \/
       fk(ring_matrix_det rk (y)) = fk t) /\ x = ring_matrix_mul rk
       (ring_matrix_scalar rk a) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPEC `rk:A ring` CBDALG_RING_CHAR0_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* The entries of c; the lower left entry is not 0.                        *)
  ABBREV_TAC `c11:A = (c:A^2^2)$1$1` THEN
  ABBREV_TAC `c12:A = (c:A^2^2)$1$2` THEN
  ABBREV_TAC `c21:A = (c:A^2^2)$2$1` THEN
  ABBREV_TAC `c22:A = (c:A^2^2)$2$2` THEN
  SUBGOAL_THEN `c:A^2^2 = ring_mat2 c11 c12 c21 c22` SUBST_ALL_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c11"; "c12"; "c21"; "c22"] THEN
    MATCH_ACCEPT_TAC RING_MAT2_EXPAND;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2]) THEN
  SUBGOAL_THEN
   `ring_add rk c11 c22:A IN ring_carrier rk /\
    ring_sub rk (ring_mul rk c11 c22) (ring_mul rk c12 c21):A IN
    ring_carrier rk`
  MP_TAC THENL [ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && is_exists(rand(concl th)))) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2] THEN
  ABBREV_TAC `tr:A = ring_add rk c11 c22` THEN
  ABBREV_TAC
   `dt:A = ring_sub rk (ring_mul rk c11 c22) (ring_mul rk c12 c21)` THEN
  DISCH_THEN(LABEL_TAC "nsq") THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(c21:A = ring_0 rk)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
    EXISTS_TAC `ring_sub rk c11 c22:A` THEN ASM_SIMP_TAC[RING_SUB] THEN
    MAP_EVERY EXPAND_TAC ["tr"; "dt"] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CBDALG_RING_ELLIPTIC_C21 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The centralizer h.                                                      *)
  ABBREV_TAC
   `h = group_centralizer (general_linear_group rk)
          {ring_mat2 c11 c12 c21 c22:A^2^2}` THEN
  SUBGOAL_THEN
   `!x:A^2^2.
        x IN h <=>
        x IN group_carrier(general_linear_group rk) /\
        ring_matrix_mul rk x (ring_mat2 c11 c12 c21 c22) =
        ring_matrix_mul rk (ring_mat2 c11 c12 c21 c22) x`
  (LABEL_TAC "h") THENL
   [EXPAND_TAC "h" THEN
    REWRITE_TAC[group_centralizer; IN_ELIM_THM; IN_SING;
                CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    X_GEN_TAC `x:A^2^2` THEN EQ_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:A^2^2` THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `closed_in (general_linear_topology rk
                (mtopology(absolute_value_metric rk fk))) (h:A^2^2->bool)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rk:A ring`; `mtopology(absolute_value_metric rk fk):A topology`;
      `\x:A. x`; `ring_mat2 c11 c12 c21 c22:A^2^2`]
     CLOSED_IN_GENERAL_LINEAR_TWISTED_CENTRALIZER) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                    RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A^2^2` THEN
    USE_THEN "h" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `(x:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)));
                GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
                  GENERAL_LINEAR_GROUP)))] THEN
    GROUP_TAC;
    ALL_TAC] THEN
  (* The form of the determinant on the centralizer.                         *)
  ABBREV_TAC
   `qf = \u v:A. ring_add rk
                  (ring_add rk (ring_pow rk u 2)
                               (ring_mul rk (ring_mul rk u v) tr))
                  (ring_mul rk (ring_pow rk v 2) dt)` THEN
  SUBGOAL_THEN
   `!u v:A. u IN ring_carrier rk /\ v IN ring_carrier rk
            ==> qf u v IN ring_carrier rk`
  (LABEL_TAC "qcar") THENL
   [EXPAND_TAC "qf" THEN REPEAT STRIP_TAC THEN RING_CARRIER_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v:A. u IN ring_carrier rk /\ v IN ring_carrier rk /\
            ~(u = ring_0 rk /\ v = ring_0 rk)
            ==> ~(qf u v = ring_0 rk)`
  (LABEL_TAC "aniso") THENL
   [MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN EXPAND_TAC "qf" THEN
    REWRITE_TAC[TAUT `a /\ b /\ ~c ==> ~d <=> a /\ b /\ d ==> c`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      USE_THEN "nsq" MP_TAC THEN REWRITE_TAC[] THEN
      EXISTS_TAC
       `ring_mul rk (ring_add rk (ring_mul rk (ring_of_num rk 2) u)
                                 (ring_mul rk v tr))
                    (ring_inv rk v):A` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_INV; RING_OF_NUM];
        MATCH_MP_TAC CBDALG_FIELD_ELLIPTIC_ANISOTROPIC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_0 rk:A` &&
        can (find_term ((=) `u:A`)) (concl th))) THEN
      ASM_SIMP_TAC[CBDALG_RING_ELLIPTIC_FORM_CLAUSES; FIELD_POW_EQ_0] THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2.
        x IN h
        ==> ?u v. u IN ring_carrier rk /\ v IN ring_carrier rk /\
                  x = ring_mat2 (ring_add rk u (ring_mul rk v c11))
                                (ring_mul rk v c12) (ring_mul rk v c21)
                                (ring_add rk u (ring_mul rk v c22)) /\
                  ring_matrix_det rk x = qf u v`
  (LABEL_TAC "coord") THENL
   [GEN_TAC THEN USE_THEN "h" (fun th -> REWRITE_TAC[th]) THEN
    SUBST1_TAC(ISPEC `x:A^2^2` RING_MAT2_EXPAND) THEN
    SPEC_TAC(`(x:A^2^2)$2$2`,`x22:A`) THEN
    SPEC_TAC(`(x:A^2^2)$2$1`,`x21:A`) THEN
    SPEC_TAC(`(x:A^2^2)$1$2`,`x12:A`) THEN
    SPEC_TAC(`(x:A^2^2)$1$1`,`x11:A`) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`ring_sub rk x11
         (ring_mul rk (ring_mul rk x21 (ring_inv rk c21)) c11):A`;
      `ring_mul rk x21 (ring_inv rk c21):A`] THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `c11:A`; `c12:A`; `c21:A`; `c22:A`;
      `x11:A`; `x12:A`; `x21:A`; `x22:A`] CBDALG_FIELD_ELLIPTIC_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `v:A = ring_mul rk x21 (ring_inv rk c21)` THEN
    ABBREV_TAC `u:A = ring_sub rk x11 (ring_mul rk v c11)` THEN
    SUBGOAL_THEN `(v:A) IN ring_carrier rk` ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN ring_carrier rk` ASSUME_TAC THENL
     [EXPAND_TAC "u" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_ADD; RING_MUL] THEN
    EXPAND_TAC "qf" THEN MAP_EVERY EXPAND_TAC ["tr"; "dt"] THEN
    MATCH_MP_TAC CBDALG_RING_ELLIPTIC_DET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The lower bound for the form.                                           *)
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `qf:A->A->A`;
    `\w:A. ring_add rk (ring_add rk (ring_1 rk) (ring_mul rk w tr))
                       (ring_mul rk (ring_mul rk w w) dt)`;
    `\w:A. ring_add rk (ring_add rk (ring_mul rk w w) (ring_mul rk w tr))
                       dt`]
   CBDALG_LOCAL_FIELD_BINARY_FORM_LOWER_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [topological_ring]) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL) THEN
             ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; RING_1];
      REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD ORELSE
              MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL) THEN
             ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; RING_1];
      X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`rk:A ring`; `tr:A`; `dt:A`; `w:A`]
        CBDALG_RING_ELLIPTIC_FORM_CLAUSES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_TAC THEN
      REMOVE_THEN "aniso" (MP_TAC o SPECL [`ring_1 rk:A`; `w:A`]) THEN
      EXPAND_TAC "qf" THEN ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
      X_GEN_TAC `w:A` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`rk:A ring`; `tr:A`; `dt:A`; `w:A`]
        CBDALG_RING_ELLIPTIC_FORM_CLAUSES) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN DISCH_TAC THEN
      REMOVE_THEN "aniso" (MP_TAC o SPECL [`w:A`; `ring_1 rk:A`]) THEN
      EXPAND_TAC "qf" THEN ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
      MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
      EXPAND_TAC "qf" THEN
      MP_TAC(ISPECL [`rk:A ring`; `tr:A`; `dt:A`; `u:A`; `v:A`]
        CBDALG_FIELD_ELLIPTIC_HOMOGENEOUS_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL];
      MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
      EXPAND_TAC "qf" THEN
      MP_TAC(ISPECL [`rk:A ring`; `tr:A`; `dt:A`; `u:A`; `v:A`]
        CBDALG_FIELD_ELLIPTIC_HOMOGENEOUS_2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_MUL o
        lhand o snd) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:real` STRIP_ASSUME_TAC) THEN
  (* The window is compact and open in the centralizer.                      *)
  ABBREV_TAC `mm = &1 + (&1 + (fk:A->real) t) * inv cc` THEN
  ABBREV_TAC
   `cm = &1 + (fk:A->real) c11 + fk c12 + fk c21 + fk c22` THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `h:A^2^2->bool`; `(fk:A->real) t`;
    `mm * cm:real`] CBDALG_GL2_WINDOW_COMPACT_OPEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `x:A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "coord" (MP_TAC o SPEC `x:A^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (fun th -> SUBST1_TAC(CONJUNCT2 th) THEN
                  SUBST1_TAC(CONJUNCT1 th)))))) THEN
    REWRITE_TAC[RING_MAT2_COMPONENT] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= (fk:A->real) u /\ &0 <= fk v /\ &0 <= fk c11 /\
      &0 <= fk c12 /\ &0 <= fk c21 /\ &0 <= fk c22`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
      EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(fk:A->real) u <= mm /\ fk v <= mm` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`] o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `cc:real`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXPAND_TAC "mm" THEN CONJ_TAC THEN
      MATCH_MP_TAC CBDALG_REAL_SQUARE_BOUND THEN
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mm:real`; `cm:real`; `(fk:A->real) c11`;
                   `(fk:A->real) u`; `(fk:A->real) v`]
      CBDALG_REAL_ENTRY_BOUND) THEN
    MP_TAC(ISPECL [`mm:real`; `cm:real`; `(fk:A->real) c12`;
                   `(fk:A->real) u`; `(fk:A->real) v`]
      CBDALG_REAL_ENTRY_BOUND) THEN
    MP_TAC(ISPECL [`mm:real`; `cm:real`; `(fk:A->real) c21`;
                   `(fk:A->real) u`; `(fk:A->real) v`]
      CBDALG_REAL_ENTRY_BOUND) THEN
    MP_TAC(ISPECL [`mm:real`; `cm:real`; `(fk:A->real) c22`;
                   `(fk:A->real) u`; `(fk:A->real) v`]
      CBDALG_REAL_ENTRY_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(ANTS_TAC THENL
     [EXPAND_TAC "cm" THEN ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `u:A`;
                   `ring_mul rk v c11:A`] ABSOLUTE_VALUE_TRIANGLE) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `u:A`;
                   `ring_mul rk v c22:A`] ABSOLUTE_VALUE_TRIANGLE) THEN
    ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  (* Every element of the centralizer is a scalar times one of the window.   *)
  X_GEN_TAC `x:A^2^2` THEN
  USE_THEN "h" (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det rk (x:A^2^2) IN ring_carrier rk /\
    ~(ring_matrix_det rk x = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`;
                 `ring_matrix_det rk (x:A^2^2)`]
    CBDALG_LOCAL_FIELD_SQUARE_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`rk:A ring`; `a:A`; `x:A^2^2`] CBDALG_GL2_SCALAR_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`a:A`;
    `ring_matrix_mul rk (ring_matrix_scalar rk (ring_inv rk a)) x:A^2^2`] THEN
  USE_THEN "h" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix rk (x:A^2^2) /\
    ring_matrix rk (ring_mat2 c11 c12 c21 c22:A^2^2) /\
    ring_inv rk a IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_MATRIX_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_INV THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A cyclic pair of degree 2.                                                *)
(* ------------------------------------------------------------------------- *)

let CBDALG_PAIR_QUADRATIC = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B).
     local_cyclic_pair (rk,fk) (rl,fl) j s 2
     ==> (!x. x IN ring_carrier rl ==> s(s x) = x) /\
         (!x. x IN ring_carrier rl
              ==> j(algebra_norm (rk,rl) j x) = ring_mul rl x (s x)) /\
         (!x. x IN ring_carrier rl
              ==> (s x = ring_0 rl <=> x = ring_0 rl)) /\
         (!x. ring_unit rl x ==> s(ring_inv rl x) = ring_inv rl (s x)) /\
         (!a. ring_unit rk a ==> j(ring_inv rk a) = ring_inv rl (j a)) /\
         (!a. a IN ring_carrier rk ==> (j a = ring_0 rl <=> a = ring_0 rk)) /\
         ~(ring_of_num rk 2 = ring_0 rk) /\ ~(ring_of_num rl 2 = ring_0 rl)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (a ==> c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[AND_FORALL_THM; TAUT
     `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
    MATCH_MP_TAC CBDALG_PAIR_NORM_2 THEN
    MAP_EVERY EXISTS_TAC [`fk:A->real`; `fl:B->real`] THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o AP_TERM `s:B->B` o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_0 rl:B`)) THEN
      ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC RING_HOMOMORPHISM_INV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_HOMOMORPHISM_INV THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_MONOMORPHISM_EQ_0 THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `ring_char (rk:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    UNDISCH_TAC `ring_char (rl:B ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The norm form a s(a) - z b s(b) is anisotropic when z is not a norm.      *)
(* ------------------------------------------------------------------------- *)

let CBDALG_FIELD_QUATERNION_RATIO = prove
 (`!f a a' b b' w:A.
        field f /\ a IN ring_carrier f /\ a' IN ring_carrier f /\
        b IN ring_carrier f /\ b' IN ring_carrier f /\
        w IN ring_carrier f /\
        ~(b = ring_0 f) /\ ~(b' = ring_0 f) /\
        ring_sub f (ring_mul f a a') (ring_mul f b (ring_mul f w b')) =
        ring_0 f
        ==> ring_mul f (ring_mul f a (ring_inv f b))
                       (ring_mul f a' (ring_inv f b')) = w`,
  FIELD_TAC);;

let CBDALG_FIELD_QUATERNION_ZERO = prove
 (`!f a a' w b':A.
        field f /\ a IN ring_carrier f /\ a' IN ring_carrier f /\
        w IN ring_carrier f /\ b' IN ring_carrier f /\
        ring_sub f (ring_mul f a a')
                   (ring_mul f (ring_0 f) (ring_mul f w b')) = ring_0 f
        ==> a = ring_0 f \/ a' = ring_0 f`,
  FIELD_TAC);;

let CBDALG_QUATERNION_ANISOTROPIC = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    z a b.
     local_cyclic_pair (rk,fk) (rl,fl) j s 2 /\ ring_unit rk z /\
     ~(?e. ring_unit rl e /\ algebra_norm (rk,rl) j e = z) /\
     a IN ring_carrier rl /\ b IN ring_carrier rl /\
     ring_sub rl (ring_mul rl a (s a))
                 (ring_mul rl b (ring_mul rl (j z) (s b))) = ring_0 rl
     ==> a = ring_0 rl /\ b = ring_0 rl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_QUADRATIC) THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk /\ ~(z = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (z:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:A->B) z IN ring_carrier rl /\ ~(j z = ring_0 rl)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->B) a IN ring_carrier rl /\ s b IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(?e. ring_unit rl e /\ algebra_norm (rk,rl) (j:A->B) e = z)` THEN
    REWRITE_TAC[] THEN
    EXISTS_TAC `ring_mul rl a (ring_inv rl b):B` THEN
    MP_TAC(ISPECL [`rl:B ring`; `a:B`; `(s:B->B) a`; `b:B`; `(s:B->B) b`;
                   `(j:A->B) z`] CBDALG_FIELD_QUATERNION_RATIO) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_unit rl (b:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(j:A->B) (algebra_norm (rk,rl) j (ring_mul rl a (ring_inv rl b))) =
      j z`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
      CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
      ASM_SIMP_TAC[RING_INV];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_MUL; RING_INV] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `ring_mul rl (ring_mul rl a (ring_inv rl b))
                    (ring_mul rl ((s:B->B) a) (ring_inv rl (s b))) =
        (j:A->B) z` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL; RING_INV] THEN
      DISCH_THEN(MP_TAC o SYM) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`rk:A ring`; `rl:B ring`; `j:A->B`;
        `algebra_norm (rk,rl) (j:A->B) (ring_mul rl a (ring_inv rl b))`;
        `z:A`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]];
    DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `a:B`; `(s:B->B) a`; `(j:A->B) z`;
                   `(s:B->B) (ring_0 rl)`] CBDALG_FIELD_QUATERNION_ZERO) THEN
    ASM_SIMP_TAC[RING_0] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The twisted centralizer of beta(z) = [[0,1],[z,0]].                       *)
(* ------------------------------------------------------------------------- *)

let CBDALG_RING_QUATERNION_COMMUTE = prove
 (`!(r:B ring) a b c d a' b' c' d' w.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        c' IN ring_carrier r /\ d' IN ring_carrier r /\
        w IN ring_carrier r
        ==> (ring_matrix_mul r (ring_mat2 a b c d)
               (ring_mat2 (ring_0 r) (ring_1 r) w (ring_0 r)) =
             ring_matrix_mul r
               (ring_mat2 (ring_0 r) (ring_1 r) w (ring_0 r))
               (ring_mat2 a' b' c' d') <=>
             ring_mul r b w = c' /\ a = d' /\
             ring_mul r d w = ring_mul r w a' /\ c = ring_mul r w b')`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ;
               RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_MUL]);;

let CBDALG_QUATERNION_BETA = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) z.
     local_cyclic_pair (rk,fk) (rl,fl) j s 2 /\ ring_unit rk z
     ==> (ring_mat2 (ring_0 rl) (ring_1 rl) (j z) (ring_0 rl):B^2^2) IN
         group_carrier(general_linear_group rl) /\
         ring_matrix_map s
           (ring_mat2 (ring_0 rl) (ring_1 rl) (j z) (ring_0 rl):B^2^2) =
         ring_mat2 (ring_0 rl) (ring_1 rl) (j z) (ring_0 rl) /\
         (!a b c d.
            ring_mat2 a b c d IN
            twisted_centralizer (general_linear_group rl) (ring_matrix_map s)
              (ring_mat2 (ring_0 rl) (ring_1 rl) (j z) (ring_0 rl)) <=>
            ring_mat2 a b c d IN group_carrier(general_linear_group rl) /\
            c = ring_mul rl (j z) (s b) /\ d = s a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_QUADRATIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk /\ ~(z = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (z:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `w:B = (j:A->B) z` THEN
  SUBGOAL_THEN
   `(w:B) IN ring_carrier rl /\ ~(w = ring_0 rl) /\ (s:B->B) w = w`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "w" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(a /\ b) /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_MAP_MAT2;
                    RING_0; RING_1] THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL; RING_0; RING_1;
                 RING_MUL_LZERO; RING_MUL_LID; RING_SUB_LZERO;
                 RING_NEG; RING_NEG_EQ_0];
    STRIP_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN
  ASM_CASES_TAC
   `(ring_mat2 a b c d:B^2^2) IN group_carrier(general_linear_group rl)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (s:B->B) (ring_mat2 a b c d:B^2^2) IN
    group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2] o
    check (fun th -> concl th =
      `(ring_mat2 a b c d:B^2^2) IN
       group_carrier(general_linear_group rl)`)) THEN
  TRANS_TAC EQ_TRANS
   `group_mul (general_linear_group rl) (ring_mat2 a b c d:B^2^2)
      (ring_mat2 (ring_0 rl) (ring_1 rl) w (ring_0 rl)) =
    group_mul (general_linear_group rl)
      (ring_mat2 (ring_0 rl) (ring_1 rl) w (ring_0 rl))
      (ring_matrix_map (s:B->B) (ring_mat2 a b c d))` THEN
  CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
              RING_MATRIX_MAP_MAT2] THEN
  ASM_SIMP_TAC[CBDALG_RING_QUATERNION_COMMUTE] THEN
  EQ_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]]);;

let QUATERNION_TWISTED_CENTRALIZER = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       z. local_cyclic_pair (rk,fk) (rl,fl) j s n /\ n = 2 /\ ring_unit rk z
   ==> (ring_mat2 (ring_0 rl) (ring_1 rl) (j (z)) (ring_0 rl):B^2^2) IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ sigma_norm_pow
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       n ((ring_mat2 (ring_0 rl) (ring_1 rl) (j (z)) (ring_0 rl):B^2^2)) =
       ring_matrix_scalar rl (j z) /\ twisted_centralizer (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0
       rl) (ring_1 rl) (j (z)) (ring_0 rl):B^2^2)) = {x | x IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ ?a b. a IN
       ring_carrier rl /\ b IN ring_carrier rl /\ x = ring_mat2 a b (ring_mul
       rl (j z) (s b)) (s a)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_GL) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`] CBDALG_QUATERNION_BETA) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(j:A->B) z IN ring_carrier rl` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `bt:B^2^2 = ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 = SUC(SUC 0)`; sigma_norm_pow] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[GROUP_MUL_RID] THEN
    UNDISCH_THEN
     `ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl):B^2^2 = bt`
     (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP));
                RING_MATRIX_SCALAR_EQ_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_MUL_LID;
                 RING_ADD_LZERO; RING_ADD_RZERO];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    REWRITE_TAC[FORALL_RING_MAT2] THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    SMT_TAC[]]);;

let CBDALG_QUATERNION_COORDS = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    z (x:B^2^2).
     local_cyclic_pair (rk,fk) (rl,fl) j s 2 /\ ring_unit rk z /\
     x IN twisted_centralizer (general_linear_group rl) (ring_matrix_map s)
            (ring_mat2 (ring_0 rl) (ring_1 rl) (j z) (ring_0 rl))
     ==> x IN group_carrier(general_linear_group rl) /\
         ?a b. a IN ring_carrier rl /\ b IN ring_carrier rl /\
               x = ring_mat2 a b (ring_mul rl (j z) (s b)) (s a) /\
               ring_matrix_trace rl x = ring_add rl a (s a) /\
               ring_matrix_det rl x =
               ring_sub rl (ring_mul rl a (s a))
                           (ring_mul rl b (ring_mul rl (j z) (s b))) /\
               ~(ring_sub rl (ring_mul rl a (s a))
                             (ring_mul rl b (ring_mul rl (j z) (s b))) =
                 ring_0 rl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`]
    QUATERNION_TWISTED_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->B) a IN ring_carrier rl /\ s b IN ring_carrier rl /\
    (j:A->B) z IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_MUL] THEN
  UNDISCH_TAC `(x:B^2^2) IN group_carrier(general_linear_group rl)` THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[FIELD_UNIT]);;

let CBDALG_QUATERNION_IN_CENTRALIZER = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    z a b.
     local_cyclic_pair (rk,fk) (rl,fl) j s 2 /\ ring_unit rk z /\
     ~(?e. ring_unit rl e /\ algebra_norm (rk,rl) j e = z) /\
     a IN ring_carrier rl /\ b IN ring_carrier rl /\
     ~(a = ring_0 rl /\ b = ring_0 rl)
     ==> ring_mat2 a b (ring_mul rl (j z) (s b)) (s a) IN
         twisted_centralizer (general_linear_group rl) (ring_matrix_map s)
           (ring_mat2 (ring_0 rl) (ring_1 rl) (j z) (ring_0 rl)) /\
         ring_mat2 a b (ring_mul rl (j z) (s b)) (s a) IN
         group_carrier(general_linear_group rl)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`] CBDALG_QUATERNION_BETA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:B->B) a IN ring_carrier rl /\ s b IN ring_carrier rl /\
    (j:A->B) z IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MUL; FIELD_UNIT;
               RING_SUB] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`; `a:B`; `b:B`]
    CBDALG_QUATERNION_ANISOTROPIC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An element of the quaternion group is central or elliptic.                *)
(* ------------------------------------------------------------------------- *)

let CBDALG_FIELD_HALF_ROOT = prove
 (`!f a b e:A.
        field f /\ ~(ring_char f divides 2) /\ ~(ring_char f divides 4) /\
        a IN ring_carrier f /\ b IN ring_carrier f /\ e IN ring_carrier f /\
        ring_pow f e 2 =
        ring_sub f (ring_pow f a 2) (ring_mul f (ring_of_num f 4) b)
        ==> ring_add f
             (ring_sub f
               (ring_mul f
                 (ring_mul f (ring_add f a e) (ring_inv f (ring_of_num f 2)))
                 (ring_mul f (ring_add f a e) (ring_inv f (ring_of_num f 2))))
               (ring_mul f a
                 (ring_mul f (ring_add f a e)
                             (ring_inv f (ring_of_num f 2)))))
             b = ring_0 f`,
  FIELD_TAC);;

let CBDALG_RING_QUATERNION_SHIFT = prove
 (`!(r:B ring) p p' q q' w l.
        p IN ring_carrier r /\ p' IN ring_carrier r /\
        q IN ring_carrier r /\ q' IN ring_carrier r /\
        w IN ring_carrier r /\ l IN ring_carrier r /\
        ring_add r
          (ring_sub r (ring_mul r l l) (ring_mul r (ring_add r p p') l))
          (ring_sub r (ring_mul r p p') (ring_mul r q (ring_mul r w q'))) =
        ring_0 r
        ==> ring_sub r (ring_mul r (ring_sub r p l) (ring_sub r p' l))
                       (ring_mul r q (ring_mul r w q')) = ring_0 r /\
            ring_add r p' p = ring_add r p p' /\
            ring_sub r (ring_mul r p' p) (ring_mul r q' (ring_mul r w q)) =
            ring_sub r (ring_mul r p p') (ring_mul r q (ring_mul r w q'))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CBDALG_RING_QUATERNION_SYM = prove
 (`!(r:B ring) p p' q q' w.
        p IN ring_carrier r /\ p' IN ring_carrier r /\
        q IN ring_carrier r /\ q' IN ring_carrier r /\
        w IN ring_carrier r
        ==> ring_add r p' p = ring_add r p p' /\
            ring_sub r (ring_mul r p' p) (ring_mul r q' (ring_mul r w q)) =
            ring_sub r (ring_mul r p p') (ring_mul r q (ring_mul r w q'))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let QUATERNION_TWISTED_CENTRALIZER_ELLIPTIC = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       z (x:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ n = 2 /\
       ring_unit rk z /\ ~((?e. ring_unit rl e /\ algebra_norm (rk,rl) j e =
       z)) /\ x IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0 rl) (ring_1 rl) (j
       (z)) (ring_0 rl):B^2^2))
   ==> ?a b. a IN ring_carrier rk /\ ring_unit rk b /\ ring_matrix_trace rl x =
       j a /\ ring_matrix_det rl x = j b /\ ((?c. ring_unit rk c /\ x =
       ring_matrix_scalar rl (j c)) \/ ~(?e. e IN ring_carrier rk /\ ring_pow
       rk e 2 = ring_sub rk (ring_pow rk a 2) (ring_mul rk (ring_of_num rk 4)
       b)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_QUADRATIC) THEN
  MP_TAC(ISPEC `rk:A ring` CBDALG_RING_CHAR0_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`; `x:B^2^2`]
    CBDALG_QUATERNION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->B) z IN ring_carrier rl /\ (s:B->B) (j z) = j z /\
    s p IN ring_carrier rl /\ s q IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `w:B = (j:A->B) z` THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  CBDALG_HOM_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
  SUBGOAL_THEN
   `ring_add rl p ((s:B->B) p) IN ring_carrier rl /\
    ring_sub rl (ring_mul rl p (s p))
                (ring_mul rl q (ring_mul rl w (s q))) IN ring_carrier rl /\
    s(ring_add rl p (s p)) = ring_add rl p (s p) /\
    s(ring_sub rl (ring_mul rl p (s p))
                  (ring_mul rl q (ring_mul rl w (s q)))) =
    ring_sub rl (ring_mul rl p (s p)) (ring_mul rl q (ring_mul rl w (s q)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL] THEN
    MATCH_MP_TAC CBDALG_RING_QUATERNION_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `tx:B = ring_add rl p ((s:B->B) p)` THEN
  ABBREV_TAC
   `dx:B = ring_sub rl (ring_mul rl p ((s:B->B) p))
                       (ring_mul rl q (ring_mul rl w (s q)))` THEN
  SUBGOAL_THEN
   `(?a. a IN ring_carrier rk /\ tx = (j:A->B) a) /\
    (?b. b IN ring_carrier rk /\ dx = (j:A->B) b)`
  (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit rk (b:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(dx:B = ring_0 rl)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `?e:A. e IN ring_carrier rk /\
          ring_pow rk e 2 =
          ring_sub rk (ring_pow rk a 2)
                      (ring_mul rk (ring_of_num rk 4) b)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `c:A = ring_mul rk (ring_add rk a e) (ring_inv rk (ring_of_num rk 2))` THEN
  SUBGOAL_THEN `(b:A) IN ring_carrier rk /\ (c:A) IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[RING_MUL; RING_ADD; RING_INV; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `a:A`; `b:A`; `e:A`] CBDALG_FIELD_HALF_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `j:A->B`) THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB; RING_MUL] THEN
  UNDISCH_THEN `tx = (j:A->B) a` (SUBST1_TAC o SYM) THEN
  UNDISCH_THEN `dx = (j:A->B) b` (SUBST1_TAC o SYM) THEN
  ABBREV_TAC `lm:B = (j:A->B) c` THEN
  SUBGOAL_THEN `(lm:B) IN ring_carrier rl /\ (s:B->B) lm = lm`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "lm" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `p:B`; `(s:B->B) p`; `q:B`; `(s:B->B) q`;
                 `w:B`; `lm:B`] CBDALG_RING_QUATERNION_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`; `ring_sub rl p lm:B`; `q:B`]
    CBDALG_QUATERNION_ANISOTROPIC) THEN
  ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  TRY DISJ1_TAC THEN EXISTS_TAC `c:A` THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MAT2_EQ; RING_MUL_RZERO] THEN
  SUBGOAL_THEN `~(lm:B = ring_0 rl)` MP_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(x:B^2^2) IN group_carrier(general_linear_group rl)` THEN
    ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MUL_RZERO;
                 RING_MUL_LZERO; RING_0; RING_SUB_REFL; FIELD_UNIT];
    SUBST1_TAC(SYM(ASSUME `(j:A->B) c = lm`)) THEN
    ASM_SIMP_TAC[FIELD_UNIT]]);;

let CBDALG_RING_QUATERNION_INTERTWINE = prove
 (`!(r:B ring) a a' b b' p p' q q' w.
        a IN ring_carrier r /\ a' IN ring_carrier r /\
        b IN ring_carrier r /\ b' IN ring_carrier r /\
        p IN ring_carrier r /\ p' IN ring_carrier r /\
        q IN ring_carrier r /\ q' IN ring_carrier r /\
        w IN ring_carrier r /\
        ring_add r p p' = ring_add r a a' /\
        ring_sub r (ring_mul r p p') (ring_mul r q (ring_mul r w q')) =
        ring_sub r (ring_mul r a a') (ring_mul r b (ring_mul r w b'))
        ==> ring_matrix_mul r
              (ring_mat2 a b (ring_mul r w b') a')
              (ring_mat2 (ring_sub r a p') (ring_add r b q)
                         (ring_mul r w (ring_add r b' q'))
                         (ring_sub r a' p)) =
            ring_matrix_mul r
              (ring_mat2 (ring_sub r a p') (ring_add r b q)
                         (ring_mul r w (ring_add r b' q'))
                         (ring_sub r a' p))
              (ring_mat2 p q (ring_mul r w q') p')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_SUB; RING_MUL;
               RING_MAT2_EQ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let CBDALG_RING_QUATERNION_INTERTWINE_CONJ = prove
 (`!(r:B ring) a a' b b' p p' q q' w q0 q0'.
        a IN ring_carrier r /\ a' IN ring_carrier r /\
        b IN ring_carrier r /\ b' IN ring_carrier r /\
        p IN ring_carrier r /\ p' IN ring_carrier r /\
        q IN ring_carrier r /\ q' IN ring_carrier r /\
        w IN ring_carrier r /\
        q0 IN ring_carrier r /\ q0' IN ring_carrier r /\
        ring_sub r a p' = ring_0 r /\ ring_sub r a' p = ring_0 r /\
        ring_add r b q = ring_0 r /\ ring_add r b' q' = ring_0 r /\
        ring_add r (ring_mul r q0 q') (ring_mul r q q0') = ring_0 r
        ==> ring_matrix_mul r
              (ring_mat2 a b (ring_mul r w b') a')
              (ring_mat2 (ring_0 r) q0 (ring_mul r w q0') (ring_0 r)) =
            ring_matrix_mul r
              (ring_mat2 (ring_0 r) q0 (ring_mul r w q0') (ring_0 r))
              (ring_mat2 p q (ring_mul r w q') p')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_ADD; RING_SUB; RING_MUL;
               RING_MAT2_EQ; RING_0] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let QUATERNION_TWISTED_CENTRALIZER_CONJUGATE = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       z (x:B^2^2) (y:B^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ n = 2
       /\ ring_unit rk z /\ ~((?e. ring_unit rl e /\ algebra_norm (rk,rl) j e =
       z)) /\ x IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0 rl) (ring_1 rl) (j
       (z)) (ring_0 rl):B^2^2)) /\ y IN twisted_centralizer
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       ((ring_mat2 (ring_0 rl) (ring_1 rl) (j (z)) (ring_0 rl):B^2^2)) /\
       ring_matrix_trace rl x = ring_matrix_trace rl y /\ ring_matrix_det rl x
       = ring_matrix_det rl y
   ==> ?u. u IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0 rl) (ring_1 rl) (j
       (z)) (ring_0 rl):B^2^2)) /\ y = group_mul (general_linear_group
       rl:(B^2^2)group) u (group_mul (general_linear_group rl:(B^2^2)group) x
       (group_inv (general_linear_group rl:(B^2^2)group) u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC
   `ring_matrix_det rl (x:B^2^2) = ring_matrix_det rl (y:B^2^2)` THEN
  UNDISCH_TAC
   `ring_matrix_trace rl (x:B^2^2) = ring_matrix_trace rl (y:B^2^2)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_QUADRATIC) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`; `y:B^2^2`]
    CBDALG_QUATERNION_COORDS) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`; `x:B^2^2`]
    CBDALG_QUATERNION_COORDS) THEN
  ASM_REWRITE_TAC[] THEN
  (* The coordinates: the matrices stay variables (equations reversed), the
     traces and determinants are substituted in the two hypotheses.          *)
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `p:B` (X_CHOOSE_THEN `q:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
         (CONJUNCTS_THEN2 SUBST1_TAC
           (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))))))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (ASSUME_TAC o SYM)
         (CONJUNCTS_THEN2 SUBST1_TAC
           (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))))))) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->B) z IN ring_carrier rl /\ (s:B->B) (j z) = j z /\
    s p IN ring_carrier rl /\ s q IN ring_carrier rl /\
    s a IN ring_carrier rl /\ s b IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `w:B = (j:A->B) z` THEN
  (* The intertwiner u with y u = u x.                                       *)
  SUBGOAL_THEN
   `?u:B^2^2.
        u IN twisted_centralizer (general_linear_group rl)
               (ring_matrix_map (s:B->B))
               (ring_mat2 (ring_0 rl) (ring_1 rl) w (ring_0 rl)) /\
        u IN group_carrier(general_linear_group rl) /\
        ring_matrix_mul rl y u = ring_matrix_mul rl u x`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:B^2^2` THEN
    REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
                 GENERAL_LINEAR_GROUP)))] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term ((=) `u:B^2^2`)) (concl th))) THEN
    GROUP_TAC] THEN
  ASM_CASES_TAC
   `ring_sub rl a ((s:B->B) p) = ring_0 rl /\ ring_add rl b q = ring_0 rl`
  THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_sub rl ((s:B->B) a) p = ring_0 rl /\
      ring_add rl (s b) (s q) = ring_0 rl`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_sub rl a ((s:B->B) p) = ring_0 rl` THEN
      UNDISCH_TAC `ring_add rl b (q:B) = ring_0 rl` THEN
      DISCH_THEN(MP_TAC o AP_TERM `s:B->B`) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(MP_TAC o AP_TERM `s:B->B`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?q0:B. q0 IN ring_carrier rl /\ ~(q0 = ring_0 rl) /\
             ring_add rl (ring_mul rl q0 ((s:B->B) q))
                         (ring_mul rl q (s q0)) = ring_0 rl`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `q:B = ring_0 rl` THENL
       [EXISTS_TAC `ring_1 rl:B` THEN
        ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; RING_MUL_RZERO;
                     RING_MUL_LZERO; RING_ADD_LZERO; RING_0];
        ALL_TAC] THEN
      UNDISCH_TAC `~(!x:B. x IN ring_carrier rl ==> s x = x)` THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_mul rl (ring_sub rl x0 ((s:B->B) x0)) q:B` THEN
      SUBGOAL_THEN `(s:B->B) x0 IN ring_carrier rl` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL; RING_SUB] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                     RING_SUB; RING_SUB_EQ_0] THEN
        ASM_MESON_TAC[];
        MATCH_MP_TAC(RING_RULE
         `!r x x' q q':B.
              x IN ring_carrier r /\ x' IN ring_carrier r /\
              q IN ring_carrier r /\ q' IN ring_carrier r
              ==> ring_add r (ring_mul r (ring_mul r (ring_sub r x x') q) q')
                             (ring_mul r q (ring_mul r (ring_sub r x' x) q')) =
                  ring_0 r`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC
     `ring_mat2 (ring_0 rl) q0 (ring_mul rl w ((s:B->B) q0))
                (s(ring_0 rl)):B^2^2` THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `z:A`; `ring_0 rl:B`; `q0:B`]
      CBDALG_QUATERNION_IN_CENTRALIZER) THEN
    ASM_REWRITE_TAC[RING_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
    MATCH_MP_TAC CBDALG_RING_QUATERNION_INTERTWINE_CONJ THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mat2 (ring_sub rl a ((s:B->B) p)) (ring_add rl b q)
              (ring_mul rl w (s(ring_add rl b q)))
              (s(ring_sub rl a (s p))):B^2^2` THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`; `ring_sub rl a ((s:B->B) p)`;
                 `ring_add rl b q:B`] CBDALG_QUATERNION_IN_CENTRALIZER) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["x"; "y"] THEN
  MATCH_MP_TAC CBDALG_RING_QUATERNION_INTERTWINE THEN
  ASM_REWRITE_TAC[]);;

let CBDALG_FIELD_QUATERNION_HOMOGENEOUS_1 = prove
 (`!f u u' v v' w:A.
        field f /\ u IN ring_carrier f /\ u' IN ring_carrier f /\
        v IN ring_carrier f /\ v' IN ring_carrier f /\
        w IN ring_carrier f /\ ~(u = ring_0 f) /\ ~(u' = ring_0 f)
        ==> ring_sub f (ring_mul f u u') (ring_mul f v (ring_mul f w v')) =
            ring_mul f (ring_mul f u u')
             (ring_sub f (ring_1 f)
               (ring_mul f (ring_mul f v (ring_inv f u))
                  (ring_mul f w (ring_mul f v' (ring_inv f u')))))`,
  FIELD_TAC);;

let CBDALG_FIELD_QUATERNION_HOMOGENEOUS_2 = prove
 (`!f u u' v v' w:A.
        field f /\ u IN ring_carrier f /\ u' IN ring_carrier f /\
        v IN ring_carrier f /\ v' IN ring_carrier f /\
        w IN ring_carrier f /\ ~(v = ring_0 f) /\ ~(v' = ring_0 f)
        ==> ring_sub f (ring_mul f u u') (ring_mul f v (ring_mul f w v')) =
            ring_mul f (ring_mul f v v')
             (ring_sub f
               (ring_mul f (ring_mul f u (ring_inv f v))
                           (ring_mul f u' (ring_inv f v')))
               w)`,
  FIELD_TAC);;

let CBDALG_RING_QUATERNION_FORM_CLAUSES = prove
 (`!(r:B ring) v v' w.
        v IN ring_carrier r /\ v' IN ring_carrier r /\ w IN ring_carrier r
        ==> ring_sub r (ring_1 r) (ring_mul r v (ring_mul r w v')) =
            ring_sub r (ring_mul r (ring_1 r) (ring_1 r))
                       (ring_mul r v (ring_mul r w v')) /\
            ring_sub r (ring_mul r v v') w =
            ring_sub r (ring_mul r v v')
                       (ring_mul r (ring_1 r) (ring_mul r w (ring_1 r)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* The lower bound for the norm form of the quaternion algebra.              *)
let CBDALG_QUATERNION_NORM_LOWER_BOUND = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) z.
     local_cyclic_pair (rk,fk) (rl,fl) j s 2 /\ ring_unit rk z /\
     ~(?e. ring_unit rl e /\ algebra_norm (rk,rl) j e = z)
     ==> ?c. &0 < c /\
             !a b. a IN ring_carrier rl /\ b IN ring_carrier rl
                   ==> c * fl a pow 2 <=
                       fl(ring_sub rl (ring_mul rl a (s a))
                            (ring_mul rl b (ring_mul rl (j z) (s b)))) /\
                       c * fl b pow 2 <=
                       fl(ring_sub rl (ring_mul rl a (s a))
                            (ring_mul rl b (ring_mul rl (j z) (s b))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_QUADRATIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_TOPOLOGY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  ABBREV_TAC `w:B = (j:A->B) z` THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier rl` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN FIRST_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:B. a IN ring_carrier rl /\ b IN ring_carrier rl /\
            ~(a = ring_0 rl /\ b = ring_0 rl)
            ==> ~(ring_sub rl (ring_mul rl a (s a))
                    (ring_mul rl b (ring_mul rl w (s b))) = ring_0 rl)`
  (LABEL_TAC "aniso") THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[TAUT `a /\ b /\ ~c ==> ~d <=> a /\ b /\ d ==> c`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `z:A`; `a:B`; `b:B`]
      CBDALG_QUATERNION_ANISOTROPIC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rl:B ring`; `fl:B->real`;
    `\a b:B. ring_sub rl (ring_mul rl a ((s:B->B) a))
                         (ring_mul rl b (ring_mul rl w (s b)))`;
    `\v:B. ring_sub rl (ring_1 rl)
                       (ring_mul rl v (ring_mul rl w ((s:B->B) v)))`;
    `\v:B. ring_sub rl (ring_mul rl v ((s:B->B) v)) w`]
   CBDALG_LOCAL_FIELD_BINARY_FORM_LOWER_BOUND) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `!c:B. c IN ring_carrier rl
          ==> continuous_map (mtopology(absolute_value_metric rl fl),
                              mtopology(absolute_value_metric rl fl))
                             (\v:B. c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_CONST]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL) THEN
           ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_ID; RING_1; ETA_AX];
    REPEAT((MATCH_MP_TAC CONTINUOUS_MAP_RING_SUB ORELSE
            MATCH_MP_TAC CONTINUOUS_MAP_RING_MUL) THEN
           ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_ID; RING_1; ETA_AX];
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `v:B`; `(s:B->B) v`; `w:B`]
      CBDALG_RING_QUATERNION_FORM_CLAUSES) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    DISCH_TAC THEN
    REMOVE_THEN "aniso" (MP_TAC o SPECL [`ring_1 rl:B`; `v:B`]) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `v:B`; `(s:B->B) v`; `w:B`]
      CBDALG_RING_QUATERNION_FORM_CLAUSES) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    DISCH_TAC THEN
    REMOVE_THEN "aniso" (MP_TAC o SPECL [`v:B`; `ring_1 rl:B`]) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(s:B->B) a IN ring_carrier rl /\ s b IN ring_carrier rl`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    RING_CARRIER_TAC;
    MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:B->B) u IN ring_carrier rl /\ s v IN ring_carrier rl /\
      ring_unit rl u`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:B->B) (ring_mul rl v (ring_inv rl u)) =
      ring_mul rl (s v) (ring_inv rl (s u))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rl:B ring`; `u:B`; `(s:B->B) u`; `v:B`; `(s:B->B) v`;
                   `w:B`] CBDALG_FIELD_QUATERNION_HOMOGENEOUS_1) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_MUL o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN REWRITE_TAC[REAL_POW_2];
    MAP_EVERY X_GEN_TAC [`u:B`; `v:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:B->B) u IN ring_carrier rl /\ s v IN ring_carrier rl /\
      ring_unit rl v`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:B->B) (ring_mul rl u (ring_inv rl v)) =
      ring_mul rl (s u) (ring_inv rl (s v))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    MP_TAC(ISPECL [`rl:B ring`; `u:B`; `(s:B->B) u`; `v:B`; `(s:B->B) v`;
                   `w:B`] CBDALG_FIELD_QUATERNION_HOMOGENEOUS_2) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) ABSOLUTE_VALUE_MUL o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN RING_CARRIER_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN REWRITE_TAC[REAL_POW_2]]);;

let QUATERNION_TWISTED_CENTRALIZER_COMPACT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       z t. local_cyclic_pair (rk,fk) (rl,fl) j s n /\ n = 2 /\ ring_unit rk z
       /\ ~((?e. ring_unit rl e /\ algebra_norm (rk,rl) j e = z)) /\
       local_uniformizer rk t
   ==> compact_in (general_linear_topology rl (mtopology(absolute_value_metric
       rl fl)):(B^2^2)topology) {x | x IN twisted_centralizer
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       ((ring_mat2 (ring_0 rl) (ring_1 rl) (j (z)) (ring_0 rl):B^2^2)) /\
       (fl(ring_matrix_det rl x) = &1 \/ fl(ring_matrix_det rl x) = fl(j t))}
       /\ open_in (subtopology (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
       (twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0 rl) (ring_1 rl) (j
       (z)) (ring_0 rl):B^2^2)))) {x | x IN twisted_centralizer
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       ((ring_mat2 (ring_0 rl) (ring_1 rl) (j (z)) (ring_0 rl):B^2^2)) /\
       (fl(ring_matrix_det rl x) = &1 \/ fl(ring_matrix_det rl x) = fl(j t))}
       /\ (!x. x IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0 rl) (ring_1 rl) (j
       (z)) (ring_0 rl):B^2^2))
   ==> ?a y. ring_unit rk a /\ y IN twisted_centralizer (general_linear_group
       rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0
       rl) (ring_1 rl) (j (z)) (ring_0 rl):B^2^2)) /\ (fl(ring_matrix_det rl y)
       = &1 \/ fl(ring_matrix_det rl y) = fl(j t)) /\ x = ring_matrix_mul rl
       (ring_matrix_scalar rl (j a)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_QUADRATIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_TOPOLOGY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_FIELDS) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`]
    LOCAL_FIELD_ABSOLUTE_VALUE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `(t:A) IN ring_carrier rk` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    MATCH_MP_TAC LOCAL_UNIFORMIZER_UNIT THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `local_field_absolute_value (rk:A ring) fk` THEN
    SIMP_TAC[local_field_absolute_value];
    ALL_TAC] THEN
  (* The absolute value of rl on rk is a power of that of rk; only these
     two consequences are kept (the general fact would rewrite fl(j t)).     *)
  SUBGOAL_THEN
   `&0 < (fl:B->real) ((j:A->B) t) /\
    (!y:A. y IN ring_carrier rk /\ (fk y = &1 \/ fk y = fk t)
           ==> fl((j:A->B) y) = &1 \/ fl(j y) = fl(j t))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "win")) THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC o
      CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN
    X_GEN_TAC `y:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[RPOW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:A->B) z IN ring_carrier rl` ASSUME_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `h = twisted_centralizer (general_linear_group rl)
          (ring_matrix_map (s:B->B))
          (ring_mat2 (ring_0 rl) (ring_1 rl) ((j:A->B) z) (ring_0 rl))` THEN
  SUBGOAL_THEN
   `(h:B^2^2->bool) subgroup_of general_linear_group rl /\
    closed_in (general_linear_topology rl
                (mtopology(absolute_value_metric rl fl))) h`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_GL2) THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `z:A`] CBDALG_QUATERNION_BETA) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`]
    CBDALG_QUATERNION_NORM_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `mm = &1 + (&1 + (fl:B->real) ((j:A->B) t)) * inv cc` THEN
  ABBREV_TAC `cm = &1 + (fl:B->real) ((j:A->B) z)` THEN
  MP_TAC(ISPECL
   [`rl:B ring`; `fl:B->real`; `h:B^2^2->bool`; `(fl:B->real) ((j:A->B) t)`;
    `mm * cm:real`] CBDALG_GL2_WINDOW_COMPACT_OPEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `x:B^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    EXPAND_TAC "h" THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `z:A`; `x:B^2^2`]
      CBDALG_QUATERNION_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:B` (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:B`; `b:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `cc:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `ring_matrix_det rl (x:B^2^2)`)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 <= (fl:B->real) a /\ &0 <= fl b /\ &0 <= fl((j:A->B) z) /\
      fl((s:B->B) a) = fl a /\ fl(s b) = fl b /\
      s a IN ring_carrier rl /\ s b IN ring_carrier rl`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `rl:B ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(fl:B->real) a <= mm /\ fl b <= mm` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "mm" THEN CONJ_TAC THEN
      MATCH_MP_TAC CBDALG_REAL_SQUARE_BOUND THEN
      ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`mm:real`; `cm:real`; `(fl:B->real) ((j:A->B) z)`;
                   `(fl:B->real) a`; `(fl:B->real) b`]
      CBDALG_REAL_ENTRY_BOUND) THEN
    MP_TAC(ISPECL [`mm:real`; `cm:real`; `(fl:B->real) ((j:A->B) z)`;
                   `(fl:B->real) b`; `(fl:B->real) a`]
      CBDALG_REAL_ENTRY_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(ANTS_TAC THENL
     [EXPAND_TAC "cm" THEN ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  (* Scaling into the window by the centre.                                  *)
  X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `2`; `z:A`; `x:B^2^2`]
    QUATERNION_TWISTED_CENTRALIZER_ELLIPTIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `b1:A`
   (STRIP_ASSUME_TAC o (fun th ->
      CONJ (el 1 (CONJUNCTS th)) (el 3 (CONJUNCTS th)))))) THEN
  SUBGOAL_THEN `(b1:A) IN ring_carrier rk /\ ~(b1 = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (b1:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t:A`; `b1:A`]
    CBDALG_LOCAL_FIELD_SQUARE_WINDOW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ABBREV_TAC
   `xx:A = ring_mul rk (ring_pow rk (ring_inv rk a) 2) b1` THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier rk` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_IN_CARRIER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv rk (a:A) IN ring_carrier rk /\ (xx:A) IN ring_carrier rk`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "xx" THEN ASM_SIMP_TAC[RING_INV; RING_MUL; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit rl ((j:A->B) a) /\ j a IN ring_carrier rl /\
    (s:B->B) (j a) = j a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B^2^2) IN group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B^2^2) IN h` THEN
    UNDISCH_TAC `(h:B^2^2->bool) subgroup_of general_linear_group rl` THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `(j:A->B) a`; `x:B^2^2`]
    CBDALG_GL2_SCALAR_SCALE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mul rl (ring_pow rl (ring_inv rl ((j:A->B) a)) 2) (j b1) =
    j(xx:A)`
  ASSUME_TAC THENL
   [UNDISCH_THEN
     `ring_mul rk (ring_pow rk (ring_inv rk a) 2) b1:A = xx`
     (SUBST1_TAC o SYM) THEN
    CBDALG_HOM_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
    ASM_SIMP_TAC[RING_POW; RING_INV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`a:A`;
    `ring_matrix_mul rl (ring_matrix_scalar rl (ring_inv rl ((j:A->B) a)))
                        x:B^2^2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                   `h:B^2^2->bool`] IN_SUBGROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP))] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "h" THEN
    MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                   `j:A->B`; `s:B->B`; `z:A`; `ring_inv rl ((j:A->B) a)`;
                   `ring_0 rl:B`] CBDALG_QUATERNION_IN_CENTRALIZER) THEN
    CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
    SUBGOAL_THEN
     `ring_inv rl ((j:A->B) a) IN ring_carrier rl /\
      ~(ring_inv rl (j a) = ring_0 rl)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`rl:B ring`; `(j:A->B) a`] RING_UNIT_INV) THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_MATRIX_SCALAR_EQ_MAT2];
    USE_THEN "win" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

let CBDALG_FIELD_EMBED_SQUARE_CASES = prove
 (`!f t y:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        t IN ring_carrier f /\ y IN ring_carrier f /\
        ring_mul f t t = ring_pow f y 2
        ==> t = y \/ t = ring_neg f y`,
  FIELD_TAC);;

let CBDALG_FIELD_EMBED_NEG_EQ = prove
 (`!f t:A.
        field f /\ ~(ring_char f divides 2) /\ ~(ring_char f divides 4) /\
        t IN ring_carrier f /\ ring_neg f t = t
        ==> t = ring_0 f`,
  FIELD_TAC);;

let CBDALG_FIELD_EMBED_NONSQUARE_1 = prove
 (`!f d0 disc e:A.
        field f /\ d0 IN ring_carrier f /\ disc IN ring_carrier f /\
        e IN ring_carrier f /\ ~(d0 = ring_0 f) /\
        ring_pow f e 2 = ring_mul f disc d0
        ==> disc = ring_mul f d0
                    (ring_pow f (ring_mul f e (ring_inv f d0)) 2)`,
  FIELD_TAC);;

let CBDALG_FIELD_EMBED_NONSQUARE_2 = prove
 (`!f d0 disc e:A.
        field f /\ d0 IN ring_carrier f /\ disc IN ring_carrier f /\
        e IN ring_carrier f /\ ~(d0 = ring_0 f) /\
        ring_pow f e 2 = ring_mul f d0 (ring_mul f disc d0)
        ==> ring_pow f (ring_mul f e (ring_inv f d0)) 2 = disc`,
  FIELD_TAC);;

let CBDALG_FIELD_EMBED_CORE = prove
 (`!f d0 disc z n0 n1 u v:A.
        field f /\ d0 IN ring_carrier f /\ disc IN ring_carrier f /\
        z IN ring_carrier f /\ n0 IN ring_carrier f /\
        n1 IN ring_carrier f /\ u IN ring_carrier f /\ v IN ring_carrier f /\
        ~(d0 = ring_0 f) /\ ~(v = ring_0 f) /\ ~(n0 = ring_0 f) /\
        z = ring_mul f n0 n1 /\
        n1 = ring_sub f (ring_pow f u 2)
                        (ring_mul f (ring_mul f disc d0) (ring_pow f v 2))
        ==> disc =
            ring_add f
             (ring_mul f d0
               (ring_pow f (ring_mul f u (ring_inv f (ring_mul f v d0))) 2))
             (ring_mul f z
               (ring_mul f (ring_neg f d0)
                 (ring_inv f
                   (ring_mul f n0 (ring_pow f (ring_mul f v d0) 2)))))`,
  FIELD_TAC);;

let CBDALG_FIELD_EMBED_FINAL = prove
 (`!f tt a1 th d0 dl b1 b1' w:A.
        field f /\ ~(ring_char f divides 2) /\ ~(ring_char f divides 4) /\
        tt IN ring_carrier f /\ a1 IN ring_carrier f /\
        th IN ring_carrier f /\ d0 IN ring_carrier f /\
        dl IN ring_carrier f /\ b1 IN ring_carrier f /\
        b1' IN ring_carrier f /\ w IN ring_carrier f /\
        ring_mul f th th = d0 /\
        ring_sub f (ring_pow f tt 2) (ring_mul f (ring_of_num f 4) dl) =
        ring_add f (ring_mul f d0 (ring_pow f a1 2))
                   (ring_mul f w (ring_mul f b1 b1'))
        ==> ring_add f
             (ring_mul f (ring_add f tt (ring_mul f a1 th))
                         (ring_inv f (ring_of_num f 2)))
             (ring_mul f (ring_add f tt (ring_mul f a1 (ring_neg f th)))
                         (ring_inv f (ring_of_num f 2))) = tt /\
            ring_sub f
             (ring_mul f
               (ring_mul f (ring_add f tt (ring_mul f a1 th))
                           (ring_inv f (ring_of_num f 2)))
               (ring_mul f (ring_add f tt (ring_mul f a1 (ring_neg f th)))
                           (ring_inv f (ring_of_num f 2))))
             (ring_mul f
               (ring_mul f b1 (ring_inv f (ring_of_num f 2)))
               (ring_mul f w
                 (ring_mul f b1' (ring_inv f (ring_of_num f 2))))) = dl`,
  FIELD_TAC);;

let CBDALG_RING_EMBED_FORM = prove
 (`!(r:B ring) x y th d0.
        x IN ring_carrier r /\ y IN ring_carrier r /\
        th IN ring_carrier r /\ d0 IN ring_carrier r /\
        ring_mul r th th = d0
        ==> ring_mul r (ring_add r x (ring_mul r y th))
                       (ring_add r x (ring_mul r y (ring_neg r th))) =
            ring_sub r (ring_pow r x 2) (ring_mul r d0 (ring_pow r y 2)) /\
            ring_mul r th (ring_neg r th) = ring_neg r d0`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let QUATERNION_TWISTED_CENTRALIZER_EMBED = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
       z (c:A^2^2). local_cyclic_pair (rk,fk) (rl,fl) j s n /\ n = 2 /\
       ring_unit rk z /\ ~((?e. ring_unit rl e /\ algebra_norm (rk,rl) j e =
       z)) /\ c IN group_carrier(general_linear_group rk:(A^2^2)group) /\ ~(?x.
       x IN ring_carrier rk /\ ring_pow rk x 2 = ring_sub rk (ring_pow rk
       (ring_matrix_trace rk (c)) 2) (ring_mul rk (ring_of_num rk 4)
       (ring_matrix_det rk (c))))
   ==> ?y. y IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) ((ring_mat2 (ring_0 rl) (ring_1 rl) (j
       (z)) (ring_0 rl):B^2^2)) /\ ring_matrix_trace rl y = j(ring_matrix_trace
       rk c) /\ ring_matrix_det rl y = j(ring_matrix_det rk c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_ALGEBRA) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDALG_PAIR_QUADRATIC) THEN
  CBDALG_HOM_TAC `ring_homomorphism (rl,rl) (s:B->B)` THEN
  CBDALG_HOM_TAC `ring_homomorphism (rk,rl) (j:A->B)` THEN
  MP_TAC(ISPEC `rl:B ring` CBDALG_RING_CHAR0_NOT_DIVIDES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `local_field (rk:A ring)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP LOCAL_CYCLIC_PAIR_FIELDS) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o MATCH_MP LOCAL_FIELD_ABSOLUTE_VALUE_TOPOLOGY) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:A) IN ring_carrier rk /\ ~(z = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (z:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  (* Trace, determinant and discriminant of c.                               *)
  SUBGOAL_THEN
   `ring_matrix_trace rk (c:A^2^2) IN ring_carrier rk /\
    ring_matrix_det rk c IN ring_carrier rk /\
    ~(ring_matrix_det rk c = ring_0 rk)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN
    UNDISCH_TAC `(c:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `tc:A = ring_matrix_trace rk (c:A^2^2)` THEN
  ABBREV_TAC `dc:A = ring_matrix_det rk (c:A^2^2)` THEN
  ABBREV_TAC
   `disc:A = ring_sub rk (ring_pow rk tc 2)
                         (ring_mul rk (ring_of_num rk 4) dc)` THEN
  SUBGOAL_THEN `(disc:A) IN ring_carrier rk` ASSUME_TAC THENL
   [EXPAND_TAC "disc" THEN
    ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL; RING_OF_NUM];
    ALL_TAC] THEN
  (* An element th of rl with s(th) = -th, and its square D0 in rk.          *)
  UNDISCH_TAC `~(!x:B. x IN ring_carrier rl ==> s x = x)` THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `th:B = ring_sub rl x0 ((s:B->B) x0)` THEN
  SUBGOAL_THEN
   `(th:B) IN ring_carrier rl /\ ~(th = ring_0 rl) /\
    (s:B->B) th = ring_neg rl th`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN
    SUBGOAL_THEN `(s:B->B) x0 IN ring_carrier rl` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0; RING_NEG_SUB] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d0:A. d0 IN ring_carrier rk /\ ring_mul rl th th = (j:A->B) d0`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_SIMP_TAC[RING_MUL; RING_NEG; RING_MUL_LNEG; RING_MUL_RNEG;
                 RING_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(d0:A = ring_0 rk) /\
    ~(?e:A. e IN ring_carrier rk /\ ring_pow rk e 2 = d0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `ring_mul rl th th = (j:A->B) (ring_0 rk)` THEN
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
      DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`rl:B ring`; `th:B`; `(j:A->B) e`]
        CBDALG_FIELD_EMBED_SQUARE_CASES) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rand(concl th) = `d0:A`)) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL [`rl:B ring`; `th:B`] CBDALG_FIELD_EMBED_NEG_EQ) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `ring_neg rl (th:B)`)) THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_SIMP_TAC[RING_NEG]];
    ALL_TAC] THEN
  (* Norm values: the N in rk with j N = e s(e) for some e in rl.            *)
  ABBREV_TAC
   `nv = \n:A. ?e:B. e IN ring_carrier rl /\
                     (j:A->B) n = ring_mul rl e (s e)` THEN
  SUBGOAL_THEN `~((nv:A->bool) z)` ASSUME_TAC THENL
   [EXPAND_TAC "nv" THEN
    DISCH_THEN(X_CHOOSE_THEN `e:B` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC
     `~(?e. ring_unit rl e /\ algebra_norm (rk,rl) (j:A->B) e = z)` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `e:B` THEN
    SUBGOAL_THEN `~(e:B = ring_0 rl)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `(j:A->B) z = ring_mul rl (ring_0 rl) (s (ring_0 rl))` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT] THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `rl:B ring`; `j:A->B`;
      `algebra_norm (rk,rl) (j:A->B) e`; `z:A`]
     RING_MONOMORPHISM_INJECTIVE_EQ) THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!m n:A. m IN ring_carrier rk /\ n IN ring_carrier rk /\ nv m /\ nv n
             ==> nv(ring_mul rk m n)) /\
    (!n:A. n IN ring_carrier rk /\ ~(n = ring_0 rk) /\ nv n
           ==> nv(ring_inv rk n)) /\
    (!e:A. e IN ring_carrier rk ==> nv(ring_pow rk e 2)) /\
    (!x y:A. x IN ring_carrier rk /\ y IN ring_carrier rk
             ==> nv(ring_sub rk (ring_pow rk x 2)
                                (ring_mul rk d0 (ring_pow rk y 2)))) /\
    nv(ring_neg rk d0) /\ nv(ring_0 rk)`
  (fun th -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
     (zip ["nvmul"; "nvinv"; "nvsq"; "nvform"; "nvneg"; "nv0"]
          (CONJUNCTS th))) THENL
   [EXPAND_TAC "nv" THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN `e1:B` STRIP_ASSUME_TAC)
         (X_CHOOSE_THEN `e2:B` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_mul rl e1 e2:B` THEN
      SUBGOAL_THEN
       `(s:B->B) e1 IN ring_carrier rl /\ s e2 IN ring_carrier rl`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a a' b b':B.
            a IN ring_carrier r /\ a' IN ring_carrier r /\
            b IN ring_carrier r /\ b' IN ring_carrier r
            ==> ring_mul r (ring_mul r a a') (ring_mul r b b') =
                ring_mul r (ring_mul r a b) (ring_mul r a' b')`) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `nn:A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `e1:B` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `ring_inv rl e1:B` THEN
      SUBGOAL_THEN `ring_unit rk (nn:A)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      SUBGOAL_THEN `~(e1:B = ring_0 rl)` ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC
         `(j:A->B) nn = ring_mul rl (ring_0 rl) (s (ring_0 rl))` THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_0];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_unit rl (e1:B)` ASSUME_TAC THENL
       [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV] THEN
      MATCH_MP_TAC RING_INV_MUL THEN ASM_SIMP_TAC[];
      X_GEN_TAC `e:A` THEN DISCH_TAC THEN EXISTS_TAC `(j:A->B) e` THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC(RING_RULE
       `!r a:B. a IN ring_carrier r ==> ring_pow r a 2 = ring_mul r a a`) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
      EXISTS_TAC
       `ring_add rl ((j:A->B) x) (ring_mul rl (j y) th)` THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW; RING_SUB] THEN
      CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`rl:B ring`; `(j:A->B) x`; `(j:A->B) y`; `th:B`;
                     `(j:A->B) d0`] CBDALG_RING_EMBED_FORM) THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `th:B` THEN ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL [`rl:B ring`; `(j:A->B) d0`; `(j:A->B) d0`; `th:B`;
                     `(j:A->B) d0`] CBDALG_RING_EMBED_FORM) THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `ring_0 rl:B` THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_LZERO]];
    ALL_TAC] THEN
  (* The core: disc = D0 a1^2 + z N with N a norm value.                     *)
  SUBGOAL_THEN
   `?a1 nn:A. a1 IN ring_carrier rk /\ nn IN ring_carrier rk /\ nv nn /\
             disc = ring_add rk (ring_mul rk d0 (ring_pow rk a1 2))
                                (ring_mul rk z nn)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC
     `?e:A. e IN ring_carrier rk /\
            disc = ring_mul rk d0 (ring_pow rk e 2)`
    THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`e:A`; `ring_0 rk:A`] THEN
      ASM_SIMP_TAC[RING_0; RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL;
                   RING_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul rk disc d0:A IN ring_carrier rk` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(?e:A. e IN ring_carrier rk /\
              ring_pow rk e 2 = ring_mul rk disc d0) /\
      ~(?e:A. e IN ring_carrier rk /\
              ring_pow rk e 2 = ring_mul rk d0 (ring_mul rk disc d0))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THENL
       [UNDISCH_TAC
         `~(?e:A. e IN ring_carrier rk /\
                  disc = ring_mul rk d0 (ring_pow rk e 2))` THEN
        REWRITE_TAC[] THEN
        EXISTS_TAC `ring_mul rk e (ring_inv rk d0):A` THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
        MATCH_MP_TAC CBDALG_FIELD_EMBED_NONSQUARE_1 THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `~(?x:A. x IN ring_carrier rk /\ ring_pow rk x 2 = disc)` THEN
        REWRITE_TAC[] THEN
        EXISTS_TAC `ring_mul rk e (ring_inv rk d0):A` THEN
        ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
        MATCH_MP_TAC CBDALG_FIELD_EMBED_NONSQUARE_2 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rk:A ring`; `d0:A`; `ring_mul rk disc d0:A`]
      CBDALG_LOCAL_QUADRATIC_NORM_GROUPS_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `z:A`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`rk:A ring`; `d0:A`] CBDALG_QUADRATIC_RING_NORM_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`rk:A ring`; `ring_mul rk disc d0:A`]
      CBDALG_QUADRATIC_RING_NORM_GROUP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    (* The equations for n0, n1 and z are kept reversed: they are used
       through EXPAND_TAC only.                                              *)
    DISCH_THEN(X_CHOOSE_THEN `n0:A` (X_CHOOSE_THEN `n1:A`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A`
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (ASSUME_TAC o SYM))))))
       (CONJUNCTS_THEN2
         (CONJUNCTS_THEN2 ASSUME_TAC
           (X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
             (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
               (ASSUME_TAC o SYM))))))
         (ASSUME_TAC o SYM))))) THEN
    SUBGOAL_THEN `(n0:A) IN ring_carrier rk /\ (n1:A) IN ring_carrier rk`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["n0"; "n1"] THEN
      ASM_SIMP_TAC[RING_SUB; RING_POW; RING_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(nv:A->bool) n0` ASSUME_TAC THENL
     [EXPAND_TAC "n0" THEN USE_THEN "nvform" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(v:A = ring_0 rk)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~((nv:A->bool) z)` THEN REWRITE_TAC[] THEN
      EXPAND_TAC "z" THEN USE_THEN "nvmul" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "n1" THEN
      MP_TAC(ISPECL [`rk:A ring`; `ring_mul rk disc d0:A`]
        CBDALG_RING_NORM_FORM_CLAUSES) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `u:A` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "nvsq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul rk n0 (ring_pow rk (ring_mul rk v d0) 2):A IN
      ring_carrier rk /\
      ~(ring_mul rk n0 (ring_pow rk (ring_mul rk v d0) 2):A = ring_0 rk) /\
      (nv:A->bool) (ring_mul rk n0 (ring_pow rk (ring_mul rk v d0) 2))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MUL; RING_POW];
        ASM_SIMP_TAC[RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0;
                     FIELD_IMP_INTEGRAL_DOMAIN; FIELD_POW_EQ_0];
        USE_THEN "nvmul" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
        USE_THEN "nvsq" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_MUL]];
      ALL_TAC] THEN
    ABBREV_TAC
     `m0:A = ring_mul rk n0 (ring_pow rk (ring_mul rk v d0) 2)` THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul rk u (ring_inv rk (ring_mul rk v d0)):A`;
      `ring_mul rk (ring_neg rk d0) (ring_inv rk m0):A`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV];
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_NEG];
      USE_THEN "nvmul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_INV; RING_NEG] THEN
      USE_THEN "nvinv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "m0" THEN
      MATCH_MP_TAC CBDALG_FIELD_EMBED_CORE THEN
      EXISTS_TAC `n1:A` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The element of the quaternion group.                                    *)
  UNDISCH_TAC `(nv:A->bool) nn` THEN EXPAND_TAC "nv" THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `hf:B = ring_inv rl (ring_of_num rl 2)` THEN
  SUBGOAL_THEN `(hf:B) IN ring_carrier rl /\ (s:B->B) hf = hf`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "hf" THEN SIMP_TAC[RING_INV; RING_OF_NUM] THEN
    SUBGOAL_THEN `ring_unit rl (ring_of_num rl 2:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(j:A->B) tc IN ring_carrier rl /\ j a1 IN ring_carrier rl /\
    (s:B->B) b1 IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add rl ((j:A->B) tc) (ring_mul rl (j a1) th) IN ring_carrier rl`
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  (* al and be, with their conjugates (before the abbreviations, which
     would fold the expressions back).                                       *)
  SUBGOAL_THEN
   `ring_mul rl (ring_add rl ((j:A->B) tc) (ring_mul rl (j a1) th)) hf IN
    ring_carrier rl /\
    ring_mul rl b1 hf IN ring_carrier rl /\
    (s:B->B) (ring_mul rl (ring_add rl (j tc) (ring_mul rl (j a1) th)) hf) =
    ring_mul rl (ring_add rl (j tc)
                   (ring_mul rl (j a1) (ring_neg rl th))) hf /\
    s (ring_mul rl b1 hf) = ring_mul rl (s b1) hf`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [RING_CARRIER_TAC;
      RING_CARRIER_TAC;
      ASM_SIMP_TAC[RING_ADD; RING_MUL];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `al:B = ring_mul rl (ring_add rl ((j:A->B) tc) (ring_mul rl (j a1) th))
                       hf` THEN
  ABBREV_TAC `be:B = ring_mul rl b1 hf` THEN
  MP_TAC(ISPECL
   [`rl:B ring`; `(j:A->B) tc`; `(j:A->B) a1`; `th:B`; `(j:A->B) d0`;
    `(j:A->B) dc`; `b1:B`; `(s:B->B) b1`; `(j:A->B) z`]
   CBDALG_FIELD_EMBED_FINAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC
     `disc:A = ring_add rk (ring_mul rk d0 (ring_pow rk a1 2))
                           (ring_mul rk z nn)` THEN
    EXPAND_TAC "disc" THEN DISCH_THEN(MP_TAC o AP_TERM `j:A->B`) THEN
    ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_MUL; RING_POW; RING_OF_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `(s:B->B) al`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `(s:B->B) be`)) THEN
  STRIP_TAC THEN
  EXISTS_TAC
   `ring_mat2 al be (ring_mul rl ((j:A->B) z) ((s:B->B) be)) (s al):B^2^2` THEN
  SUBGOAL_THEN
   `(s:B->B) al IN ring_carrier rl /\ s be IN ring_carrier rl /\
    (j:A->B) z IN ring_carrier rl`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_MUL] THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`;
                 `j:A->B`; `s:B->B`; `z:A`; `al:B`; `be:B`]
    CBDALG_QUATERNION_IN_CENTRALIZER) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  UNDISCH_TAC
   `ring_sub rl (ring_mul rl (ring_0 rl) ((s:B->B) (ring_0 rl)))
      (ring_mul rl (ring_0 rl)
         (ring_mul rl ((j:A->B) z) (s (ring_0 rl)))) = j(dc:A)` THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_MUL; RING_0;
               RING_SUB_REFL] THEN
  DISCH_THEN(MP_TAC o SYM) THEN ASM_SIMP_TAC[]);;

the_interface := cbd_bad_quat_saved_interface;;
type_invention_error := cbd_bad_quat_saved_tie;;
