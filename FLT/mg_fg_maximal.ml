(* ========================================================================= *)
(* RINGS THAT ARE FINITELY GENERATED MODULES OVER THE INTEGERS: THE RESIDUE  *)
(* FIELDS AT THEIR MAXIMAL IDEALS, AND THE PRIME TORSION AT A MAXIMAL IDEAL. *)
(*                                                                           *)
(* A ring r is a finitely generated module over the integers when            *)
(*   finitely_generated_module integer_ring                                  *)
(*     (algebra_module (integer_ring,r) (ring_of_int r))                     *)
(* holds (the additive group of r with n . x = ring_of_int r n * x).         *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  FIELD_FINITELY_GENERATED_INTEGER_MODULE_CHAR: a field that is a finitely *)
(*     generated module over the integers has prime characteristic. Proof:   *)
(*     in characteristic 0 the field k is 2 k, so by the determinant trick   *)
(*     (MODULE_DETERMINANT_TRICK of Library/modules.ml) an odd integer kills *)
(*     k, in particular its 1.                                               *)
(*  FINITE_RING_FINITELY_GENERATED_INTEGER_MODULE: such a ring of            *)
(*     characteristic other than 0 is finite (it is a finitely generated     *)
(*     module over the integers modulo its characteristic), and              *)
(*     FINITE_FIELD_FINITELY_GENERATED_INTEGER_MODULE: such a field is       *)
(*     finite.                                                               *)
(*  FINITELY_GENERATED_INTEGER_MODULE_RING_EPIMORPHIC_IMAGE: the property    *)
(*     passes to the image of a ring epimorphism;                            *)
(*     FINITELY_GENERATED_INTEGER_MODULE_OF_RING_OF_INT_SURJECTIVE and       *)
(*     FINITELY_GENERATED_INTEGER_MODULE_SUBRING_GENERATED_RING_OF_INT: a    *)
(*     ring of integer multiples of 1 has it, and so has a subring generated *)
(*     by integer multiples of 1.                                            *)
(*  MAXIMAL_IDEAL_FINITELY_GENERATED_INTEGER_MODULE_CHAR, _FINITE, _PRIME:   *)
(*     a ring that is a finitely generated module over the integers has no   *)
(*     maximal ideal with residue field of characteristic 0: the residue     *)
(*     field at a maximal ideal m has prime characteristic p, is finite, and *)
(*     ring_of_num r p lies in m.                                            *)
(*  MAXIMAL_IDEAL_EPIMORPHISM_FINITELY_GENERATED_INTEGER_MODULE_CHAR: the    *)
(*     form for a ring epimorphism f from r onto such a ring: a maximal      *)
(*     ideal of r that contains the kernel of f has a residue field of prime *)
(*     characteristic; and MAXIMAL_IDEAL_HOMOMORPHISM_FINITELY_GENERATED_    *)
(*     INTEGER_MODULE_CHAR: the same for a ring homomorphism whose image is  *)
(*     such a ring.                                                          *)
(*  MODULE_MAXIMAL_IDEAL_TORSION_EQ_ID: in a module over r an element killed *)
(*     by a maximal ideal m and by one element outside m is the identity.    *)
(*  MODULE_MAXIMAL_IDEAL_TORSION_PRIME_POW: let the action of r on a module  *)
(*     factor through a ring epimorphism onto a finitely generated module    *)
(*     over the integers, m a maximal ideal of r and q a number that is a    *)
(*     unit modulo m. Then every element killed by m is killed by a prime    *)
(*     other than q: the characteristic of r / m if m contains the kernel,   *)
(*     and otherwise the element is the identity.                            *)
(*                                                                           *)
(* The file needs library files only.                                        *)
(* The text is priority-robust (num on top, then real, then int); the        *)
(* interface and type_invention_error are restored at the end.               *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 14 theorems of this file are kept.   *)

let mg_fg_maximal_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/modules.ml";;
type_invention_error := true;;

let mg_fg_maximal_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The module of a ring over the integers, and rings of integer multiples of *)
(* 1.                                                                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_ALGEBRA_MODULE_RING_OF_INT = prove
 (`!r:A ring.
        module integer_ring (algebra_module (integer_ring,r) (ring_of_int r))`,
  GEN_TAC THEN MATCH_MP_TAC MODULE_ALGEBRA_MODULE THEN
  REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT]);;

let FINITELY_GENERATED_INTEGER_MODULE_OF_RING_OF_INT_SURJECTIVE = prove
 (`!r:A ring.
        (!x. x IN ring_carrier r ==> ?n. x = ring_of_int r n)
        ==> finitely_generated_module integer_ring
             (algebra_module (integer_ring,r) (ring_of_int r))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[algebra_module; finitely_generated_module;
              RING_ADDITIVE_GROUP] THEN
  EXISTS_TAC `{ring_1 (r:A ring)}` THEN
  REWRITE_TAC[FINITE_SING; SING_SUBSET; RING_1] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SPAN_SUBSET o lhand o snd) THEN
    REWRITE_TAC[REWRITE_RULE[algebra_module]
                 MODULE_ALGEBRA_MODULE_RING_OF_INT; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
  SUBGOAL_THEN
   `ring_of_int (r:A ring) n = ring_mul r (ring_of_int r n) (ring_1 r)`
  SUBST1_TAC THENL
   [SIMP_TAC[RING_MUL_RID; RING_OF_INT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `(ring_additive_group (r:A ring),
      (\a x. ring_mul r (ring_of_int r a) x))`;
    `{ring_1 (r:A ring)}`] SUBMODULE_MODULE_SPAN) THEN
  REWRITE_TAC[REWRITE_RULE[algebra_module] MODULE_ALGEBRA_MODULE_RING_OF_INT;
              submodule] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP; SING_SUBSET; IN_SING; RING_1]);;

let FINITELY_GENERATED_INTEGER_MODULE_SUBRING_GENERATED_RING_OF_INT = prove
 (`!(r:A ring) s.
        (!x. x IN ring_carrier r /\ x IN s ==> ?n. x = ring_of_int r n)
        ==> finitely_generated_module integer_ring
             (algebra_module (integer_ring,subring_generated r s)
                             (ring_of_int (subring_generated r s)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITELY_GENERATED_INTEGER_MODULE_OF_RING_OF_INT_SURJECTIVE THEN
  REWRITE_TAC[RING_OF_INT_SUBRING_GENERATED] THEN
  MATCH_MP_TAC SUBRING_GENERATED_INDUCT THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[RING_OF_INT_0];
    MESON_TAC[RING_OF_INT_1];
    MESON_TAC[RING_OF_INT_NEG];
    MESON_TAC[RING_OF_INT_ADD];
    MESON_TAC[RING_OF_INT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The image of a ring epimorphism.                                          *)
(* ------------------------------------------------------------------------- *)

let FINITELY_GENERATED_INTEGER_MODULE_RING_EPIMORPHIC_IMAGE = prove
 (`!(r:A ring) (r':B ring) f.
        ring_epimorphism (r,r') f /\
        finitely_generated_module integer_ring
          (algebra_module (integer_ring,r) (ring_of_int r))
        ==> finitely_generated_module integer_ring
             (algebra_module (integer_ring,r') (ring_of_int r'))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `algebra_module (integer_ring,r) (ring_of_int (r:A ring))`;
    `algebra_module (integer_ring,r') (ring_of_int (r':B ring))`;
    `f:A->B`] FINITELY_GENERATED_MODULE_EPIMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[MODULE_ALGEBRA_MODULE_RING_OF_INT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_epimorphism]) THEN
  REWRITE_TAC[algebra_module; module_epimorphism; module_homomorphism;
              group_epimorphism; RING_ADDITIVE_GROUP] THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th; RING_OF_INT;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]));;

(* ------------------------------------------------------------------------- *)
(* A field that is a finitely generated module over the integers has prime   *)
(* characteristic: in characteristic 0 it is 2 k, and the determinant trick  *)
(* gives an odd integer a with a k = 0, so a = 0.                            *)
(* ------------------------------------------------------------------------- *)

let FIELD_FINITELY_GENERATED_INTEGER_MODULE_CHAR = prove
 (`!k:A ring.
        field k /\
        finitely_generated_module integer_ring
          (algebra_module (integer_ring,k) (ring_of_int k))
        ==> prime (ring_char k)`,
  GEN_TAC THEN REWRITE_TAC[algebra_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_DOMAIN_CHAR o
    MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_of_int (k:A ring) (&2) = ring_0 k)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INT_EQ_0;
                    INTEGER_RULE `&0 divides x <=> x:int = &0`] THEN
    CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `ring_additive_group (k:A ring)`;
    `\a x. ring_mul (k:A ring) (ring_of_int k a) x`;
    `{n:int | &2 divides n}`] MODULE_DETERMINANT_TRICK) THEN
  ASM_REWRITE_TAC[REWRITE_RULE[algebra_module]
                   MODULE_ALGEBRA_MODULE_RING_OF_INT] THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ring_ideal; INTEGER_RING; SUBSET_UNIV; IN_ELIM_THM;
                  IN_UNIV] THEN
      SPEC_TAC(`&2:int`,`d:int`) THEN GEN_TAC THEN
      REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    REWRITE_TAC[module_ideal_product; RING_ADDITIVE_GROUP] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) MODULE_SPAN_SUBSET o
        lhand o snd) THEN
      REWRITE_TAC[REWRITE_RULE[algebra_module]
                   MODULE_ALGEBRA_MODULE_RING_OF_INT; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_GSPEC;
                IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[RING_MUL; RING_OF_INT]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`&2:int`;
      `ring_mul k (ring_inv k (ring_of_int k (&2))) (y:A)`] THEN
    REWRITE_TAC[INTEGER_RULE `(x:int) divides x`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV; RING_OF_INT; RING_MUL_ASSOC;
                 FIELD_MUL_RINV; RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` MP_TAC) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP; IN_ELIM_THM; ring_sub; INTEGER_RING;
              IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (MP_TAC o SPEC `ring_1 (k:A ring)`)) THEN
  SIMP_TAC[RING_1; RING_MUL_RID; RING_OF_INT] THEN
  ASM_REWRITE_TAC[RING_OF_INT_EQ_0;
                  INTEGER_RULE `&0 divides x <=> x:int = &0`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Maximal ideals: the residue field is a finitely generated module over the *)
(* integers, so it has prime characteristic p and is finite, and p lies in   *)
(* the ideal.                                                                *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_IDEAL_FINITELY_GENERATED_INTEGER_MODULE_CHAR = prove
 (`!(r:A ring) m.
        finitely_generated_module integer_ring
          (algebra_module (integer_ring,r) (ring_of_int r)) /\
        maximal_ideal r m
        ==> prime (ring_char (quotient_ring r m))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MATCH_MP_TAC FIELD_FINITELY_GENERATED_INTEGER_MODULE_CHAR THEN
  ASM_SIMP_TAC[FIELD_QUOTIENT_RING] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_ring r (m:A->bool)`; `ring_coset r (m:A->bool)`]
   FINITELY_GENERATED_INTEGER_MODULE_RING_EPIMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[RING_EPIMORPHISM_RING_COSET]);;

(* ------------------------------------------------------------------------- *)
(* The form for a ring epimorphism onto a finitely generated module over the *)
(* integers: the image of a maximal ideal that contains the kernel is a      *)
(* maximal ideal with the same residue field. Then the form for a ring       *)
(* homomorphism whose image is such a ring.                                  *)
(* ------------------------------------------------------------------------- *)

let MAXIMAL_IDEAL_EPIMORPHISM_FINITELY_GENERATED_INTEGER_MODULE_CHAR = prove
 (`!(r:A ring) (r':B ring) f m.
        ring_epimorphism (r,r') f /\
        finitely_generated_module integer_ring
          (algebra_module (integer_ring,r') (ring_of_int r')) /\
        maximal_ideal r m /\ ring_kernel (r,r') f SUBSET m
        ==> prime (ring_char (quotient_ring r m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `quotient_ring r (m:A->bool) isomorphic_ring
    quotient_ring r' (IMAGE (f:A->B) m)`
   (SUBST1_TAC o MATCH_MP ISOMORPHIC_RING_CHAR)
  THENL
   [MATCH_MP_TAC FIRST_RING_ISOMORPHISM_THEOREM_GEN_ALT THEN
    EXISTS_TAC `f:A->B` THEN
    ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL];
    MATCH_MP_TAC MAXIMAL_IDEAL_FINITELY_GENERATED_INTEGER_MODULE_CHAR THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHIC_IMAGE THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Torsion at a maximal ideal. The annihilator of an element x killed by the *)
(* maximal ideal m is an ideal that contains m; if it contains an element    *)
(* outside m it is the whole ring, and x = 1 x is the identity.              *)
(* ------------------------------------------------------------------------- *)

let MODULE_MAXIMAL_IDEAL_TORSION_EQ_ID = prove
 (`!r G (e:A->B->B) m k x.
        module r (G,e) /\ maximal_ideal r m /\
        k IN ring_carrier r /\ ~(k IN m) /\
        x IN group_carrier G /\
        (!t. t IN m ==> e t x = group_id G) /\
        e k x = group_id G
        ==> x = group_id G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL_ID) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_0_SMUL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_NEG_SMUL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [module_def]) THEN
  SUBGOAL_THEN `(m:A->bool) SUBSET ring_carrier r` ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IDEAL_IMP_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_ideal r
     {t | t IN ring_carrier r /\
          (e:A->B->B) t (x:B) = group_id (G:B group)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_ideal; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_NEG; RING_ADD; RING_MUL; GROUP_INV_ID;
                 GROUP_ID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:A->bool) PSUBSET
    {t | t IN ring_carrier r /\
         (e:A->B->B) t (x:B) = group_id (G:B group)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[PSUBSET; SUBSET; EXTENSION; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:A` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `t:A` o GEN_REWRITE_RULE I [SUBSET]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `k:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{t | t IN ring_carrier r /\
         (e:A->B->B) t (x:B) = group_id (G:B group)} =
    ring_carrier r`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [maximal_ideal]) THEN
    REWRITE_TAC[NOT_EXISTS_THM; proper_ideal] THEN
    DISCH_THEN(MP_TAC o SPEC
     `{t | t IN ring_carrier r /\
           (e:A->B->B) t (x:B) = group_id (G:B group)}` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[PSUBSET] THEN SET_TAC[];
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 (r:A ring)`) THEN
    ASM_SIMP_TAC[RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* The prime torsion at a maximal ideal: the action of r factors through an  *)
(* epimorphism f onto a finitely generated module over the integers, q is a  *)
(* unit modulo the maximal ideal m, x is killed by m. If m contains the      *)
(* kernel of f, the characteristic p of r / m is prime, is not q (q is a     *)
(* unit there), and ring_of_num r p lies in m and acts as the p-th power. If *)
(* not, x is the identity and any prime other than q serves.                 *)
(* ------------------------------------------------------------------------- *)

let MODULE_MAXIMAL_IDEAL_TORSION_PRIME_POW = prove
 (`!(r:A ring) (r':C ring) (f:A->C) (G:B group) (e:A->B->B) q m x.
        module r (G,e) /\
        ring_epimorphism (r,r') f /\
        (!a y. a IN ring_carrier r /\ f a = ring_0 r' /\
               y IN group_carrier G
               ==> e a y = group_id G) /\
        finitely_generated_module integer_ring
          (algebra_module (integer_ring,r') (ring_of_int r')) /\
        maximal_ideal r m /\
        ring_unit (quotient_ring r m) (ring_of_num (quotient_ring r m) q) /\
        x IN group_carrier G /\
        (!a. a IN m ==> e a x = group_id G)
        ==> ?p. prime p /\ ~(p = q) /\ group_pow G x p = group_id G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  ASM_CASES_TAC `ring_kernel (r,r') (f:A->C) SUBSET m` THENL
   [EXISTS_TAC `ring_char (quotient_ring r (m:A->bool))` THEN
    MP_TAC(ISPECL [`r:A ring`; `r':C ring`; `f:A->C`; `m:A->bool`]
      MAXIMAL_IDEAL_EPIMORPHISM_FINITELY_GENERATED_INTEGER_MODULE_CHAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC
       `ring_unit (quotient_ring r (m:A->bool))
                  (ring_of_num (quotient_ring r m) q)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
      REWRITE_TAC[RING_OF_NUM_CHAR; RING_UNIT_0] THEN
      MATCH_MP_TAC FIELD_IMP_NONTRIVIAL_RING THEN
      ASM_SIMP_TAC[FIELD_QUOTIENT_RING];
      MP_TAC(ISPECL
       [`r:A ring`; `m:A->bool`; `ring_char (quotient_ring r (m:A->bool))`]
       RING_CHAR_QUOTIENT_RING_DIVIDES) THEN
      ASM_REWRITE_TAC[DIVIDES_REFL] THEN DISCH_TAC THEN
      FIRST_ASSUM(fun th -> MP_TAC(SPECL
       [`ring_char (quotient_ring r (m:A->bool))`; `x:B`]
       (MATCH_MP MODULE_OF_NUM_SMUL th))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[]];
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[SUBSET; ring_kernel; IN_ELIM_THM; NOT_FORALL_THM;
                NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `x:B = group_id G` SUBST1_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `G:B group`; `e:A->B->B`; `m:A->bool`; `k:A`; `x:B`]
       MODULE_MAXIMAL_IDEAL_TORSION_EQ_ID) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_POW_ID] THEN
    MP_TAC(SPEC `q:num` EUCLID) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:num) > q` THEN ARITH_TAC]);;

the_interface := mg_fg_maximal_saved_interface;;
type_invention_error := mg_fg_maximal_saved_tie;;
