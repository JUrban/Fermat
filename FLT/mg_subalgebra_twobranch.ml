(* ========================================================================= *)
(* Two residue maps of a finite subalgebra over a valuation ring.            *)
(*                                                                           *)
(* Let r be a valuation ring with fraction field k and maximal ideal m, l a  *)
(* field over k and S a subring of l that is finite over r and spans l over  *)
(* k, with ring homomorphisms rho1 : S -> k1 and rho2 : S -> k2 into finite  *)
(* extensions of r/m that are jointly onto k1 x k2, where                    *)
(* [k1:r/m] + [k2:r/m] = [l:k] (the setting of the theorem on norms and      *)
(* their residues in FLT/subalgebranormresidue.ml). Then:                    *)
(*                                                                           *)
(* SUBALGEBRA_RESIDUE_PRODUCT_BASIS: S has a free basis over r that is a     *)
(* basis of l over k and whose residues form a basis of k1 x k2 over r/m.    *)
(*                                                                           *)
(* SUBALGEBRA_RESIDUE_PRODUCT_KERNEL: an element of S whose two residues     *)
(* are 0 has all its coordinates in m.                                       *)
(*                                                                           *)
(* SUBALGEBRA_EQ_COMMON_INTEGERS: if W1, W2 are subrings of l that contain   *)
(* S and carry ring homomorphisms to k1, k2 extending rho1, rho2, then       *)
(* W1 INTER W2 = S. Proof: write f in W1 INTER W2 in the basis, with         *)
(* coordinates in k. If the coordinate c at some place is not in r, then     *)
(* its inverse e is a nonunit of r, and e * f lies in W1 INTER W2, has both  *)
(* residues 0 and the coordinate 1 at that place. By induction on the        *)
(* places the coordinates of e * f lie in r, against the kernel lemma.       *)
(*                                                                           *)
(* SUBALGEBRA_NORM_RESIDUE_FROBENIUS: the case of a residue field kap of r   *)
(* (red : r -> kap onto), the first leg the induced isomorphism of r/m with  *)
(* kap and the second leg a purely inseparable endomorphism tw of kap of     *)
(* degree d, with [l:k] = 1 + d: the norm of s in S lies in r and reduces    *)
(* to rho1 s * g2, where tw g2 = (rho2 s)^d; and the common integers of two  *)
(* such subrings W1, W2 are S.                                               *)
(*                                                                           *)
(* General lemmas: PURELY_INSEPARABLE_EXTENSION_ISOMORPHISM.                 *)
(* ========================================================================= *)

let mg_subalgebra_twobranch_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/subalgebranormresidue.ml";;
type_invention_error := true;;

let mg_subalgebra_twobranch_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General lemma: an isomorphism of fields is a purely inseparable           *)
(* extension.                                                                *)
(* ------------------------------------------------------------------------- *)

let PURELY_INSEPARABLE_EXTENSION_ISOMORPHISM = prove
 (`!(f:A->B) k l.
        (field k \/ field l) /\ ring_isomorphism (k,l) f
        ==> purely_inseparable_extension (k,l) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[purely_inseparable_extension; IN_SEPARABLE_CLOSURE] THEN
  ASM_SIMP_TAC[ALGEBRAIC_EXTENSION_ISOMORPHISM] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[RING_ISOMORPHISM] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The basis: a free basis of S over r is a basis of l over k, and its       *)
(* residues are a basis of k1 x k2 over r/m (n spanning elements of an       *)
(* extension of degree n).                                                   *)
(* ------------------------------------------------------------------------- *)

let SUBALGEBRA_RESIDUE_PRODUCT_BASIS = prove
 (`!(r:A ring) (k:B ring) (l:C ring) (k1:D ring) (k2:E ring)
    h g S m f1 f2 rho1 rho2.
        valuation_ring r /\ field_of_fractions (r,k) h /\ field l /\
        ring_homomorphism(k,l) g /\ S subring_of l /\
        finite_algebra (r,subring_generated l S) (g o h) /\
        ring_spanning (k,l) g S /\ maximal_ideal r m /\
        finite_extension (quotient_ring r m,k1) f1 /\
        finite_extension (quotient_ring r m,k2) f2 /\
        ring_homomorphism(subring_generated l S,k1) rho1 /\
        ring_homomorphism(subring_generated l S,k2) rho2 /\
        (!a. a IN ring_carrier r ==> rho1(g(h a)) = f1(ring_coset r m a)) /\
        (!a. a IN ring_carrier r ==> rho2(g(h a)) = f2(ring_coset r m a)) /\
        (!x y. x IN ring_carrier k1 /\ y IN ring_carrier k2
               ==> ?z. z IN S /\ rho1 z = x /\ rho2 z = y) /\
        extension_degree (quotient_ring r m,k1) f1 +
        extension_degree (quotient_ring r m,k2) f2 =
        extension_degree (k,l) g
        ==> ?n w. free_basis (r,subring_generated l S) (g o h) n w /\
                  free_basis (k,l) g n w /\
                  free_basis (quotient_ring r m,prod_ring k1 k2)
                    (\a. f1 a,f2 a) n (\i. rho1(w i),rho2(w i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:B ring) /\ ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(k,l) (g:B->C)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `g:B->C`]
      FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 MP_TAC ACCEPT_TAC) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_1 k:B`) THEN REWRITE_TAC[RING_1] THEN
    MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `g:B->C`] RING_HOMOMORPHISM_1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[field];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l S) = (S:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `(S:C->bool) SUBSET ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated l S) ((g:B->C) o (h:A->B))`
  ASSUME_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (g:B->C)((h:A->B) a) IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l (S:C->bool)`;
                   `(g:B->C) o (h:A->B)`; `a:A`]
                     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n w. free_basis (r,subring_generated l S) ((g:B->C) o (h:A->B)) n w`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`;
      `FST(algebra_module (r,subring_generated l (S:C->bool))
                          ((g:B->C) o (h:A->B)))`;
      `SND(algebra_module (r,subring_generated l (S:C->bool))
                          ((g:B->C) o (h:A->B)))`]
      VALUATION_RING_TORSION_FREE_FINITE_FREE) THEN
    REWRITE_TAC[PAIR] THEN
    ASM_SIMP_TAC[MODULE_ALGEBRA_MODULE] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[finite_algebra]; ALL_TAC] THEN
      REWRITE_TAC[algebra_module] THEN
      REWRITE_TAC[module_torsion; RING_ADDITIVE_GROUP] THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBRING_GENERATED; o_THM] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:C` THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`l:C ring`; `(g:B->C)((h:A->B) a)`; `x:C`]
          INTEGRAL_DOMAIN_MUL_EQ_0) THEN
        ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
        SUBGOAL_THEN `~((g:B->C)((h:A->B) a) = ring_0 l)` ASSUME_TAC THENL
         [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER];
          ASM SET_TAC[]];
        DISCH_THEN SUBST1_TAC THEN
        CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
        EXISTS_TAC `ring_1 r:A` THEN REWRITE_TAC[RING_1] THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[VALUATION_RING_IMP_INTEGRAL_DOMAIN; integral_domain];
          MATCH_MP_TAC RING_MUL_RZERO THEN ASM SET_TAC[RING_1]]];
      REWRITE_TAC[finite_free_module] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:C->bool` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [`r:A ring`; `subring_generated l (S:C->bool)`;
                     `(g:B->C) o (h:A->B)`; `b:C->bool`]
        FREE_BASIS_MODULE_BASIS) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "fbr" o GEN_REWRITE_RULE I [free_basis]) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->C) i IN S` ASSUME_TAC THENL
   [USE_THEN "fbr" (MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC `ring_carrier(subring_generated l S) = (S:C->bool)` THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `free_basis (k,l) (g:B->C) n w` ASSUME_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_FIELD_OF_FRACTIONS_SPANNING THEN
    MAP_EVERY EXISTS_TAC [`r:A ring`; `h:A->B`; `S:C->bool`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `extension_degree (k,l) (g:B->C) = n` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FREE_BASIS_EXTENSION_DEGREE THEN
    EXISTS_TAC `w:num->C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN `field(quotient_ring r (m:A->bool))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_QUOTIENT_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(quotient_ring r m,k1) (f1:(A->bool)->D) /\
    ring_homomorphism(quotient_ring r m,k2) (f2:(A->bool)->E)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[finite_extension; field_extension]) THEN
    ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(subring_generated l S,prod_ring k1 k2)
      (\x:C. (rho1:C->D) x,(rho2:C->E) x) /\
    ring_homomorphism(quotient_ring r m,prod_ring k1 k2)
      (\a. (f1:(A->bool)->D) a,(f2:(A->bool)->E) a)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RING_HOMOMORPHISM_PAIRED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `free_basis (quotient_ring r m,prod_ring k1 k2)
      (\a. (f1:(A->bool)->D) a,(f2:(A->bool)->E) a) n
      ((\x:C. (rho1:C->D) x,(rho2:C->E) x) o (w:num->C))`
  MP_TAC THENL
   [MATCH_MP_TAC FREE_BASIS_SPANNING_DEGREE THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`quotient_ring r (m:A->bool)`; `k1:D ring`; `k2:E ring`;
                     `f1:(A->bool)->D`; `f2:(A->bool)->E`]
        EXTENSION_DEGREE_PROD_RING) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[o_THM; PROD_RING; IN_CROSS] THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated l (S:C->bool)` THEN ASM_SIMP_TAC[];
      REWRITE_TAC[CONJUNCT1 PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
      MAP_EVERY X_GEN_TAC [`x1:D`; `x2:E`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`x1:D`; `x2:E`]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:C` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)))) THEN
      USE_THEN "fbr" (MP_TAC o SPEC `z:C` o CONJUNCT1 o CONJUNCT2) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:num->A`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
      EXISTS_TAC `\i. ring_coset r (m:A->bool) ((c:num->A) i)` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subring_generated l (S:C->bool)`;
                     `prod_ring (k1:D ring) (k2:E ring)`;
                     `\x:C. (rho1:C->D) x,(rho2:C->E) x`]
        (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`\i. ring_mul (subring_generated l S)
               (((g:B->C) o (h:A->B)) ((c:num->A) i)) ((w:num->C) i)`;
        `{i:num | i < n}`]) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; SUBRING_GENERATED;
                    o_THM] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
        REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`subring_generated l (S:C->bool)`;
                     `prod_ring (k1:D ring) (k2:E ring)`;
                     `\x:C. (rho1:C->D) x,(rho2:C->E) x`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(g:B->C)((h:A->B)((c:num->A) i))`; `(w:num->C) i`]) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [o_DEF] THEN BETA_TAC THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `w:num->C`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the two residue maps: an element of S, written in a basis   *)
(* whose residues are a basis of k1 x k2, with both residues 0 has all its   *)
(* coordinates in m.                                                         *)
(* ------------------------------------------------------------------------- *)

let SUBALGEBRA_RESIDUE_PRODUCT_KERNEL = prove
 (`!(r:A ring) (l:C ring) (k1:D ring) (k2:E ring) (h:A->B) (g:B->C)
    S m f1 f2 rho1 rho2 n w u.
        S subring_of l /\ ring_ideal r m /\
        ring_homomorphism(r,subring_generated l S) (g o h) /\
        ring_homomorphism(subring_generated l S,k1) rho1 /\
        ring_homomorphism(subring_generated l S,k2) rho2 /\
        (!a. a IN ring_carrier r ==> rho1(g(h a)) = f1(ring_coset r m a)) /\
        (!a. a IN ring_carrier r ==> rho2(g(h a)) = f2(ring_coset r m a)) /\
        (!i. i < n ==> w i IN S) /\
        free_basis (quotient_ring r m,prod_ring k1 k2)
          (\a. f1 a,f2 a) n (\i. rho1(w i),rho2(w i)) /\
        (!i. i < n ==> u i IN ring_carrier r) /\
        rho1(ring_sum l {i | i < n}
               (\i. ring_mul l (g(h(u i))) (w i))) = ring_0 k1 /\
        rho2(ring_sum l {i | i < n}
               (\i. ring_mul l (g(h(u i))) (w i))) = ring_0 k2
        ==> !i. i < n ==> u i IN m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l S) = (S:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (g:B->C)((h:A->B) a) IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l (S:C->bool)`;
                   `(g:B->C) o (h:A->B)`; `a:A`]
                     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum (subring_generated l S) {i | i < n}
      (\i. ring_mul l ((g:B->C)((h:A->B)((u:num->A) i))) ((w:num->C) i)) =
    ring_sum l {i | i < n} (\i. ring_mul l (g(h(u i))) (w i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_SUBRING_GENERATED] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. ring_coset r (m:A->bool) ((u:num->A) i)` o
    CONJUNCT2 o CONJUNCT2 o GEN_REWRITE_RULE I [free_basis]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_RING_COSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (S:C->bool)`;
                   `prod_ring (k1:D ring) (k2:E ring)`;
                   `\x:C. (rho1:C->D) x,(rho2:C->E) x`]
      (INST_TYPE [`:num`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_PAIRED] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`\i. ring_mul l ((g:B->C)((h:A->B)((u:num->A) i))) ((w:num->C) i)`;
      `{i:num | i < n}`]) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 PROD_RING)] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (S:C->bool)`;
                   `prod_ring (k1:D ring) (k2:E ring)`;
                   `\x:C. (rho1:C->D) x,(rho2:C->E) x`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_PAIRED] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(g:B->C)((h:A->B)((u:num->A) i))`; `(w:num->C) i`]) THEN
    ASM_SIMP_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "z") THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REMOVE_THEN "z" (MP_TAC o SPEC `i:num`) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]);;

(* ------------------------------------------------------------------------- *)
(* The common integers: two subrings W1, W2 of l over S with ring            *)
(* homomorphisms to k1, k2 that extend the two residue maps meet in S.       *)
(* ------------------------------------------------------------------------- *)

let SUBALGEBRA_EQ_COMMON_INTEGERS = prove
 (`!(r:A ring) (k:B ring) (l:C ring) (k1:D ring) (k2:E ring)
    h g S m f1 f2 rho1 rho2 W1 W2 R1 R2.
        (valuation_ring r /\ field_of_fractions (r,k) h /\ field l /\
         ring_homomorphism(k,l) g /\ S subring_of l /\
         finite_algebra (r,subring_generated l S) (g o h) /\
         ring_spanning (k,l) g S /\ maximal_ideal r m /\
         finite_extension (quotient_ring r m,k1) f1 /\
         finite_extension (quotient_ring r m,k2) f2 /\
         ring_homomorphism(subring_generated l S,k1) rho1 /\
         ring_homomorphism(subring_generated l S,k2) rho2 /\
         (!a. a IN ring_carrier r ==> rho1(g(h a)) = f1(ring_coset r m a)) /\
         (!a. a IN ring_carrier r ==> rho2(g(h a)) = f2(ring_coset r m a)) /\
         (!x y. x IN ring_carrier k1 /\ y IN ring_carrier k2
                ==> ?z. z IN S /\ rho1 z = x /\ rho2 z = y) /\
         extension_degree (quotient_ring r m,k1) f1 +
         extension_degree (quotient_ring r m,k2) f2 =
         extension_degree (k,l) g) /\
        W1 subring_of l /\ W2 subring_of l /\
        S SUBSET W1 /\ S SUBSET W2 /\
        ring_homomorphism(subring_generated l W1,k1) R1 /\
        ring_homomorphism(subring_generated l W2,k2) R2 /\
        (!z. z IN S ==> R1 z = rho1 z /\ R2 z = rho2 z)
        ==> W1 INTER W2 = S`,
  let lemma = prove
   (`!(l:C ring) W (k1:D ring) R x y.
          W subring_of l /\ ring_homomorphism(subring_generated l W,k1) R /\
          x IN W /\ y IN W /\ R x = ring_0 k1
          ==> R(ring_mul l x y) = ring_0 k1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subring_generated l (W:C->bool)`; `k1:D ring`; `R:C->D`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:C`; `y:C`]) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_MUL_LZERO THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `subring_generated l (W:C->bool)` THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN POP_ASSUM(LABEL_TAC "RS") THEN
  MP_TAC(ISPECL
   [`r:A ring`; `k:B ring`; `l:C ring`; `k1:D ring`; `k2:E ring`;
    `h:A->B`; `g:B->C`; `S:C->bool`; `m:A->bool`; `f1:(A->bool)->D`;
    `f2:(A->bool)->E`; `rho1:C->D`; `rho2:C->E`]
   SUBALGEBRA_RESIDUE_PRODUCT_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:num->C`
   (CONJUNCTS_THEN2 (LABEL_TAC "rb")
     (CONJUNCTS_THEN2 (LABEL_TAC "kb") ASSUME_TAC)))) THEN
  SUBGOAL_THEN `field (k:B ring) /\ ring_monomorphism(r,k) (h:A->B)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `field_of_fractions (r,k) (h:A->B)` THEN
    REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(r,k) (h:A->B)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier(subring_generated l S) = (S:C->bool)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(r,subring_generated l S) ((g:B->C) o (h:A->B))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `finite_algebra (r,subring_generated l S) ((g:B->C) o (h:A->B))` THEN
    SIMP_TAC[finite_algebra];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier r ==> (g:B->C)((h:A->B) a) IN S`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subring_generated l (S:C->bool)`;
                   `(g:B->C) o (h:A->B)`; `a:A`]
                     RING_HOMOMORPHISM_IN_CARRIER) THEN
    ASM_REWRITE_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(quotient_ring r m,k1) (f1:(A->bool)->D) /\
    ring_homomorphism(quotient_ring r m,k2) (f2:(A->bool)->E)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_EXTENSION_IMP_HOMOMORPHISM THEN
    MATCH_MP_TAC FINITE_IMP_FIELD_EXTENSION THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN m
        ==> (rho1:C->D)((g:B->C)((h:A->B) a)) = ring_0 k1 /\
            (rho2:C->E)(g(h a)) = ring_0 k2`
  (LABEL_TAC "kill") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_coset r m (a:A) = ring_0(quotient_ring r m)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ring_carrier r /\ ~ring_unit r y ==> (y:A) IN m`
  (LABEL_TAC "nonu") THENL
   [MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_SIMP_TAC[VALUATION_RING_IMP_LOCAL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier k /\ ~(z = ring_0 k)
        ==> z IN IMAGE (h:A->B) (ring_carrier r) \/
            ring_inv k z IN IMAGE h (ring_carrier r)`
  (LABEL_TAC "vs") THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
      VALUATION_RING_FRACTIONS_IMAGE) THEN
    ASM_REWRITE_TAC[valuation_subring] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!b. b IN ring_carrier k ==> (g:B->C) b IN ring_carrier l) /\
    (!a. a IN ring_carrier r ==> (h:A->B) a IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC `k:B ring`; EXISTS_TAC `r:A ring`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "kb" (fun th ->
    let th' = GEN_REWRITE_RULE I [free_basis] th in
    ASSUME_TAC(CONJUNCT1 th') THEN
    LABEL_TAC "kspan" (CONJUNCT1(CONJUNCT2 th'))) THEN
  SUBGOAL_THEN `!i. i < n ==> (w:num->C) i IN S` ASSUME_TAC THENL
   [USE_THEN "rb" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [free_basis]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier r ==> (g:B->C)((h:A->B) a) IN W1) /\
    (!a. a IN ring_carrier r ==> (g:B->C)((h:A->B) a) IN W2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THENL
     [UNDISCH_TAC `(S:C->bool) SUBSET W1`;
      UNDISCH_TAC `(S:C->bool) SUBSET W2`] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (c:num->B) x.
        (!i. i < n ==> c i IN ring_carrier k) /\
        (!i. t <= i /\ i < n ==> c i IN IMAGE (h:A->B) (ring_carrier r)) /\
        x IN W1 /\ x IN W2 /\
        ring_sum l {i | i < n}
          (\i. ring_mul l ((g:B->C)(c i)) ((w:num->C) i)) = x
        ==> !i. i < n ==> c i IN IMAGE h (ring_carrier r)`
  (LABEL_TAC "main") THENL
   [MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
     [REWRITE_TAC[LE_0] THEN SIMP_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `t:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
    MAP_EVERY X_GEN_TAC [`c:num->B`; `x:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ck") (CONJUNCTS_THEN2
     (LABEL_TAC "ct") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       ASSUME_TAC (LABEL_TAC "xeq"))))) THEN
    ASM_CASES_TAC
     `t < n ==> (c:num->B) t IN IMAGE (h:A->B) (ring_carrier r)`
    THENL
     [REMOVE_THEN "ih" MATCH_MP_TAC THEN EXISTS_TAC `x:C` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `t:num = i` THENL
       [UNDISCH_THEN `t:num = i` (SUBST_ALL_TAC o SYM) THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
        ASM_REWRITE_TAC[];
        USE_THEN "ct" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(ARITH_RULE `t <= i /\ ~(t = i) ==> SUC t <= i`) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [NOT_IMP]) THEN
    SUBGOAL_THEN `(ring_1 r:A) IN m` MP_TAC THENL
     [ALL_TAC;
      MP_TAC(ISPECL [`r:A ring`; `m:A->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_SIMP_TAC[VALUATION_RING_IMP_LOCAL] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[IN_ELIM_THM; RING_UNIT_1]] THEN
    SUBGOAL_THEN `(c:num->B) t IN ring_carrier k` ASSUME_TAC THENL
     [USE_THEN "ck" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((c:num->B) t = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~((c:num->B) t IN IMAGE (h:A->B) (ring_carrier r))` THEN
      ASM_REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 r:A` THEN
      REWRITE_TAC[RING_0] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "vs" (MP_TAC o SPEC `(c:num->B) t`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ring_mul k ((h:A->B) e) ((c:num->B) t) = ring_1 k`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:B ring`; `(c:num->B) t`] FIELD_MUL_LINV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(e:A) IN m` ASSUME_TAC THENL
     [USE_THEN "nonu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[ring_unit] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC `~((c:num->B) t IN IMAGE (h:A->B) (ring_carrier r))` THEN
      REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ring_mul k ((h:A->B) e) (h(y:A)) = ring_1 k`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`e:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(RING_RULE
       `ring_mul k ((h:A->B) e) ((c:num->B) t) = ring_1 k /\
        ring_mul k (h e) (h(y:A)) = ring_1 k
        ==> c t = h y`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:B->C)((h:A->B) e) IN S /\ g(h e) IN W1 /\ g(h e) IN W2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(R1:C->D)((g:B->C)((h:A->B) e)) = ring_0 k1 /\
      (R2:C->E)(g(h e)) = ring_0 k2`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "RS" (MP_TAC o SPEC `(g:B->C)((h:A->B) e)`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
      USE_THEN "kill" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sum l {i | i < n}
        (\i. ring_mul l ((g:B->C)(ring_mul k ((h:A->B) e) ((c:num->B) i)))
                        ((w:num->C) i)) =
      ring_mul l (g(h e)) x`
    (LABEL_TAC "sc") THENL
     [USE_THEN "xeq" (SUBST1_TAC o SYM) THEN
      W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; RING_MUL] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:B ring`; `l:C ring`; `g:B->C`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`(h:A->B) e`; `(c:num->B) i`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPECL
     [`\i. ring_mul k ((h:A->B) e) ((c:num->B) i)`;
      `ring_mul l ((g:B->C)((h:A->B) e)) (x:C)`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC RING_MUL THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
        ASM_CASES_TAC `t:num = i` THENL
         [UNDISCH_THEN `t:num = i` (SUBST_ALL_TAC o SYM) THEN
          EXISTS_TAC `ring_1 r:A` THEN ASM_REWRITE_TAC[RING_1] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        USE_THEN "ct" (MP_TAC o SPEC `i:num`) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(ARITH_RULE `t <= i /\ ~(t = i) ==> SUC t <= i`) THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[IN_IMAGE]] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
        EXISTS_TAC `ring_mul r (e:A) a` THEN ASM_SIMP_TAC[RING_MUL] THEN
        CONV_TAC SYM_CONV THEN
        MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
          RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
        USE_THEN "sc" ACCEPT_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `u:num->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(!i. i < n ==> (u:num->A) i IN ring_carrier r) /\
      (!i. i < n ==> ring_mul k ((h:A->B) e) ((c:num->B) i) = h(u i))`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uc")) THENL
     [POP_ASSUM MP_TAC THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:num->A) t = ring_1 r` (SUBST1_TAC o SYM) THENL
     [UNDISCH_TAC `ring_monomorphism(r,k) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
      ASM_SIMP_TAC[RING_1] THEN
      TRANS_TAC EQ_TRANS `ring_1 k:B` THEN CONJ_TAC THENL
       [USE_THEN "uc" (fun th ->
          REWRITE_TAC[SYM(MATCH_MP th (ASSUME `t < n`))]) THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `l:C ring`; `k1:D ring`; `k2:E ring`; `h:A->B`; `g:B->C`;
      `S:C->bool`; `m:A->bool`; `f1:(A->bool)->D`; `f2:(A->bool)->E`;
      `rho1:C->D`; `rho2:C->E`; `n:num`; `w:num->C`; `u:num->A`]
     SUBALGEBRA_RESIDUE_PRODUCT_KERNEL) THEN
    ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum l {i | i < n}
        (\i. ring_mul l ((g:B->C)((h:A->B)((u:num->A) i))) ((w:num->C) i)) =
      ring_mul l (g(h e)) x`
    (LABEL_TAC "su") THENL
     [USE_THEN "sc" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l ((g:B->C)((h:A->B) e)) (x:C) IN S`
    ASSUME_TAC THENL
     [USE_THEN "su" (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "su" SUBST1_TAC THEN
    USE_THEN "RS"
     (MP_TAC o SPEC `ring_mul l ((g:B->C)((h:A->B) e)) (x:C)`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM))] THEN
    CONJ_TAC THEN MATCH_MP_TAC lemma THENL
     [EXISTS_TAC `W1:C->bool`; EXISTS_TAC `W2:C->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[SUBSET_INTER]] THEN
  REWRITE_TAC[SUBSET; IN_INTER] THEN X_GEN_TAC `f:C` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:C) IN ring_carrier l` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:C ring`; `W1:C->bool`] SUBRING_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "kspan" (MP_TAC o SPEC `f:C`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->B`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "feq" o SYM))) THEN
  REMOVE_THEN "main" (MP_TAC o SPECL [`n:num`; `c:num->B`; `f:C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN MESON_TAC[NOT_LE]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cin") THEN
  USE_THEN "feq" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[] THEN
  REMOVE_THEN "cin" (MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The two legs over a residue field. Let red map r onto a field kap and let *)
(* tw be a finite purely inseparable endomorphism of kap of degree d. Then   *)
(* the kernel m of red is a maximal ideal, the induced map f1 of r/m to kap  *)
(* is an isomorphism (an extension of degree 1), and tw o f1 is a finite     *)
(* purely inseparable extension of degree d.                                 *)
(* ------------------------------------------------------------------------- *)

let SUBALGEBRA_RESIDUE_FROBENIUS_LEGS = prove
 (`!(r:A ring) (kap:D ring) red tw d.
        field kap /\ ring_homomorphism(r,kap) red /\
        IMAGE red (ring_carrier r) = ring_carrier kap /\
        finite_extension (kap,kap) tw /\
        purely_inseparable_extension (kap,kap) tw /\
        extension_degree (kap,kap) tw = d
        ==> ?m f1.
              maximal_ideal r m /\
              ring_homomorphism(quotient_ring r m,kap) f1 /\
              (!a. a IN ring_carrier r ==> f1(ring_coset r m a) = red a) /\
              finite_extension (quotient_ring r m,kap) f1 /\
              purely_inseparable_extension (quotient_ring r m,kap) f1 /\
              extension_degree (quotient_ring r m,kap) f1 = 1 /\
              finite_extension (quotient_ring r m,kap) (tw o f1) /\
              purely_inseparable_extension (quotient_ring r m,kap)
                (tw o f1) /\
              extension_degree (quotient_ring r m,kap) (tw o f1) = d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_epimorphism(r,kap) (red:A->D)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_epimorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `maximal_ideal r (ring_kernel(r,kap) (red:A->D))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IDEAL_EPIMORPHISM_KERNEL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `kap:D ring`; `red:A->D`]
    RING_ISOMORPHISM_QUOTIENT_LIFT_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = ring_kernel(r,kap) (red:A->D)` THEN
  ABBREV_TAC `f1 = ring_quotient_lift r m (red:A->D)` THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `f1:(A->bool)->D`] THEN
  SUBGOAL_THEN
   `finite_extension (quotient_ring r m,kap) (f1:(A->bool)->D) /\
    purely_inseparable_extension (quotient_ring r m,kap) f1 /\
    extension_degree (quotient_ring r m,kap) f1 = 1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_EXTENSION_ISOMORPHISM;
      MATCH_MP_TAC PURELY_INSEPARABLE_EXTENSION_ISOMORPHISM;
      MATCH_MP_TAC EXTENSION_DEGREE_ISOMORPHISM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_EXTENSION_TRANS THEN EXISTS_TAC `kap:D ring` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC PURELY_INSEPARABLE_EXTENSION_TRANS THEN
    EXISTS_TAC `kap:D ring` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`f1:(A->bool)->D`; `tw:D->D`;
                   `quotient_ring r (m:A->bool)`; `kap:D ring`; `kap:D ring`]
      EXTENSION_DEGREE_TOWER_LAW) THEN
    ASM_SIMP_TAC[FINITE_IMP_FIELD_EXTENSION; MULT_CLAUSES]]);;

(* ------------------------------------------------------------------------- *)
(* The norm and its residue over a residue field with a purely inseparable   *)
(* second leg: the norm of s in S lies in r and reduces to rho1 s * g2,      *)
(* where tw g2 = (rho2 s)^d; and the common integers are S.                  *)
(* ------------------------------------------------------------------------- *)

let SUBALGEBRA_NORM_RESIDUE_FROBENIUS = prove
 (`!(r:A ring) (k:B ring) (l:C ring) (kap:D ring) h g S (red:A->D)
   (tw:D->D) (rho1:C->D) (rho2:C->D) d.
        valuation_ring r /\ field_of_fractions (r,k) h /\ field l /\
        ring_homomorphism(k,l) g /\ S subring_of l /\
        finite_algebra (r,subring_generated l S) (g o h) /\
        ring_spanning (k,l) g S /\
        field kap /\ ring_homomorphism(r,kap) red /\
        IMAGE red (ring_carrier r) = ring_carrier kap /\
        finite_extension (kap,kap) tw /\
        purely_inseparable_extension (kap,kap) tw /\
        extension_degree (kap,kap) tw = d /\
        extension_degree (k,l) g = 1 + d /\
        ring_homomorphism(subring_generated l S,kap) rho1 /\
        ring_homomorphism(subring_generated l S,kap) rho2 /\
        (!a. a IN ring_carrier r ==> rho1(g(h a)) = red a) /\
        (!a. a IN ring_carrier r ==> rho2(g(h a)) = tw(red a)) /\
        (!x y. x IN ring_carrier kap /\ y IN ring_carrier kap
               ==> ?z. z IN S /\ rho1 z = x /\ rho2 z = y)
        ==> (!s. s IN S
                 ==> ?n g2. n IN ring_carrier r /\
                            h n = algebra_norm (k,l) g s /\
                            g2 IN ring_carrier kap /\
                            tw g2 = ring_pow kap (rho2 s) d /\
                            red n = ring_mul kap (rho1 s) g2) /\
            (!W1 W2 (R1:C->D) (R2:C->D).
                 W1 subring_of l /\ W2 subring_of l /\
                 S SUBSET W1 /\ S SUBSET W2 /\
                 ring_homomorphism(subring_generated l W1,kap) R1 /\
                 ring_homomorphism(subring_generated l W2,kap) R2 /\
                 (!z. z IN S ==> R1 z = rho1 z /\ R2 z = rho2 z)
                 ==> W1 INTER W2 = S)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `kap:D ring`; `red:A->D`; `tw:D->D`; `d:num`]
    SUBALGEBRA_RESIDUE_FROBENIUS_LEGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:A->bool` (X_CHOOSE_THEN `f1:(A->bool)->D`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "f1red") STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `valuation_ring r /\ field_of_fractions (r,k) h /\ field l /\
    ring_homomorphism(k,l) g /\ S subring_of l /\
    finite_algebra (r,subring_generated l S) ((g:B->C) o (h:A->B)) /\
    ring_spanning (k,l) g S /\ maximal_ideal r m /\
    finite_extension (quotient_ring r m,kap) (f1:(A->bool)->D) /\
    finite_extension (quotient_ring r m,kap) ((tw:D->D) o f1) /\
    ring_homomorphism(subring_generated l S,kap) (rho1:C->D) /\
    ring_homomorphism(subring_generated l S,kap) (rho2:C->D) /\
    (!a. a IN ring_carrier r ==> rho1(g(h a)) = f1(ring_coset r m a)) /\
    (!a. a IN ring_carrier r
         ==> rho2(g(h a)) = (tw o f1)(ring_coset r m a)) /\
    (!x y. x IN ring_carrier kap /\ y IN ring_carrier kap
           ==> ?z. z IN S /\ rho1 z = x /\ rho2 z = y) /\
    extension_degree (quotient_ring r m,kap) f1 +
    extension_degree (quotient_ring r m,kap) (tw o f1) =
    extension_degree (k,l) g`
  (LABEL_TAC "eng") THENL
   [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:C` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `l:C ring`; `kap:D ring`; `kap:D ring`;
      `h:A->B`; `g:B->C`; `S:C->bool`; `m:A->bool`; `f1:(A->bool)->D`;
      `(tw:D->D) o (f1:(A->bool)->D)`; `rho1:C->D`; `rho2:C->D`; `s:C`]
     SUBALGEBRA_ALGEBRAMAP_NORM_EQ_AND_RESIDUE_NORM_EQ_MUL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e2")) THEN
    SUBGOAL_THEN
     `(rho1:C->D) s IN ring_carrier kap /\ (rho2:C->D) s IN ring_carrier kap`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `subring_generated l (S:C->bool)` THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(red:A->D)
      (algebra_norm (r,subring_generated l S) ((g:B->C) o (h:A->B)) s) =
      ring_mul kap
       ((f1:(A->bool)->D)
        (algebra_norm (quotient_ring r m,kap) f1 ((rho1:C->D) s)))
       (f1 (algebra_norm (quotient_ring r m,kap) ((tw:D->D) o f1)
              ((rho2:C->D) s)))`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS
       `(f1:(A->bool)->D)
        (ring_coset r m
          (algebra_norm (r,subring_generated l S)
             ((g:B->C) o (h:A->B)) s))` THEN
      CONJ_TAC THENL
       [CONV_TAC SYM_CONV THEN USE_THEN "f1red" MATCH_MP_TAC THEN
        REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
        USE_THEN "e2" SUBST1_TAC THEN
        MP_TAC(ISPECL [`quotient_ring r (m:A->bool)`; `kap:D ring`;
                       `f1:(A->bool)->D`] RING_HOMOMORPHISM_MUL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`f1:(A->bool)->D`; `quotient_ring r (m:A->bool)`;
                   `kap:D ring`; `(rho1:C->D) s`]
      ALGEBRA_TRACE_NORM_PURELY_INSEPARABLE) THEN
    ASM_SIMP_TAC[RING_POW_1] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`(tw:D->D) o (f1:(A->bool)->D)`;
                   `quotient_ring r (m:A->bool)`; `kap:D ring`;
                   `(rho2:C->D) s`]
      ALGEBRA_TRACE_NORM_PURELY_INSEPARABLE) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MAP_EVERY EXISTS_TAC
     [`algebra_norm (r,subring_generated l S) ((g:B->C) o (h:A->B)) s`;
      `(f1:(A->bool)->D)
       (algebra_norm (quotient_ring r m,kap) ((tw:D->D) o f1)
          ((rho2:C->D) s))`] THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `quotient_ring r (m:A->bool)` THEN
    ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER];
    MAP_EVERY X_GEN_TAC
     [`W1:C->bool`; `W2:C->bool`; `R1:C->D`; `R2:C->D`] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`r:A ring`; `k:B ring`; `l:C ring`; `kap:D ring`; `kap:D ring`;
      `h:A->B`; `g:B->C`; `S:C->bool`; `m:A->bool`; `f1:(A->bool)->D`;
      `(tw:D->D) o (f1:(A->bool)->D)`; `rho1:C->D`; `rho2:C->D`;
      `W1:C->bool`; `W2:C->bool`; `R1:C->D`; `R2:C->D`]
     SUBALGEBRA_EQ_COMMON_INTEGERS) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_subalgebra_twobranch_saved_interface;;
type_invention_error := mg_subalgebra_twobranch_saved_tie;;
