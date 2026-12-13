(* ========================================================================= *)
(* Strong approximation for GL_2 over the finite adeles.                     *)
(* Let r be a PID with field of fractions k (field_of_fractions (r,k) h),    *)
(* A_f = finite_adele_ring r its finite adeles and O-hat =                   *)
(* integral_finite_adeles r. Every g IN GL_2(A_f) is a global matrix times   *)
(* an integral one: some c IN GL_2(k) has (map c) g in GL_2(O-hat), i.e. the *)
(* entries of (map c) g and of its inverse lie in O-hat, where map =         *)
(* ring_matrix_map (finite_adele_map (r,k) h)                                *)
(* (STRONG_APPROXIMATION_GL2_FINITE_INTEGRAL). Over Q (r = ring_of_integers  *)
(* rational_field, h = I) this is GL_2(A_f(Q)) = GL_2(Q) GL_2(Z-hat)         *)
(* (STRONG_APPROXIMATION_GL2_RAT_FINITE_INTEGRAL).                           *)
(*                                                                           *)
(* Route (an Iwasawa route).                                                 *)
(* Locally, a nonzero x in K_P or its inverse lies in O_P                    *)
(* (ADIC_COMPLETION_FIELD_INTEGRAL_OR_INV), so a row (c,d) <> (0,0) over a   *)
(* field with a valuation subring is cleared by a matrix of determinant 1    *)
(* over the subring (VALUATION_SUBRING_ROW_CLEAR); at every place at once    *)
(* this gives k IN SL_2(O-hat) with (g k)$2$1 = 0 (FINITE_ADELE_ROW_CLEAR,   *)
(* FINITE_ADELE_GL2_ROW_NONZERO). Class number one: a finite idele of a PID  *)
(* is a global element times a unit of O-hat                                 *)
(* (FINITE_IDELE_PID_GLOBAL_TIMES_UNIT, from FINITE_IDELE_CLASS_EQ_ID and    *)
(* TRIVIAL_CLASS_GROUP). An upper triangular matrix is then absorbed with    *)
(* FINITE_ADELE_APPROXIMATION (RING_MAT2_UPPER_TRIANGULAR_ABSORB). The       *)
(* assembly is generic, over any ring R with a subring O and a field K with  *)
(* a homomorphism f: K -> R (STRONG_APPROXIMATION_GL2_GENERIC, with the 2x2  *)
(* lemmas RING_MATRIX_MUL_MAT2_IN_SUBRING, RING_MATRIX_INV_MAT2_IN_SUBRING,  *)
(* RING_MAT2_ENTRIES_IN and RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP).        *)
(*                                                                           *)
(* RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP is the carrier form of            *)
(* GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP. Two statements are proved        *)
(* inline: field(fraction_ring(adic_completion_ring r P))                    *)
(* (DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD_IS_FIELD of                      *)
(* FLT/ideleclass_cyclic.ml) and PID(ring_of_integers rational_field)        *)
(* (PID_RING_OF_INTEGERS_RATIONAL_FIELD of Elliptic/nfreduce.ml); both files *)
(* are outside this closure.                                                 *)
(*                                                                           *)
(* Level one (with FLT/adelicgl2.ml and Library/sl2z.ml). Over Q, with Zr =  *)
(* ring_of_integers rational_field and a nonzero ideal n of Zr, every g IN   *)
(* GL_2(A_f) has c IN GL_2(Q) with (map c) g IN finite_level_one Zr n        *)
(* (STRONG_APPROXIMATION_GL2_RAT_FINITE_LEVEL_ONE): starting from the        *)
(* integral form, the bottom row is corrected modulo N by a global matrix of *)
(* determinant one (RAT_FINITE_ADELE_GL2_ROW_LIFT, from INT_DET2_LIFT of     *)
(* Library/sl2z.ml through INTEGER_DET2_LIFT_MOD). Over the full adeles c    *)
(* can moreover be chosen with (map c) g IN adelic_level_one rational_field  *)
(* n and a positive determinant at the real place                            *)
(* (STRONG_APPROXIMATION_GL2_RAT_LEVEL_ONE): if the sign is wrong, multiply  *)
(* by diag(-1,1), which is in every finite_level_one                         *)
(* (RAT_FINITE_LEVEL_ONE_DIAG_NEG).                                          *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 35 theorems of this file are kept.  *)

needs "Library/matrix_groups.ml";;
needs "FLT/adelic_lattices.ml";;
needs "FLT/adelicgl2.ml";;
needs "Library/sl2z.ml";;

(* ------------------------------------------------------------------------- *)
(* Local row reduction over the valuation rings O_P.                         *)
(* ------------------------------------------------------------------------- *)

let ADIC_COMPLETION_FIELD_INTEGRAL_OR_INV = prove
 (`!r P (x:(num->A->bool)#(num->A->bool)->bool).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        x IN ring_carrier(fraction_ring(adic_completion_ring r P)) /\
        ~(x = ring_0(fraction_ring(adic_completion_ring r P)))
        ==> x IN IMAGE (ring_fractionate (adic_completion_ring r P)
                         {a | ring_regular (adic_completion_ring r P) a})
                       (ring_carrier(adic_completion_ring r P)) \/
            ring_inv (fraction_ring(adic_completion_ring r P)) x IN
            IMAGE (ring_fractionate (adic_completion_ring r P)
                    {a | ring_regular (adic_completion_ring r P) a})
                  (ring_carrier(adic_completion_ring r P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = ideal_generated (adic_completion_ring r P)
                   (IMAGE (adic_completion_ring_map r P) (P:A->bool))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
      {a | ring_regular (adic_completion_ring r P) a}`;
    `m:(num->A->bool)->bool`] DVR_DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (r:A ring) P`;
    `fraction_ring(adic_completion_ring (r:A ring) P)`;
    `ring_fractionate (adic_completion_ring (r:A ring) P)
      {a | ring_regular (adic_completion_ring r P) a}`;
    `m:(num->A->bool)->bool`;
    `x:(num->A->bool)#(num->A->bool)->bool`] DEDEKIND_VALUATION_INV) THEN
  ASM_SIMP_TAC[RING_INV] THEN DISCH_THEN SUBST1_TAC THEN
  MESON_TAC[INT_ARITH `!a:int. &0 <= a \/ &0 <= --a`]);;

let VALUATION_SUBRING_ROW_CLEAR = prove
 (`!(K:B ring) O c d.
        field K /\ O subring_of K /\
        (!x. x IN ring_carrier K /\ ~(x = ring_0 K)
             ==> x IN O \/ ring_inv K x IN O) /\
        c IN ring_carrier K /\ d IN ring_carrier K /\
        ~(c = ring_0 K /\ d = ring_0 K)
        ==> ?k11 k12 k21 k22.
              k11 IN O /\ k12 IN O /\ k21 IN O /\ k22 IN O /\
              ring_sub K (ring_mul K k11 k22) (ring_mul K k12 k21) =
              ring_1 K /\
              ring_add K (ring_mul K c k11) (ring_mul K d k21) = ring_0 K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `~(d:B = ring_0 K) /\ ring_mul K c (ring_inv K d) IN O` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_1 K:B`; `ring_0 K:B`;
      `ring_neg K (ring_mul K c (ring_inv K d)):B`; `ring_1 K:B`] THEN
    ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG] THEN
    SUBGOAL_THEN `ring_unit K (d:B)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`K:B ring`; `d:B`] RING_MUL_RINV) THEN
    MP_TAC(ISPECL [`K:B ring`; `d:B`] RING_INV) THEN
    ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`ring_inv K (d:B)`,`e:B`) THEN GEN_TAC THEN
    UNDISCH_TAC `(c:B) IN ring_carrier K` THEN
    UNDISCH_TAC `(d:B) IN ring_carrier K` THEN
    RING_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(c:B = ring_0 K) /\ ring_mul K d (ring_inv K c) IN O`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `d:B = ring_0 K` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; IN_SUBRING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(c:B = ring_0 K)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `~(~(d:B = ring_0 K) /\ ring_mul K (ring_0 K) (ring_inv K d) IN O)` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_INV; IN_SUBRING_0];
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ring_unit K (c:B) /\ ring_unit K (d:B)` STRIP_ASSUME_TAC
    THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_mul K c (ring_inv K d):B`) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT; RING_UNIT_MUL; RING_UNIT_INV];
      ALL_TAC] THEN
    STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ring_inv K (ring_mul K c (ring_inv K d)) IN (O:B->bool)` THEN
    ASM_SIMP_TAC[RING_INV_MUL; RING_INV; RING_INV_INV] THEN
    ASM_MESON_TAC[RING_MUL_SYM; RING_INV];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_neg K (ring_mul K d (ring_inv K c)):B`; `ring_neg K (ring_1 K):B`;
    `ring_1 K:B`; `ring_0 K:B`] THEN
  ASM_SIMP_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_NEG] THEN
  SUBGOAL_THEN `ring_unit K (c:B)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:B ring`; `c:B`] RING_MUL_RINV) THEN
  MP_TAC(ISPECL [`K:B ring`; `c:B`] RING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ring_inv K (c:B)`,`e:B`) THEN GEN_TAC THEN
  UNDISCH_TAC `(c:B) IN ring_carrier K` THEN
  UNDISCH_TAC `(d:B) IN ring_carrier K` THEN
  RING_TAC);;

let FINITE_ADELE_COMPONENT_IN_CARRIER = prove
 (`!r x (P:A->bool).
        x IN ring_carrier(finite_adele_ring r) /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> x P IN ring_carrier(fraction_ring(adic_completion_ring r P))`,
  REWRITE_TAC[FINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT] THEN
  SMT_TAC[]);;

let FINITE_ADELE_ROW_CLEAR = prove
 (`!r (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) d.
        dedekind_domain r /\
        c IN ring_carrier(finite_adele_ring r) /\
        d IN ring_carrier(finite_adele_ring r) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> ~(c P = ring_0(fraction_ring(adic_completion_ring r P)) /\
                   d P = ring_0(fraction_ring(adic_completion_ring r P))))
        ==> ?k11 k12 k21 k22.
              k11 IN integral_finite_adeles r /\
              k12 IN integral_finite_adeles r /\
              k21 IN integral_finite_adeles r /\
              k22 IN integral_finite_adeles r /\
              ring_sub (finite_adele_ring r)
                (ring_mul (finite_adele_ring r) k11 k22)
                (ring_mul (finite_adele_ring r) k12 k21) =
              ring_1 (finite_adele_ring r) /\
              ring_add (finite_adele_ring r)
                (ring_mul (finite_adele_ring r) c k11)
                (ring_mul (finite_adele_ring r) d k21) =
              ring_0 (finite_adele_ring r)`,
  let adic_field_lemma = prove
   (`!r P:A->bool.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> field(fraction_ring(adic_completion_ring r P))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[field_of_fractions]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal r P /\ ~(P = {ring_0 r})
        ==> ?k11 k12 k21 k22.
              k11 IN IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P)) /\
              k12 IN IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P)) /\
              k21 IN IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P)) /\
              k22 IN IMAGE (ring_fractionate (adic_completion_ring r P)
                             {a | ring_regular (adic_completion_ring r P) a})
                           (ring_carrier(adic_completion_ring r P)) /\
              ring_sub (fraction_ring(adic_completion_ring r P))
                (ring_mul (fraction_ring(adic_completion_ring r P)) k11 k22)
                (ring_mul (fraction_ring(adic_completion_ring r P)) k12 k21) =
              ring_1 (fraction_ring(adic_completion_ring r P)) /\
              ring_add (fraction_ring(adic_completion_ring r P))
                (ring_mul (fraction_ring(adic_completion_ring r P))
                   ((c:(A->bool)->(num->A->bool)#(num->A->bool)->bool) P)
                   k11)
                (ring_mul (fraction_ring(adic_completion_ring r P)) (d P)
                   k21) =
              ring_0 (fraction_ring(adic_completion_ring r P))`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC VALUATION_SUBRING_ROW_CLEAR THEN
    ASM_SIMP_TAC[adic_field_lemma; SUBRING_ADIC_COMPLETION_INTEGERS;
                 FINITE_ADELE_COMPONENT_IN_CARRIER] THEN
    ASM_SMT_TAC[ADIC_COMPLETION_FIELD_INTEGRAL_OR_INV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`f11:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `f12:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `f21:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
    `f22:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
      (f11:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
      (f12:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
      (f21:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
      (f22:(A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
  REWRITE_TAC[integral_finite_adeles; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[FINITE_ADELE_RING; FINITE_ADELE_RING_SUB] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Class number one: a finite idele of a PID is a global element times a     *)
(* unit of O-hat.                                                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_PID_GLOBAL_TIMES_UNIT = prove
 (`!r k (h:A->B) (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool).
        PID r /\ field_of_fractions (r,k) h /\
        ring_unit (finite_adele_ring r) a
        ==> ?y u. y IN ring_carrier k /\ ~(y = ring_0 k) /\
                  ring_unit (subring_generated (finite_adele_ring r)
                                               (integral_finite_adeles r)) u /\
                  a = ring_mul (finite_adele_ring r)
                        (finite_adele_map (r,k) h y) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_DEDEKIND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`]
    FINITE_IDELE_CLASS_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPEC `r:A ring` TRIVIAL_CLASS_GROUP) THEN
  ASM_REWRITE_TAC[TRIVIAL_GROUP] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `r:A ring` GROUP_HOMOMORPHISM_FINITE_IDELE_CLASS) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC
   `a:(A->bool)->(num->A->bool)#(num->A->bool)->bool` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `class_group(r:A ring)` GROUP_ID) THEN
  ASM_REWRITE_TAC[IN_SING] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices with entries in a subring; absorbing an upper triangular   *)
(* matrix.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RING_MAT2_UPPER_TRIANGULAR_ABSORB = prove
 (`!(K:B ring) (R:C ring) O (f:B->C) y1 y2 q u1 u2 x.
        field K /\ ring_homomorphism(K,R) f /\ O subring_of R /\
        y1 IN ring_carrier K /\ ~(y1 = ring_0 K) /\
        y2 IN ring_carrier K /\ ~(y2 = ring_0 K) /\ q IN ring_carrier K /\
        ring_unit (subring_generated R O) u1 /\
        ring_unit (subring_generated R O) u2 /\ x IN ring_carrier R /\
        ring_sub R (ring_mul R (ring_mul R x (ring_inv R u2))
                      (ring_inv R (f y1))) (f q) IN O
        ==> ring_mat2 (ring_inv K y1)
              (ring_neg K (ring_mul K q (ring_inv K y2))) (ring_0 K)
              (ring_inv K y2) IN group_carrier(general_linear_group K) /\
            ring_mul R u2
              (ring_sub R (ring_mul R (ring_mul R x (ring_inv R u2))
                             (ring_inv R (f y1))) (f q)) IN O /\
            ring_matrix_mul R
              (ring_matrix_map f
                (ring_mat2 (ring_inv K y1)
                   (ring_neg K (ring_mul K q (ring_inv K y2))) (ring_0 K)
                   (ring_inv K y2)))
              (ring_mat2 (ring_mul R (f y1) u1) x (ring_0 R)
                         (ring_mul R (f y2) u2)) =
            ring_mat2 u1
              (ring_mul R u2
                (ring_sub R (ring_mul R (ring_mul R x (ring_inv R u2))
                               (ring_inv R (f y1))) (f q)))
              (ring_0 R) u2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u1:C) IN O /\ ring_unit R u1 /\ ring_inv R u1 IN O /\
    (u2:C) IN O /\ ring_unit R u2 /\ ring_inv R u2 IN O`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:C. z IN O ==> z IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K (y1:B) /\ ring_unit K (y2:B)` STRIP_ASSUME_TAC
  THENL [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit R (f(y1:B):C) /\ ring_unit R (f(y2:B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->C) q IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv K (y1:B) IN ring_carrier K /\
                ring_inv K (y2:B) IN ring_carrier K` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul K q (ring_inv K (y2:B)) IN ring_carrier K /\
                ring_neg K (ring_mul K q (ring_inv K (y2:B))) IN ring_carrier K`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `f(y1:B) IN ring_carrier R /\ f(y2:B) IN ring_carrier R /\
    ring_inv R (f(y1:B)) IN ring_carrier R /\
    ring_inv R (f(y2:B)) IN ring_carrier R /\
    ring_inv R (u2:C) IN ring_carrier R /\
    (u1:C) IN ring_carrier R /\ (u2:C) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul R ((f:B->C) q) (ring_inv R (f y2)) IN ring_carrier R /\
    ring_neg R (ring_mul R ((f:B->C) q) (ring_inv R (f y2))) IN
    ring_carrier R /\
    ring_mul R (f(y1:B)) u1 IN ring_carrier R /\
    ring_mul R (f(y2:B)) u2 IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_NEG]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_INV; RING_NEG; RING_MUL; RING_0; RING_MUL_RZERO;
                 RING_SUB_RZERO] THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV];
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  FIRST_ASSUM(fun ad5_th ->
    ASM_SIMP_TAC(map (fun ad5_t -> MATCH_MP ad5_t ad5_th)
    [RING_HOMOMORPHISM_INV; RING_HOMOMORPHISM_NEG; RING_HOMOMORPHISM_MUL;
     RING_HOMOMORPHISM_0])) THEN
  SUBGOAL_THEN
   `ring_mul R (f(y1:B)) (ring_inv R (f y1)) = ring_1 R /\
    ring_mul R (f(y2:B)) (ring_inv R (f y2)) = ring_1 R /\
    ring_mul R (u2:C) (ring_inv R u2) = ring_1 R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_RINV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_INV; RING_NEG; RING_MUL; RING_0] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  MAP_EVERY (fun t -> UNDISCH_TAC t)
   [`ring_mul R (f(y1:B)) (ring_inv R (f y1)) = ring_1 (R:C ring)`;
    `ring_mul R (f(y2:B)) (ring_inv R (f y2)) = ring_1 (R:C ring)`;
    `ring_mul R (u2:C) (ring_inv R u2) = ring_1 R`;
    `f(y1:B) IN ring_carrier (R:C ring)`; `f(y2:B) IN ring_carrier (R:C ring)`;
    `ring_inv R (f(y1:B)) IN ring_carrier (R:C ring)`;
    `ring_inv R (f(y2:B)) IN ring_carrier (R:C ring)`;
    `ring_inv R (u2:C) IN ring_carrier R`;
    `(f:B->C) q IN ring_carrier R`; `(x:C) IN ring_carrier R`;
    `(u1:C) IN ring_carrier R`; `(u2:C) IN ring_carrier R`] THEN
  RING_TAC);;

let RING_MATRIX_MUL_MAT2_IN_SUBRING = prove
 (`!(R:C ring) O a b c d a' b' c' d'.
        O subring_of R /\ a IN O /\ b IN O /\ c IN O /\ d IN O /\
        a' IN O /\ b' IN O /\ c' IN O /\ d' IN O
        ==> ?p q s t. ring_matrix_mul R (ring_mat2 a b c d)
                                        (ring_mat2 a' b' c' d') =
                      ring_mat2 p q s t /\
                      p IN O /\ q IN O /\ s IN O /\ t IN O`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:C. z IN O ==> z IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2] THEN
  REWRITE_TAC[RING_MAT2_EQ; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM;
              UNWIND_THM1] THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]);;

let RING_MATRIX_INV_MAT2_IN_SUBRING = prove
 (`!(R:C ring) O a b c d.
        O subring_of R /\ a IN O /\ b IN O /\ c IN O /\ d IN O /\
        ring_inv R (ring_sub R (ring_mul R a d) (ring_mul R b c)) IN O
        ==> ?p q s t. ring_matrix_inv R (ring_mat2 a b c d) =
                      ring_mat2 p q s t /\
                      p IN O /\ q IN O /\ s IN O /\ t IN O`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:C. z IN O ==> z IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2] THEN
  REWRITE_TAC[RING_MAT2_EQ; GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM;
              UNWIND_THM1] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_NEG]);;

let RING_MAT2_ENTRIES_IN = prove
 (`!(m:C^2^2) O.
        (?p q s t. m = ring_mat2 p q s t /\
                   p IN O /\ q IN O /\ s IN O /\ t IN O)
        ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> m$i$j IN O`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RING_MAT2_COMPONENT]);;

let RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP = prove
 (`!(K:B ring) (R:C ring) (f:B->C) (m:B^N^N).
        ring_homomorphism(K,R) f /\
        m IN group_carrier(general_linear_group K)
        ==> ring_matrix_map f m IN group_carrier(general_linear_group R)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `K:B ring` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
    THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    MP_TAC(ISPECL [`K:B ring`; `R:C ring`; `f:B->C`; `m:B^N^N`]
      RING_MATRIX_DET_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_MESON_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]]);;

let RING_MAT2_BOTTOM_ROW_CORRECTION = prove
 (`!(R:C ring) o1 b1 h11 h12 h21 h22 u v A B C D.
        o1 subring_of R /\ b1 SUBSET o1 /\
        (!x y. x IN b1 /\ y IN b1 ==> ring_add R x y IN b1) /\
        (!x y. x IN o1 /\ y IN b1 ==> ring_mul R x y IN b1) /\
        h11 IN o1 /\ h12 IN o1 /\ h21 IN o1 /\ h22 IN o1 /\
        u IN o1 /\ v IN o1 /\ A IN o1 /\ B IN o1 /\ C IN o1 /\ D IN o1 /\
        ring_add R (ring_mul R u h11) (ring_mul R v h21) = ring_0 R /\
        ring_add R (ring_mul R u h12) (ring_mul R v h22) = ring_1 R /\
        ring_sub R (ring_mul R A D) (ring_mul R B C) = ring_1 R /\
        ring_sub R C u IN b1 /\ ring_sub R D v IN b1
        ==> ring_add R (ring_mul R C h11) (ring_mul R D h21) IN b1 /\
            ring_sub R (ring_add R (ring_mul R C h12) (ring_mul R D h22))
                       (ring_1 R) IN b1 /\
            ring_add R (ring_mul R u D) (ring_mul R v (ring_neg R C))
            IN b1 /\
            ring_sub R (ring_add R (ring_mul R u (ring_neg R B))
                                   (ring_mul R v A))
                       (ring_1 R) IN b1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `o1 SUBSET ring_carrier(R:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(h11:C) IN ring_carrier R /\ h12 IN ring_carrier R /\
    h21 IN ring_carrier R /\ h22 IN ring_carrier R /\
    u IN ring_carrier R /\ v IN ring_carrier R /\
    A IN ring_carrier R /\ B IN ring_carrier R /\
    C IN ring_carrier R /\ D IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg R (v:C) IN o1 /\ ring_neg R (A:C) IN o1`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[IN_SUBRING_NEG]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_add R (ring_mul R C h11) (ring_mul R D h21) =
      ring_add R (ring_mul R h11 (ring_sub R C u))
                 (ring_mul R h21 (ring_sub R D (v:C)))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `ring_sub R (ring_add R (ring_mul R C h12) (ring_mul R D h22))
                 (ring_1 R) =
      ring_add R (ring_mul R h12 (ring_sub R C u))
                 (ring_mul R h22 (ring_sub R D (v:C)))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `ring_add R (ring_mul R u D) (ring_mul R v (ring_neg R C)) =
      ring_add R (ring_mul R u (ring_sub R D v))
                 (ring_mul R (ring_neg R v) (ring_sub R C (u:C)))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[]];
    SUBGOAL_THEN
     `ring_sub R (ring_add R (ring_mul R u (ring_neg R B))
                            (ring_mul R v A))
                 (ring_1 R) =
      ring_add R (ring_mul R (ring_neg R A) (ring_sub R D v))
                 (ring_mul R B (ring_sub R C (u:C)))`
    SUBST1_TAC THENL [RING_TAC; ASM_SIMP_TAC[]]]);;

let RING_MATRIX_INV_MAT2_ROW2 = prove
 (`!(R:C ring) (m:C^2^2).
        m IN group_carrier(general_linear_group R)
        ==> ring_add R (ring_mul R ((ring_matrix_inv R m)$2$1) (m$1$1))
                       (ring_mul R ((ring_matrix_inv R m)$2$2) (m$2$1)) =
            ring_0 R /\
            ring_add R (ring_mul R ((ring_matrix_inv R m)$2$1) (m$1$2))
                       (ring_mul R ((ring_matrix_inv R m)$2$2) (m$2$2)) =
            ring_1 R`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2] THEN
  REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_MAT2_COMPONENT] THEN
  SUBGOAL_THEN
   `ring_inv R (ring_sub R (ring_mul R a d) (ring_mul R b c)) IN
    ring_carrier(R:C ring)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_INV; RING_SUB; RING_MUL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV) THEN RING_TAC);;

let GENERAL_LINEAR_GROUP_MAT2_ROW_CORRECTION = prove
 (`!(R:C ring) o1 b1 (m:C^2^2) A B C D.
        o1 subring_of R /\ b1 SUBSET o1 /\
        (!x y. x IN b1 /\ y IN b1 ==> ring_add R x y IN b1) /\
        (!x y. x IN o1 /\ y IN b1 ==> ring_mul R x y IN b1) /\
        m IN group_carrier(general_linear_group R) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> m$i$j IN o1 /\ (ring_matrix_inv R m)$i$j IN o1) /\
        A IN o1 /\ B IN o1 /\ C IN o1 /\ D IN o1 /\
        ring_sub R (ring_mul R A D) (ring_mul R B C) = ring_1 R /\
        ring_sub R C ((ring_matrix_inv R m)$2$1) IN b1 /\
        ring_sub R D ((ring_matrix_inv R m)$2$2) IN b1
        ==> ring_matrix_mul R (ring_mat2 A B C D) m
            IN group_carrier(general_linear_group R) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> (ring_matrix_mul R (ring_mat2 A B C D) m)$i$j IN o1) /\
            (ring_matrix_mul R (ring_mat2 A B C D) m)$2$1 IN b1 /\
            ring_sub R ((ring_matrix_mul R (ring_mat2 A B C D) m)$2$2)
                       (ring_1 R) IN b1 /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> (ring_matrix_inv R
                         (ring_matrix_mul R (ring_mat2 A B C D) m))$i$j
                       IN o1) /\
            (ring_matrix_inv R (ring_matrix_mul R (ring_mat2 A B C D) m))$2$1
            IN b1 /\
            ring_sub R ((ring_matrix_inv R
                          (ring_matrix_mul R (ring_mat2 A B C D) m))$2$2)
                       (ring_1 R) IN b1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_MATRIX_INV_MAT2_ROW2) THEN
  SUBGOAL_THEN `o1 SUBSET ring_carrier(R:C ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_1_2_2]) THEN
  SUBGOAL_THEN
   `(m:C^2^2)$1$1 IN o1 /\ m$1$2 IN o1 /\ m$2$1 IN o1 /\ m$2$2 IN o1 /\
    (ring_matrix_inv R m)$1$1 IN o1 /\ (ring_matrix_inv R m)$1$2 IN o1 /\
    (ring_matrix_inv R m)$2$1 IN o1 /\ (ring_matrix_inv R m)$2$2 IN o1 /\
    ring_neg R B IN o1 /\ ring_neg R C IN o1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBRING_NEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:C^2^2)$1$1 IN ring_carrier R /\ m$1$2 IN ring_carrier R /\
    m$2$1 IN ring_carrier R /\ m$2$2 IN ring_carrier R /\
    (ring_matrix_inv R m)$1$1 IN ring_carrier R /\
    (ring_matrix_inv R m)$1$2 IN ring_carrier R /\
    (ring_matrix_inv R m)$2$1 IN ring_carrier R /\
    (ring_matrix_inv R m)$2$2 IN ring_carrier R /\
    A IN ring_carrier R /\ B IN ring_carrier R /\
    C IN ring_carrier R /\ D IN ring_carrier R /\
    ring_neg R B IN ring_carrier R /\ ring_neg R C IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 A B C D IN group_carrier(general_linear_group(R:C ring))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_UNIT_1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv R (ring_matrix_mul R (ring_mat2 A B C D) (m:C^2^2)) =
    ring_mat2
     (ring_add R (ring_mul R ((ring_matrix_inv R m)$1$1) D)
                 (ring_mul R ((ring_matrix_inv R m)$1$2) (ring_neg R C)))
     (ring_add R (ring_mul R ((ring_matrix_inv R m)$1$1) (ring_neg R B))
                 (ring_mul R ((ring_matrix_inv R m)$1$2) A))
     (ring_add R (ring_mul R ((ring_matrix_inv R m)$2$1) D)
                 (ring_mul R ((ring_matrix_inv R m)$2$2) (ring_neg R C)))
     (ring_add R (ring_mul R ((ring_matrix_inv R m)$2$1) (ring_neg R B))
                 (ring_mul R ((ring_matrix_inv R m)$2$2) A))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`general_linear_group(R:C ring):(C^2^2)group`;
                   `ring_mat2 A B C (D:C)`; `m:C^2^2`] GROUP_INV_MUL) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_inv R (ring_mat2 A B C D) =
      ring_mat2 D (ring_neg R B) (ring_neg R C) (A:C)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_INV_1; RING_MUL_LID];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_MAT2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R (ring_mat2 A B C D) (m:C^2^2) =
    ring_mat2 (ring_add R (ring_mul R A (m$1$1)) (ring_mul R B (m$2$1)))
              (ring_add R (ring_mul R A (m$1$2)) (ring_mul R B (m$2$2)))
              (ring_add R (ring_mul R C (m$1$1)) (ring_mul R D (m$2$1)))
              (ring_add R (ring_mul R C (m$1$2)) (ring_mul R D (m$2$2)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    MATCH_MP_TAC RING_MATRIX_MUL_MAT2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MAT2_COMPONENT; FORALL_1_2_2] THEN
  MP_TAC(ISPECL [`R:C ring`; `o1:C->bool`; `b1:C->bool`;
                 `(m:C^2^2)$1$1`; `(m:C^2^2)$1$2`; `(m:C^2^2)$2$1`;
                 `(m:C^2^2)$2$2`; `(ring_matrix_inv R (m:C^2^2))$2$1`;
                 `(ring_matrix_inv R (m:C^2^2))$2$2`;
                 `A:C`; `B:C`; `C:C`; `D:C`]
    RING_MAT2_BOTTOM_ROW_CORRECTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]);;

let RING_DET2_DEFECT_APPROX = prove
 (`!(R:C ring) o1 m0 xa xb xc xd ya yb yc yd u v p q.
        o1 subring_of R /\
        m0 IN o1 /\ xa IN o1 /\ xb IN o1 /\ xc IN o1 /\ xd IN o1 /\
        ya IN o1 /\ yb IN o1 /\ yc IN o1 /\ yd IN o1 /\
        u IN o1 /\ v IN o1 /\ p IN o1 /\ q IN o1 /\
        q = ring_add R xa (ring_mul R m0 ya) /\
        ring_neg R p = ring_add R xb (ring_mul R m0 yb) /\
        u = ring_add R xc (ring_mul R m0 yc) /\
        v = ring_add R xd (ring_mul R m0 yd) /\
        ring_add R (ring_mul R u p) (ring_mul R v q) = ring_1 R
        ==> ?w0. w0 IN o1 /\
                 ring_sub R (ring_sub R (ring_mul R xa xd) (ring_mul R xb xc))
                            (ring_1 R) = ring_mul R m0 w0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC
   `ring_sub (R:C ring)
     (ring_add R (ring_add R (ring_mul R xc yb) (ring_mul R yc xb))
                 (ring_mul R m0 (ring_mul R yc yb)))
     (ring_add R (ring_add R (ring_mul R xd ya) (ring_mul R yd xa))
                 (ring_mul R m0 (ring_mul R yd ya)))` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC IN_SUBRING_SUB ORELSE MATCH_MP_TAC IN_SUBRING_ADD ORELSE
           MATCH_MP_TAC IN_SUBRING_MUL ORELSE CONJ_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `m0 IN ring_carrier(R:C ring) /\ xa IN ring_carrier R /\
    xb IN ring_carrier R /\ xc IN ring_carrier R /\ xd IN ring_carrier R /\
    ya IN ring_carrier R /\ yb IN ring_carrier R /\ yc IN ring_carrier R /\
    yd IN ring_carrier R /\ u IN ring_carrier R /\ v IN ring_carrier R /\
    p IN ring_carrier R /\ q IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  RING_TAC);;

let RATIONAL_FIELD_HOMOMORPHISM_DET2 = prove
 (`!(R:C ring) (h:real->C) x y z w.
        ring_homomorphism(rational_field,R) h /\
        rational x /\ rational y /\ rational z /\ rational w
        ==> h(x * y - z * w) =
            ring_sub R (ring_mul R (h x) (h y)) (ring_mul R (h z) (h w)) /\
            h(x * y - z * w - &1) =
            ring_sub R (ring_sub R (ring_mul R (h x) (h y))
                                   (ring_mul R (h z) (h w)))
                       (ring_1 R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x IN ring_carrier rational_field /\ y IN ring_carrier rational_field /\
    z IN ring_carrier rational_field /\ w IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul rational_field x y IN ring_carrier rational_field /\
    ring_mul rational_field z w IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:real) * y - z * w =
    ring_sub rational_field (ring_mul rational_field x y)
                            (ring_mul rational_field z w) /\
    (x:real) * y - z * w - &1 =
    ring_sub rational_field
     (ring_sub rational_field (ring_mul rational_field x y)
                              (ring_mul rational_field z w))
     (ring_1 rational_field)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ring_sub; RATIONAL_FIELD_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_1 th; RING_SUB; RING_1]));;

let RATIONAL_FIELD_HOMOMORPHISM_CONGRUENCE = prove
 (`!(R:C ring) (h:real->C) x y m s b.
        ring_homomorphism(rational_field,R) h /\
        rational x /\ rational y /\ rational m /\ rational s /\
        b IN ring_carrier R /\ y - x = m * s
        ==> ring_sub R (h y) (ring_add R (h x) (ring_mul R (h m) b)) =
            ring_mul R (ring_sub R (h s) b) (h m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `y = ring_add rational_field x (ring_mul rational_field m s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RATIONAL_FIELD_CLAUSES] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `x IN ring_carrier rational_field /\ m IN ring_carrier rational_field /\
    s IN ring_carrier rational_field`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                 MATCH_MP RING_HOMOMORPHISM_MUL th; RING_MUL]) THEN
  SUBGOAL_THEN
   `(h:real->C) x IN ring_carrier R /\ h m IN ring_carrier R /\
    h s IN ring_carrier R`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RING_TAC);;

let GENERAL_LINEAR_GROUP_MATRIX_MAP_REDUCE = prove
 (`!(Q0:B ring) (R:C ring) (f:B->C) (c0:B^N^N) (g:C^N^N) sset.
        ring_homomorphism(Q0,R) f /\
        c0 IN group_carrier(general_linear_group Q0) /\
        g IN group_carrier(general_linear_group R) /\
        (?m. m IN group_carrier(general_linear_group Q0) /\
             ring_matrix_mul R (ring_matrix_map f m)
               (ring_matrix_mul R (ring_matrix_map f c0) g) IN sset)
        ==> ?c. c IN group_carrier(general_linear_group Q0) /\
                ring_matrix_mul R (ring_matrix_map f c) g IN sset`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `ring_matrix_mul (Q0:B ring) (m:B^N^N) (c0:B^N^N)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:B->C) (m:B^N^N) IN
    group_carrier(general_linear_group R) /\
    ring_matrix_map f (c0:B^N^N) IN group_carrier(general_linear_group R)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `Q0:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q0:B ring`; `R:C ring`; `f:B->C`; `m:B^N^N`; `c0:B^N^N`]
    RING_MATRIX_MAP_MUL) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The infinite part of an adele at a complex embedding.                     *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_ADELE_FST_EVAL = prove
 (`!(k:A ring) (s:A->complex).
        s IN complex_embeddings k
        ==> ring_homomorphism(adele_ring k,complex_ring)
             (\x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool). FST x s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). FST x s) =
    (\z:(A->complex)->complex. z s) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `infinite_adele_ring(k:A ring)` THEN
  REWRITE_TAC[adele_ring; RING_HOMOMORPHISM_FST] THEN
  REWRITE_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV] THEN
  REWRITE_TAC[CONJUNCT2 INFINITE_ADELE_RING] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

let ADELE_RING_FST_UNIT_REAL_PLACE = prove
 (`!(k:A ring)
    (a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) s.
        ring_unit (adele_ring k) a /\ s IN real_embeddings k
        ==> real(FST a s) /\ ~(FST a s = Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_unit] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [REAL_EMBEDDINGS_CNJ]) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `FST(a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) IN
       ring_carrier(infinite_adele_ring(k:A ring))` MP_TAC THENL
     [MP_TAC(ISPECL [`infinite_adele_ring(k:A ring)`;
                     `finite_adele_ring(ring_of_integers(k:A ring))`]
        RING_HOMOMORPHISM_FST) THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
                  GSYM adele_ring] THEN
      ASM_MESON_TAC[];
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; REAL_CNJ] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:A->complex`]
    RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN BETA_TAC THEN
  DISCH_THEN(MP_TAC o SPECL
   [`a:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC);;

let ADELE_RING_FST_DET_ADELE_MAP_MUL = prove
 (`!(k:A ring) (c:A^N^N)
    (g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) s.
        number_field k /\
        c IN group_carrier(general_linear_group k) /\
        g IN group_carrier(general_linear_group(adele_ring k)) /\
        s IN complex_embeddings k
        ==> ring_matrix_det complex_ring
             ((lambda i j.
                FST((ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) c) g)$i$j) s)
              :complex^N^N) =
            s(ring_matrix_det k c) * FST(ring_matrix_det (adele_ring k) g) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADELE_FST_EVAL) THEN
  SUBGOAL_THEN `ring_homomorphism(k,adele_ring k) (adele_map(k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (adele_map k) (c:A^N^N) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (c:A^N^N))
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N) IN
    group_carrier(general_linear_group(adele_ring k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`; `complex_ring`;
    `\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). FST x (s:A->complex)`;
    `ring_matrix_mul (adele_ring k) (ring_matrix_map (adele_map k) (c:A^N^N))
      (g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)`]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o BETA_RULE o
    GEN_REWRITE_RULE (LAND_CONV o RAND_CONV) [ring_matrix_map]) THEN
  MP_TAC(ISPECL [`adele_ring(k:A ring)`;
    `ring_matrix_map (adele_map k) (c:A^N^N)`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N`]
    RING_MATRIX_DET_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring(k:A ring)`; `complex_ring`;
    `\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). FST x (s:A->complex)`]
   RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; RING_MATRIX_DET]) THEN
  MP_TAC(ISPECL [`k:A ring`; `adele_ring(k:A ring)`; `adele_map(k:A ring)`;
                 `c:A^N^N`] RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[adele_map; infinite_adele_map; RESTRICTION] THEN
  BETA_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Strong approximation for GL_2: the generic assembly, the finite adeles of *)
(* a PID and the rationals.                                                  *)
(* ------------------------------------------------------------------------- *)

let STRONG_APPROXIMATION_GL2_GENERIC = prove
 (`!(K:B ring) (R:C ring) O (f:B->C).
        field K /\ ring_homomorphism(K,R) f /\ O subring_of R /\
        (!a b c d.
           ring_mat2 a b c d IN group_carrier(general_linear_group R)
           ==> ?k11 k12 k21 k22.
                 k11 IN O /\ k12 IN O /\ k21 IN O /\ k22 IN O /\
                 ring_sub R (ring_mul R k11 k22) (ring_mul R k12 k21) =
                 ring_1 R /\
                 ring_add R (ring_mul R c k11) (ring_mul R d k21) =
                 ring_0 R) /\
        (!a. ring_unit R a
             ==> ?y u. y IN ring_carrier K /\ ~(y = ring_0 K) /\
                       ring_unit (subring_generated R O) u /\
                       a = ring_mul R (f y) u) /\
        (!a. a IN ring_carrier R
             ==> ?q. q IN ring_carrier K /\ ring_sub R a (f q) IN O)
        ==> !g. g IN group_carrier(general_linear_group R:(C^2^2)group)
                ==> ?cg. cg IN group_carrier(general_linear_group K) /\
                         !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                               ==> (ring_matrix_mul R (ring_matrix_map f cg)
                                      g)$i$j IN O /\
                                   (ring_matrix_inv R
                                     (ring_matrix_mul R (ring_matrix_map f cg)
                                        g))$i$j IN O`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "row")
   (CONJUNCTS_THEN2 (LABEL_TAC "cls") (LABEL_TAC "apx")))))) THEN
  X_GEN_TAC `g:C^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z:C. z IN O ==> z IN ring_carrier R` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPEC `g:C^2^2` RING_MAT2_EXPAND) THEN
  MAP_EVERY ABBREV_TAC
   [`a = (g:C^2^2)$1$1`; `b = (g:C^2^2)$1$2`; `c = (g:C^2^2)$2$1`;
    `d = (g:C^2^2)$2$2`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 a b c d IN group_carrier(general_linear_group (R:C ring))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "row" (MP_TAC o SPECL [`a:C`; `b:C`; `c:C`; `d:C`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[LEFT_IMP_EXISTS_THM]]
  THEN
  MAP_EVERY X_GEN_TAC [`k11:C`; `k12:C`; `k21:C`; `k22:C`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_GENERAL_LINEAR_GROUP_MAT2] o
    check (fun th -> concl th =
      `ring_mat2 a b c d IN group_carrier(general_linear_group (R:C ring))`))
  THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_mat2 (k11:C) k12 k21 k22 IN
    group_carrier(general_linear_group (R:C ring))` ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R (g:C^2^2) (ring_mat2 k11 k12 k21 k22) =
    ring_mat2 (ring_add R (ring_mul R a k11) (ring_mul R b k21))
              (ring_add R (ring_mul R a k12) (ring_mul R b k22))
              (ring_0 R)
              (ring_add R (ring_mul R c k12) (ring_mul R d (k22:C)))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2];
    ALL_TAC] THEN
  ABBREV_TAC `al = ring_add R (ring_mul R a k11) (ring_mul R b k21):C` THEN
  ABBREV_TAC `x = ring_add R (ring_mul R a k12) (ring_mul R b k22):C` THEN
  ABBREV_TAC `be = ring_add R (ring_mul R c k12) (ring_mul R d k22):C` THEN
  SUBGOAL_THEN `ring_matrix_mul R (g:C^2^2) (ring_mat2 k11 k12 k21 k22) IN
                group_carrier(general_linear_group (R:C ring))` MP_TAC THENL
   [ASM_MESON_TAC[GROUP_MUL; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit R (al:C) /\ ring_unit R (be:C)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `ring_unit R (ring_sub R (ring_mul R al be)
                                (ring_mul R x (ring_0 R)):C)` THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_MUL; RING_UNIT_MUL_EQ];
    ALL_TAC] THEN
  USE_THEN "cls" (MP_TAC o SPEC `al:C`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:B` (X_CHOOSE_THEN `u1:C` STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "cls" (MP_TAC o SPEC `be:C`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y2:B` (X_CHOOSE_THEN `u2:C` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(u1:C) IN O /\ ring_unit R u1 /\ ring_inv R u1 IN O /\
    (u2:C) IN O /\ ring_unit R u2 /\ ring_inv R u2 IN O`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_SUBRING_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit R (f(y1:B):C)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN EXISTS_TAC `K:B ring` THEN
    ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  REMOVE_THEN "apx" (MP_TAC o SPEC
   `ring_mul R (ring_mul R x (ring_inv R u2)) (ring_inv R (f(y1:B))):C`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_INV; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`K:B ring`; `R:C ring`; `O:C->bool`; `f:B->C`; `y1:B`;
                 `y2:B`; `q:B`; `u1:C`; `u2:C`; `x:C`]
    RING_MAT2_UPPER_TRIANGULAR_ABSORB) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `cg = ring_mat2 (ring_inv K y1)
          (ring_neg K (ring_mul K q (ring_inv K y2))) (ring_0 K)
          (ring_inv K (y2:B))` THEN
  ABBREV_TAC
   `z = ring_mul R u2 (ring_sub R (ring_mul R (ring_mul R x (ring_inv R u2))
                          (ring_inv R (f(y1:B)))) (f(q:B))):C` THEN
  STRIP_TAC THEN EXISTS_TAC `cg:B^2^2` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SYM o check (is_eq o concl)) THEN
  SUBST1_TAC(SYM(ASSUME `al = ring_mul R (f(y1:B)) (u1:C)`)) THEN
  SUBST1_TAC(SYM(ASSUME `be = ring_mul R (f(y2:B)) (u2:C)`)) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> concl th =
     `ring_matrix_mul R (g:C^2^2) (ring_mat2 k11 k12 k21 k22) =
      ring_mat2 al x (ring_0 R) (be:C)`)) THEN
  DISCH_TAC THEN
  ABBREV_TAC `cc = ring_matrix_map (f:B->C) (cg:B^2^2)` THEN
  SUBGOAL_THEN `(cc:C^2^2) IN group_carrier(general_linear_group (R:C ring))`
  ASSUME_TAC THENL
   [EXPAND_TAC "cc" THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `K:B ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 u1 z (ring_0 R) (u2:C) IN
    group_carrier(general_linear_group R)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL; RING_MUL_RZERO; RING_SUB_RZERO;
                 RING_UNIT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul R (cc:C^2^2) (ring_mat2 a b c d) =
    ring_matrix_mul R (ring_mat2 u1 z (ring_0 R) (u2:C))
                      (ring_matrix_inv R (ring_mat2 k11 k12 k21 k22))`
  SUBST1_TAC THENL
   [UNDISCH_TAC
     `ring_mat2 u1 z (ring_0 R) (u2:C) =
      ring_matrix_mul R (cc:C^2^2)
        (ring_matrix_mul R (g:C^2^2) (ring_mat2 k11 k12 k21 k22))` THEN
    DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `(g:C^2^2) = ring_mat2 a b c d` THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP));
                GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_MUL; GROUP_INV;
                 GROUP_MUL_RINV; GROUP_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_inv R
      (ring_matrix_mul R (ring_mat2 u1 z (ring_0 R) (u2:C))
                         (ring_matrix_inv R (ring_mat2 k11 k12 k21 k22))) =
    ring_matrix_mul R (ring_mat2 k11 k12 k21 k22)
      (ring_matrix_inv R (ring_mat2 u1 z (ring_0 R) u2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM(el 3 (CONJUNCTS GENERAL_LINEAR_GROUP));
                GSYM(el 2 (CONJUNCTS GENERAL_LINEAR_GROUP))] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:C ring`; `O:C->bool`; `k11:C`; `k12:C`; `k21:C`; `k22:C`]
    RING_MATRIX_INV_MAT2_IN_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_INV_1; IN_SUBRING_1]; REWRITE_TAC[LEFT_IMP_EXISTS_THM]]
  THEN
  MAP_EVERY X_GEN_TAC [`p1:C`; `p2:C`; `p3:C`; `p4:C`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:C ring`; `O:C->bool`; `u1:C`; `z:C`; `ring_0 R:C`;
                 `u2:C`] RING_MATRIX_INV_MAT2_IN_SUBRING) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL; RING_MUL_RZERO; RING_SUB_RZERO;
                 RING_INV_MUL] THEN
    ASM_SIMP_TAC[IN_SUBRING_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`t1:C`; `t2:C`; `t3:C`; `t4:C`] THEN STRIP_TAC THEN
  REWRITE_TAC[ASSUME `ring_matrix_inv R (ring_mat2 k11 k12 k21 k22) =
                      ring_mat2 p1 p2 p3 (p4:C)`;
              ASSUME `ring_matrix_inv R (ring_mat2 u1 z (ring_0 R) u2) =
                      ring_mat2 t1 t2 t3 (t4:C)`] THEN
  MP_TAC(ISPECL [`R:C ring`; `O:C->bool`; `u1:C`; `z:C`; `ring_0 R:C`; `u2:C`;
                 `p1:C`; `p2:C`; `p3:C`; `p4:C`]
    RING_MATRIX_MUL_MAT2_IN_SUBRING) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MAT2_ENTRIES_IN) THEN
  MP_TAC(ISPECL [`R:C ring`; `O:C->bool`; `k11:C`; `k12:C`; `k21:C`; `k22:C`;
                 `t1:C`; `t2:C`; `t3:C`; `t4:C`]
    RING_MATRIX_MUL_MAT2_IN_SUBRING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_MAT2_ENTRIES_IN) THEN
  SMT_TAC[]);;

let FINITE_ADELE_GL2_ROW_NONZERO = prove
 (`!r (a:(A->bool)->(num->A->bool)#(num->A->bool)->bool) b c d P.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_mat2 a b c d IN
        group_carrier(general_linear_group(finite_adele_ring r))
        ==> ~(c P = ring_0(fraction_ring(adic_completion_ring r P)) /\
              d P = ring_0(fraction_ring(adic_completion_ring r P)))`,
  let adic_field_lemma = prove
   (`!r P:A->bool.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
        ==> field(fraction_ring(adic_completion_ring r P))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
    ASM_SIMP_TAC[field_of_fractions]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `ring_unit (finite_adele_ring r)
     (ring_sub (finite_adele_ring r)
       (ring_mul (finite_adele_ring r) a d)
       (ring_mul (finite_adele_ring r) b
          (c:(A->bool)->(num->A->bool)#(num->A->bool)->bool)))` THEN
  REWRITE_TAC[RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT;
              IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[FINITE_ADELE_RING; FINITE_ADELE_RING_SUB; RESTRICTION;
                  IN_ELIM_THM] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; FINITE_ADELE_COMPONENT_IN_CARRIER;
               RING_0; RING_UNIT_0] THEN
  ASM_MESON_TAC[adic_field_lemma; FIELD_IMP_NONTRIVIAL_RING]);;

let STRONG_APPROXIMATION_GL2_FINITE_INTEGRAL = prove
 (`!r k (h:A->B)
     (g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2).
        PID r /\ field_of_fractions (r,k) h /\
        g IN group_carrier(general_linear_group(finite_adele_ring r))
        ==> ?c. c IN group_carrier(general_linear_group k) /\
                !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                      ==> (ring_matrix_mul (finite_adele_ring r)
                            (ring_matrix_map (finite_adele_map (r,k) h) c)
                            g)$i$j IN integral_finite_adeles r /\
                          (ring_matrix_inv (finite_adele_ring r)
                            (ring_matrix_mul (finite_adele_ring r)
                              (ring_matrix_map (finite_adele_map (r,k) h) c)
                              g))$i$j IN integral_finite_adeles r`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(r:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PID_IMP_DEDEKIND]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `finite_adele_ring (r:A ring)`;
                 `integral_finite_adeles (r:A ring)`;
                 `finite_adele_map (r:A ring,k:B ring) h`]
    STRONG_APPROXIMATION_GL2_GENERIC) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[field_of_fractions];
      ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
      REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
      MAP_EVERY X_GEN_TAC
       [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `c:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `d:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      DISCH_TAC THEN MATCH_MP_TAC FINITE_ADELE_ROW_CLEAR THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_MAT2]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[IN_GENERAL_LINEAR_GROUP_MAT2]; ALL_TAC] THEN
      X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC FINITE_ADELE_GL2_ROW_NONZERO THEN
      MAP_EVERY EXISTS_TAC
       [`a:(A->bool)->(num->A->bool)#(num->A->bool)->bool`;
        `b:(A->bool)->(num->A->bool)#(num->A->bool)->bool`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_IDELE_PID_GLOBAL_TIMES_UNIT THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_ADELE_APPROXIMATION THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC
     `g:((A->bool)->(num->A->bool)#(num->A->bool)->bool)^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC]]);;

let STRONG_APPROXIMATION_GL2_RAT_FINITE_INTEGRAL = prove
 (`!g:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2.
        g IN group_carrier(general_linear_group
               (finite_adele_ring(ring_of_integers rational_field)))
        ==> ?c. c IN group_carrier(general_linear_group rational_field) /\
                !i j.
                  1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> (ring_matrix_mul
                        (finite_adele_ring(ring_of_integers rational_field))
                        (ring_matrix_map
                          (finite_adele_map
                            (ring_of_integers rational_field,rational_field)
                            I) c) g)$i$j IN
                      integral_finite_adeles(ring_of_integers rational_field)
                      /\
                      (ring_matrix_inv
                        (finite_adele_ring(ring_of_integers rational_field))
                        (ring_matrix_mul
                          (finite_adele_ring(ring_of_integers rational_field))
                          (ring_matrix_map
                            (finite_adele_map
                              (ring_of_integers rational_field,rational_field)
                              I) c) g))$i$j IN
                      integral_finite_adeles(ring_of_integers rational_field)`,
  SUBGOAL_THEN `PID(ring_of_integers rational_field)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_isomorphism(integer_ring,ring_of_integers rational_field)
                      real_of_int`
    MP_TAC THENL
     [REWRITE_TAC[RING_ISOMORPHISM; ring_homomorphism; RING_OF_INTEGERS;
                  INTEGER_RING; RATIONAL_FIELD_CLAUSES;
                  RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; EXTENSION; IN_IMAGE] THEN
      REWRITE_TAC[RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT;
                  INTEGER_REAL_OF_INT; int_add_th; int_mul_th; int_neg_th;
                  int_of_num_th] THEN
      REWRITE_TAC[MESON[int_tybij] `!x. integer x <=> ?n. x = real_of_int n`;
                  GSYM int_eq];
      DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_ISOMORPHIC) THEN
      DISCH_THEN(MP_TAC o MATCH_MP ISOMORPHIC_RING_PIDNESS) THEN
      REWRITE_TAC[PID_INTEGER_RING]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC STRONG_APPROXIMATION_GL2_FINITE_INTEGRAL THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_ADELIC]);;
(* ------------------------------------------------------------------------- *)
(* Level one over Q: the finite form with finite_level_one, then the full    *)
(* adeles with adelic_level_one and a positive determinant at the real       *)
(* place.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_MAP_IN_IDEAL_BALL = prove
 (`!r k (h:A->B) n a.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        ring_ideal r n /\ a IN n
        ==> finite_adele_map (r,k) h (h a) IN finite_adele_ideal_ball r n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[ring_ideal; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[finite_adele_ideal_ball; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`]
      RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `k:B ring` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[field_of_fractions; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    X_GEN_TAC `q:A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`; `q:A->bool`]
      DEDEKIND_ADIC_COMPLETION_FIELD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[finite_adele_map; RESTRICTION; IN_ELIM_THM] THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC IDEAL_GENERATED_INC_GEN THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP THEN
      ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]]]);;

let RAT_FINITE_ADELE_MAP_DIVIDES = prove
 (`!N w (W:(real->bool)->(num->real->bool)#(num->real->bool)->bool).
        integer N /\ ~(N = &0) /\ integer w /\
        W IN integral_finite_adeles(ring_of_integers rational_field) /\
        finite_adele_map (ring_of_integers rational_field,rational_field) I w =
        ring_mul (finite_adele_ring(ring_of_integers rational_field))
         (finite_adele_map (ring_of_integers rational_field,rational_field)
            I N) W
        ==> ?t. integer t /\ w = N * t`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `w * inv N:real` THEN
  CONJ_TAC THENL
   [ALL_TAC; UNDISCH_TAC `~(N:real = &0)` THEN CONV_TAC REAL_FIELD] THEN
  SUBGOAL_THEN
   `rational w /\ rational N /\ rational(inv N) /\ rational(w * inv N)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED; RATIONAL_INTEGER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                 `I:real->real`; `w * inv N:real`]
    FINITE_ADELE_MAP_INTEGRAL) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_ADELIC; IMAGE_I; RATIONAL_FIELD_CLAUSES;
                  IN_ELIM_THM; RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 RATIONAL_FIELD_ADELIC))) THEN
  REWRITE_TAC[ring_homomorphism; RATIONAL_FIELD_CLAUSES; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `W IN ring_carrier(finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(MATCH_MP SUBRING_OF_IMP_SUBSET (ISPEC
      `ring_of_integers rational_field` INTEGRAL_FINITE_ADELES_SUBRING)) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers rational_field))
     (finite_adele_map (ring_of_integers rational_field,rational_field) I N)
     (finite_adele_map (ring_of_integers rational_field,rational_field) I
       (inv N)) =
    ring_1 (finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (finite_adele_ring(ring_of_integers rational_field))
       (finite_adele_map (ring_of_integers rational_field,rational_field)
         I N)
       (finite_adele_map (ring_of_integers rational_field,rational_field)
         I (inv N)) =
      finite_adele_map (ring_of_integers rational_field,rational_field) I
       (N * inv N)`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `N * inv N = &1` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_RINV]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers rational_field,rational_field) I
     (w * inv N) = W`
  SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!R n i (W:B).
        n IN ring_carrier R /\ i IN ring_carrier R /\ W IN ring_carrier R /\
        ring_mul R n i = ring_1 R
        ==> ring_mul R (ring_mul R n W) i = W`) THEN
  ASM_SIMP_TAC[]);;

let INTEGER_DET2_LIFT_MOD = prove
 (`!N a b c d t:real.
        integer N /\ integer a /\ integer b /\ integer c /\ integer d /\
        integer t /\ a * d - b * c - &1 = N * t
        ==> ?a' b' c' d' s1 s2.
              integer a' /\ integer b' /\ integer c' /\ integer d' /\
              integer s1 /\ integer s2 /\
              c' - c = N * s1 /\ d' - d = N * s2 /\
              a' * d' - b' * c' = &1`,
  REWRITE_TAC[MESON[int_tybij] `!x. integer x <=> ?n. x = real_of_int n`] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `n0:int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `a0:int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `b0:int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `c0:int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `d0:int` THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `t0:int` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM int_sub_th; GSYM int_mul_th; GSYM int_of_num_th;
              GSYM int_eq] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n0:int`; `a0:int`; `b0:int`; `c0:int`; `d0:int`]
    INT_DET2_LIFT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[int_congruent] THEN EXISTS_TAC `t0:int` THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    REWRITE_TAC[int_congruent; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `b1:int`; `c1:int`; `d1:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `s1:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `s2:int`) ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`real_of_int a1`; `real_of_int b1`; `real_of_int c1`; `real_of_int d1`;
    `real_of_int s1`; `real_of_int s2`] THEN
  REWRITE_TAC[GSYM int_sub_th; GSYM int_mul_th; GSYM int_of_num_th;
              GSYM int_eq] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let RAT_FINITE_ADELE_ROW_LIFT = prove
 (`!N u v p q.
        integer N /\ ~(N = &0) /\
        u IN integral_finite_adeles(ring_of_integers rational_field) /\
        v IN integral_finite_adeles(ring_of_integers rational_field) /\
        p IN integral_finite_adeles(ring_of_integers rational_field) /\
        q IN integral_finite_adeles(ring_of_integers rational_field) /\
        ring_add (finite_adele_ring(ring_of_integers rational_field))
         (ring_mul (finite_adele_ring(ring_of_integers rational_field)) u p)
         (ring_mul (finite_adele_ring(ring_of_integers rational_field)) v q) =
        ring_1 (finite_adele_ring(ring_of_integers rational_field))
        ==> ?k1 k2 k3 k4 e1 e2.
              integer k1 /\ integer k2 /\ integer k3 /\ integer k4 /\
              k1 * k4 - k2 * k3 = &1 /\
              e1 IN integral_finite_adeles(ring_of_integers rational_field) /\
              e2 IN integral_finite_adeles(ring_of_integers rational_field) /\
              ring_sub (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I k3) u =
              ring_mul (finite_adele_ring(ring_of_integers rational_field)) e1
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I N) /\
              ring_sub (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I k4) v =
              ring_mul (finite_adele_ring(ring_of_integers rational_field)) e2
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `integral_finite_adeles(ring_of_integers rational_field) subring_of
    finite_adele_ring(ring_of_integers rational_field)`
  ASSUME_TAC THENL [REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_neg (finite_adele_ring(ring_of_integers rational_field)) p IN
    integral_finite_adeles(ring_of_integers rational_field)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[RATIONAL_FIELD_ADELIC;
     RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT; RING_OF_INTEGERS;
     RATIONAL_FIELD_CLAUSES; I_THM]
   (ISPECL [`ring_of_integers rational_field`; `rational_field`;
            `I:real->real`] INTEGRAL_FINITE_ADELES_CONGRUENCE)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`q:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
                  `N:real`] th) THEN
    MP_TAC(SPECL [`ring_neg (finite_adele_ring(ring_of_integers rational_field))
                    p`; `N:real`] th) THEN
    MP_TAC(SPECL [`u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
                  `N:real`] th) THEN
    MP_TAC(SPECL [`v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
                  `N:real`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `xD:real` (X_CHOOSE_THEN
   `yD:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
   STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xC:real` (X_CHOOSE_THEN
   `yC:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
   STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xB:real` (X_CHOOSE_THEN
   `yB:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
   STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xA:real` (X_CHOOSE_THEN
   `yA:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
   STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers rational_field)`;
    `integral_finite_adeles(ring_of_integers rational_field)`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I N`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I xA`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I xB`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I xC`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I xD`;
    `yA:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `yB:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `yC:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `yD:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `u:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `v:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `p:(real->bool)->(num->real->bool)#(num->real->bool)->bool`;
    `q:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
   RING_DET2_DEFECT_APPROX) THEN
  ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGER] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `w0:(real->bool)->(num->real->bool)#(num->real->bool)->bool`
   STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers rational_field)`;
    `finite_adele_map (ring_of_integers rational_field,rational_field) I`;
    `xA:real`; `xD:real`; `xB:real`; `xC:real`]
   RATIONAL_FIELD_HOMOMORPHISM_DET2) THEN
  ASM_SIMP_TAC[RATIONAL_FIELD_ADELIC; RATIONAL_INTEGER] THEN STRIP_TAC THEN
  SUBGOAL_THEN `integer((xA:real) * xD) /\ integer((xB:real) * xC)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  MP_TAC(SPECL
   [`N:real`; `(xA:real) * xD - xB * xC - &1`;
    `w0:(real->bool)->(num->real->bool)#(num->real->bool)->bool`]
   RAT_FINITE_ADELE_MAP_DIVIDES) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`N:real`; `xA:real`; `xB:real`; `xC:real`; `xD:real`;
                `t:real`] INTEGER_DET2_LIFT_MOD) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k1:real`; `k2:real`; `k3:real`; `k4:real`; `s1:real`; `s2:real`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`k1:real`; `k2:real`; `k3:real`; `k4:real`;
    `ring_sub (finite_adele_ring(ring_of_integers rational_field))
       (finite_adele_map (ring_of_integers rational_field,rational_field) I s1)
       yC`;
    `ring_sub (finite_adele_ring(ring_of_integers rational_field))
       (finite_adele_map (ring_of_integers rational_field,rational_field) I s2)
       yD`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC IN_SUBRING_SUB THEN
         ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGER];
         MATCH_MP_TAC RATIONAL_FIELD_HOMOMORPHISM_CONGRUENCE THEN
         ASM_SIMP_TAC[RATIONAL_FIELD_ADELIC; RATIONAL_INTEGER]]);;

let RAT_FINITE_ADELE_GL2_ROW_LIFT = prove
 (`!N (h:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2).
        integer N /\ ~(N = &0) /\
        h IN group_carrier(general_linear_group
               (finite_adele_ring(ring_of_integers rational_field))) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> h$i$j IN
                   integral_finite_adeles(ring_of_integers rational_field) /\
                   (ring_matrix_inv
                     (finite_adele_ring(ring_of_integers rational_field)) h)$i$j
                   IN integral_finite_adeles(ring_of_integers rational_field))
        ==> ?k1 k2 k3 k4 e1 e2.
              integer k1 /\ integer k2 /\ integer k3 /\ integer k4 /\
              k1 * k4 - k2 * k3 = &1 /\
              e1 IN integral_finite_adeles(ring_of_integers rational_field) /\
              e2 IN integral_finite_adeles(ring_of_integers rational_field) /\
              ring_sub (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I k3)
               ((ring_matrix_inv
                  (finite_adele_ring(ring_of_integers rational_field)) h)$2$1) =
              ring_mul (finite_adele_ring(ring_of_integers rational_field)) e1
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I N) /\
              ring_sub (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I k4)
               ((ring_matrix_inv
                  (finite_adele_ring(ring_of_integers rational_field)) h)$2$2) =
              ring_mul (finite_adele_ring(ring_of_integers rational_field)) e2
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_MATRIX_INV_MAT2_ROW2) THEN
  STRIP_TAC THEN MATCH_MP_TAC RAT_FINITE_ADELE_ROW_LIFT THEN
  MAP_EVERY EXISTS_TAC
   [`(h:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$1$2`;
    `(h:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2)$2$2`]
  THEN ASM_SIMP_TAC[ARITH]);;

let RAT_FINITE_LEVEL_ONE_FROM_LIFT = prove
 (`!n N (h:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2).
        ring_ideal (ring_of_integers rational_field) n /\ N IN n /\
        h IN group_carrier(general_linear_group
               (finite_adele_ring(ring_of_integers rational_field))) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> h$i$j IN
                   integral_finite_adeles(ring_of_integers rational_field) /\
                   (ring_matrix_inv
                     (finite_adele_ring(ring_of_integers rational_field)) h)$i$j
                   IN
                   integral_finite_adeles(ring_of_integers rational_field)) /\
        (?k1 k2 k3 k4 e1 e2.
              integer k1 /\ integer k2 /\ integer k3 /\ integer k4 /\
              k1 * k4 - k2 * k3 = &1 /\
              e1 IN integral_finite_adeles(ring_of_integers rational_field) /\
              e2 IN integral_finite_adeles(ring_of_integers rational_field) /\
              ring_sub (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I k3)
               ((ring_matrix_inv
                  (finite_adele_ring(ring_of_integers rational_field)) h)$2$1) =
              ring_mul (finite_adele_ring(ring_of_integers rational_field)) e1
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I N) /\
              ring_sub (finite_adele_ring(ring_of_integers rational_field))
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I k4)
               ((ring_matrix_inv
                  (finite_adele_ring(ring_of_integers rational_field)) h)$2$2) =
              ring_mul (finite_adele_ring(ring_of_integers rational_field)) e2
               (finite_adele_map
                 (ring_of_integers rational_field,rational_field) I N))
        ==> ?c. c IN group_carrier(general_linear_group rational_field) /\
                ring_matrix_mul
                  (finite_adele_ring(ring_of_integers rational_field))
                  (ring_matrix_map
                    (finite_adele_map
                      (ring_of_integers rational_field,rational_field) I) c)
                  h
                IN finite_level_one (ring_of_integers rational_field) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers rational_field`; `rational_field`;
                 `I:real->real`; `n:real->bool`; `N:real`]
    FINITE_ADELE_MAP_IN_IDEAL_BALL) THEN
  ASM_REWRITE_TAC[RATIONAL_FIELD_ADELIC; I_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub (finite_adele_ring(ring_of_integers rational_field))
     (ring_mul (finite_adele_ring(ring_of_integers rational_field))
       (finite_adele_map (ring_of_integers rational_field,rational_field) I k1)
       (finite_adele_map (ring_of_integers rational_field,rational_field) I k4))
     (ring_mul (finite_adele_ring(ring_of_integers rational_field))
       (finite_adele_map (ring_of_integers rational_field,rational_field) I k2)
       (finite_adele_map (ring_of_integers rational_field,rational_field) I k3))
    = ring_1 (finite_adele_ring(ring_of_integers rational_field))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`finite_adele_ring(ring_of_integers rational_field)`;
      `finite_adele_map (ring_of_integers rational_field,rational_field) I`;
      `k1:real`; `k4:real`; `k2:real`; `k3:real`]
     RATIONAL_FIELD_HOMOMORPHISM_DET2) THEN
    ASM_SIMP_TAC[RATIONAL_FIELD_ADELIC; RATIONAL_INTEGER] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1
     (CONJUNCT1(CONJUNCT2(CONJUNCT2 RATIONAL_FIELD_ADELIC)))) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mat2 (k1:real) k2 k3 k4` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; ring_sub; RATIONAL_FIELD_CLAUSES;
                IN_ELIM_THM; GSYM real_sub] THEN
    ASM_SIMP_TAC[RATIONAL_INTEGER] THEN
    MP_TAC(ISPEC `rational_field` RING_UNIT_1) THEN
    REWRITE_TAC[RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; finite_level_one; IN_ELIM_THM;
              finite_level_one_matrix; finite_level_zero_matrix;
              GSYM CONJ_ASSOC] THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_MAT2_ROW_CORRECTION THEN
  ASM_SIMP_TAC[INTEGRAL_FINITE_ADELES_SUBRING; ADELICGL2_BALL_IDEAL;
               FINITE_ADELE_MAP_INTEGER]);;

let RAT_COMPLEX_EMBEDDING_CX = prove
 (`!(s:real->complex) x.
        s IN complex_embeddings rational_field /\ rational x ==> s x = Cx x`,
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_RING_OF_INT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  REWRITE_TAC[COMPLEX_RING_OF_INT; RATIONAL_FIELD_CLAUSES;
              COMPLEX_RING_CLAUSES; IN_ELIM_THM] THEN
  REWRITE_TAC[prove
   (`!n. ring_of_int rational_field n = real_of_int n`,
    REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_OF_NUM; RING_OF_INT_NEG] THEN
    REWRITE_TAC[RATIONAL_FIELD_OPS; RATIONAL_FIELD_CLAUSES; int_of_num_th;
                int_neg_th])] THEN
  REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RATIONAL_INT_FRAC] o
    check (fun th -> concl th = `rational x`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `b:int`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  SUBGOAL_THEN `~(real_of_int b = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`real_of_int a / real_of_int b`; `real_of_int b`] o
   check (is_forall o concl)) THEN
  ASM_SIMP_TAC[RATIONAL_CLOSED; REAL_DIV_RMUL; prove
   (`!n. rational(real_of_int n)`,
    REWRITE_TAC[FORALL_INT_CASES; int_of_num_th; int_neg_th] THEN
    REWRITE_TAC[RATIONAL_NEG_EQ; RATIONAL_NUM])] THEN
  SPEC_TAC(`(s:real->complex)(real_of_int a / real_of_int b)`,`z:complex`) THEN
  REWRITE_TAC[CX_DIV] THEN
  UNDISCH_TAC `~(real_of_int b = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN
  SPEC_TAC(`Cx(real_of_int b)`,`v:complex`) THEN
  SPEC_TAC(`Cx(real_of_int a)`,`u:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let RAT_FINITE_LEVEL_ONE_DIAG_NEG = prove
 (`!n:real->bool.
        ring_matrix_map
         (finite_adele_map(ring_of_integers rational_field,rational_field) I)
         (ring_mat2 (--(&1)) (&0) (&0) (&1))
        IN finite_level_one (ring_of_integers rational_field) n`,
  GEN_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_MAT2] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 RATIONAL_FIELD_ADELIC))) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_NEG th) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 th) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
  REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[RATIONAL_NUM] THEN
  SUBGOAL_THEN
   `!R:((real->bool)->(num->real->bool)#(num->real->bool)->bool) ring.
      ring_inv R (ring_neg R (ring_1 R)) = ring_neg R (ring_1 R) /\
      ring_sub R (ring_mul R (ring_neg R (ring_1 R)) (ring_1 R))
                 (ring_mul R (ring_0 R) (ring_0 R)) = ring_neg R (ring_1 R)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC RING_RINV_UNIQUE THEN SIMP_TAC[RING_NEG; RING_1] THEN
      RING_TAC;
      RING_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[finite_level_one; IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_INV_MAT2; RING_NEG; RING_0; RING_1] THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_MUL_LID; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_NEG_0; RING_MUL_LNEG; RING_MUL_RNEG; RING_NEG_NEG;
               RING_SUB_RZERO; RING_NEG; RING_0; RING_1] THEN
  ASM_SIMP_TAC[ADELICGL2_LEVEL_MAT2; RING_UNIT_NEG; RING_UNIT_1; RING_NEG;
               RING_0; RING_1; RING_SUB_REFL; IN_SUBRING_NEG; IN_SUBRING_0;
               IN_SUBRING_1; INTEGRAL_FINITE_ADELES_SUBRING;
               ADELICGL2_BALL_IDEAL]);;

let STRONG_APPROXIMATION_GL2_RAT_FINITE_LEVEL_ONE = prove
 (`!(n:real->bool)
   (g:((real->bool)->(num->real->bool)#(num->real->bool)->bool)^2^2).
        ring_ideal (ring_of_integers rational_field) n /\
        ~(n = {ring_0(ring_of_integers rational_field)}) /\
        g IN group_carrier(general_linear_group
               (finite_adele_ring(ring_of_integers rational_field)))
        ==> ?c. c IN group_carrier(general_linear_group rational_field) /\
                ring_matrix_mul
                  (finite_adele_ring(ring_of_integers rational_field))
                  (ring_matrix_map
                    (finite_adele_map
                      (ring_of_integers rational_field,rational_field) I) c)
                  g
                IN finite_level_one (ring_of_integers rational_field) n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?N. N IN n /\ integer N /\ ~(N = &0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers rational_field`; `n:real->bool`]
      RING_IDEAL_IMP_SUBSET) THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `n:real->bool`]
      IN_RING_IDEAL_0) THEN
    UNDISCH_TAC `~(n = {ring_0(ring_of_integers rational_field)})` THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS; RATIONAL_FIELD_CLAUSES; SUBSET;
                    RING_OF_INTEGERS_RATIONAL_FIELD_COMPAT] THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o
    MATCH_MP STRONG_APPROXIMATION_GL2_RAT_FINITE_INTEGRAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real^2^2` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_MATRIX_MAP_REDUCE THEN
  EXISTS_TAC `c0:real^2^2` THEN ASM_REWRITE_TAC[RATIONAL_FIELD_ADELIC] THEN
  MATCH_MP_TAC RAT_FINITE_LEVEL_ONE_FROM_LIFT THEN
  EXISTS_TAC `N:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[RATIONAL_FIELD_ADELIC];
    DISCH_TAC THEN MATCH_MP_TAC RAT_FINITE_ADELE_GL2_ROW_LIFT THEN
    ASM_REWRITE_TAC[]]);;

let STRONG_APPROXIMATION_GL2_RAT_LEVEL_ONE = prove
 (`!(n:real->bool)
   (g:(((real->complex)->complex)#
       ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2).
        ring_ideal (ring_of_integers rational_field) n /\
        ~(n = {ring_0(ring_of_integers rational_field)}) /\
        g IN group_carrier(general_linear_group(adele_ring rational_field))
        ==> ?c. c IN group_carrier(general_linear_group rational_field) /\
                ring_matrix_mul (adele_ring rational_field)
                  (ring_matrix_map (adele_map rational_field) c) g
                IN adelic_level_one rational_field n /\
                !s. s IN real_embeddings rational_field
                    ==> &0 < Re(ring_matrix_det complex_ring
                                 ((lambda i j.
                                     FST((ring_matrix_mul
                                           (adele_ring rational_field)
                                           (ring_matrix_map
                                             (adele_map rational_field) c)
                                           g)$i$j) s):complex^2^2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`n:real->bool`;
    `ring_matrix_map SND
      (g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)`]
    STRONG_APPROXIMATION_GL2_RAT_FINITE_LEVEL_ONE) THEN
  ASM_SIMP_TAC[ADELICGL2_SND_GL] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c:real^2^2.
      c IN group_carrier(general_linear_group rational_field) /\
      ring_matrix_mul (finite_adele_ring(ring_of_integers rational_field))
       (ring_matrix_map
         (finite_adele_map(ring_of_integers rational_field,rational_field) I)
         c)
       (ring_matrix_map SND
         (g:(((real->complex)->complex)#
             ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2))
      IN finite_level_one (ring_of_integers rational_field) n
      ==> ring_matrix_mul (adele_ring rational_field)
           (ring_matrix_map (adele_map rational_field) c) g
          IN adelic_level_one rational_field n`
  (LABEL_TAC "lev") THENL
   [X_GEN_TAC `c:real^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (adele_map rational_field) (c:real^2^2) IN
      group_carrier(general_linear_group(adele_ring rational_field))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
      EXISTS_TAC `rational_field` THEN ASM_REWRITE_TAC[] THEN
      MESON_TAC[RING_MONOMORPHISM_ADELE_MAP;
                RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
      ALL_TAC] THEN
    REWRITE_TAC[adelic_level_one; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC
       [GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
      MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ring_matrix_map] THEN
    MP_TAC(ISPECL [`rational_field`;
      `ring_matrix_map (adele_map rational_field) (c:real^2^2)`;
      `g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2`]
      (CONJUNCT1 ADELICGL2_FST_SND_MATRIX)) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM]) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    SUBGOAL_THEN
     `ring_matrix_map SND
       (ring_matrix_map (adele_map rational_field) (c:real^2^2)) =
      ring_matrix_map
       (finite_adele_map(ring_of_integers rational_field,rational_field) I) c`
    SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; adele_map; SND];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s t:real->complex.
      s IN real_embeddings rational_field /\
      t IN real_embeddings rational_field ==> s = t`
  (LABEL_TAC "uniq") THENL
   [REWRITE_TAC[real_embeddings; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
    ASM_CASES_TAC `rational x` THENL
     [ASM_SIMP_TAC[RAT_COMPLEX_EMBEDDING_CX]; ALL_TAC] THEN
    UNDISCH_TAC `(s:real->complex) IN complex_embeddings rational_field` THEN
    UNDISCH_TAC `(t:real->complex) IN complex_embeddings rational_field` THEN
    REWRITE_TAC[complex_embeddings; EXTENSIONAL; IN_ELIM_THM;
                RATIONAL_FIELD_CLAUSES] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(c:real^2^2) s.
      c IN group_carrier(general_linear_group rational_field) /\
      s IN real_embeddings rational_field
      ==> Re(ring_matrix_det complex_ring
              ((lambda i j.
                 FST((ring_matrix_mul (adele_ring rational_field)
                       (ring_matrix_map (adele_map rational_field) c)
                       (g:(((real->complex)->complex)#
                           ((real->bool)->(num->real->bool)#
                            (num->real->bool)->bool))^2^2))$i$j) s)
               :complex^2^2)) =
          ring_matrix_det rational_field c *
          Re(FST(ring_matrix_det (adele_ring rational_field) g) s)`
  (LABEL_TAC "det") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(s:real->complex) IN complex_embeddings rational_field`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(s:real->complex) IN real_embeddings rational_field` THEN
      SIMP_TAC[real_embeddings; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`rational_field`; `c:real^2^2`;
      `g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2`;
      `s:real->complex`] ADELE_RING_FST_DET_ADELE_MAP_MUL) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`s:real->complex`;
      `ring_matrix_det rational_field (c:real^2^2)`]
      RAT_COMPLEX_EMBEDDING_CX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`rational_field`; `c:real^2^2`] RING_MATRIX_DET) THEN
      REWRITE_TAC[RATIONAL_FIELD_CLAUSES; IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[RE_MUL_CX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring rational_field)
      (ring_matrix_det (adele_ring rational_field)
        (g:(((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring rational_field))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN real_embeddings rational_field
        ==> ~(Re(FST(ring_matrix_det (adele_ring rational_field)
                     (g:(((real->complex)->complex)#
                         ((real->bool)->(num->real->bool)#
                          (num->real->bool)->bool))^2^2)) s) = &0)`
  (LABEL_TAC "nz") THENL
   [X_GEN_TAC `s:real->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rational_field`;
      `ring_matrix_det (adele_ring rational_field)
        (g:(((real->complex)->complex)#
            ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2)`;
      `s:real->complex`] ADELE_RING_FST_UNIT_REAL_PLACE) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[real; COMPLEX_EQ; RE_CX; IM_CX] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_matrix_det rational_field (c1:real^2^2) = &0)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(c1:real^2^2) IN group_carrier(general_linear_group rational_field)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT;
             FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES];
    ALL_TAC] THEN
  ASM_CASES_TAC `?s0:real->complex. s0 IN real_embeddings rational_field`
  THENL
   [ALL_TAC;
    EXISTS_TAC `c1:real^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "lev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `s0:real->complex`) THEN
  ASM_CASES_TAC
   `&0 < ring_matrix_det rational_field (c1:real^2^2) *
         Re(FST(ring_matrix_det (adele_ring rational_field)
                 (g:(((real->complex)->complex)#
                     ((real->bool)->(num->real->bool)#
                      (num->real->bool)->bool))^2^2)) s0)` THENL
   [EXISTS_TAC `c1:real^2^2` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "lev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `s:real->complex` THEN DISCH_TAC THEN
    USE_THEN "det" (MP_TAC o SPECL [`c1:real^2^2`; `s:real->complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `s:real->complex = s0` SUBST1_TAC THENL
     [USE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `eps = ring_mat2 (--(&1):real) (&0) (&0) (&1)` THEN
  SUBGOAL_THEN
   `(eps:real^2^2) IN group_carrier(general_linear_group rational_field)`
  ASSUME_TAC THENL
   [EXPAND_TAC "eps" THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; ring_sub; FIELD_UNIT;
             FIELD_RATIONAL_FIELD; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM;
             RATIONAL_CLOSED] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix rational_field (eps:real^2^2) /\
    ring_matrix rational_field (c1:real^2^2)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `(eps:real^2^2) IN group_carrier(general_linear_group rational_field)` THEN
    UNDISCH_TAC
     `(c1:real^2^2) IN group_carrier(general_linear_group rational_field)` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix (finite_adele_ring(ring_of_integers rational_field))
     (ring_matrix_map SND
       (g:(((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`;
      `g:(((real->complex)->complex)#
          ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2`]
      ADELICGL2_SND_GL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul (finite_adele_ring(ring_of_integers rational_field))
     (ring_matrix_map
       (finite_adele_map(ring_of_integers rational_field,rational_field) I)
       (ring_matrix_mul rational_field (eps:real^2^2) (c1:real^2^2)))
     (ring_matrix_map SND
       (g:(((real->complex)->complex)#
           ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2))
    IN finite_level_one (ring_of_integers rational_field) n`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rational_field`;
      `finite_adele_ring(ring_of_integers rational_field)`;
      `finite_adele_map(ring_of_integers rational_field,rational_field) I`;
      `eps:real^2^2`; `c1:real^2^2`] RING_MATRIX_MAP_MUL) THEN
    ASM_REWRITE_TAC[RATIONAL_FIELD_ADELIC] THEN DISCH_THEN SUBST1_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RING_MATRIX_MUL_ASSOC o
      lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_MATRIX_MAP; RATIONAL_FIELD_ADELIC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL [`ring_of_integers rational_field`; `n:real->bool`]
      FINITE_LEVEL_ONE_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "eps" THEN REWRITE_TAC[RAT_FINITE_LEVEL_ONE_DIAG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul rational_field (eps:real^2^2) (c1:real^2^2) IN
    group_carrier(general_linear_group rational_field)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 GENERAL_LINEAR_GROUP)))] THEN
    MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_matrix_mul rational_field (eps:real^2^2) (c1:real^2^2)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "lev" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `s:real->complex` THEN DISCH_TAC THEN
  USE_THEN "det" (MP_TAC o SPECL
    [`ring_matrix_mul rational_field (eps:real^2^2) (c1:real^2^2)`;
     `s:real->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `s:real->complex = s0` SUBST1_TAC THENL
   [USE_THEN "uniq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_det rational_field
      (ring_matrix_mul rational_field (eps:real^2^2) (c1:real^2^2)) =
    --(ring_matrix_det rational_field c1)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `eps:real^2^2`; `c1:real^2^2`]
      RING_MATRIX_DET_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "eps" THEN
    SIMP_TAC[RING_MATRIX_DET_MAT2; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM;
             RATIONAL_CLOSED; ring_sub] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LNEG] THEN
  MATCH_MP_TAC(REAL_ARITH `~(&0 < x) /\ ~(x = &0) ==> &0 < --(x:real)`) THEN
  ASM_REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN
  USE_THEN "nz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
