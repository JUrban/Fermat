(* ========================================================================= *)
(* The conorm on Pic0 of curves over algebraically closed constant fields.   *)
(*                                                                           *)
(* CURVE_PIC0_CONORM_INJECTIVE_ALGCLOSED: for a constant field extension l'  *)
(* = k'(l) of curves over algebraically closed k and k', there is an         *)
(* injective homomorphism from Pic0 of l to Pic0 of l' sending the class of  *)
(* a divisor D of degree 0 to the class of any D' of degree 0 that agrees    *)
(* with D at the places over places of l and is 0 at the others.             *)
(*                                                                           *)
(* Route: divisors lift along the canonical lift of places                   *)
(* (CURVE_BASE_CHANGE_CANONICAL_LIFT) by a homomorphism of the divisor       *)
(* groups (C8CU_LIFT_GROUP_HOMOMORPHISM) that keeps degrees                  *)
(* (CURVE_BASE_CHANGE_LIFT_DEGREE) and maps principal divisors to principal  *)
(* ones (C8CU_LIFT_PRINCIPAL); it is injective on classes by the descent of  *)
(* principal divisors (CURVE_BASE_CHANGE_PRINCIPAL_DESCENT_GEN,              *)
(* C8CU_LIFT_DESCRIBED), and the lift of D is the only D' as above           *)
(* (CURVE_BASE_CHANGE_LIFT_DIVISOR_EQ).                                      *)
(*                                                                           *)
(* No new constants. The file needs FLT/curvebcprincipal.ml.                 *)
(*                                                                           *)
(* Two more theorems. First CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS: for a      *)
(* curve l over a finite field k with q elements, its base change l' over an *)
(* algebraically closed k' algebraic over k and a Frobenius fr of l' with    *)
(* its pushforward T on Pic0, there is a monic integer polynomial P of       *)
(* degree 2g with P(0) = q^g, the places of l' fixed by the n-th iterate of  *)
(* fr counted by the complex roots of P as q^n + 1 - sum_i alpha_i^n, and    *)
(* the classes of Pic0 fixed by the n-th iterate of T as many as the         *)
(* absolute value of the resultant of X^n - 1 and P, with p^v of them of     *)
(* p-power order for each prime p, v the p-adic valuation of that number.    *)
(*                                                                           *)
(* Route: at each level n the constant field extension of k of degree n      *)
(* embeds into k' and the base change l_n of l into l' (C8C_LEVEL), with     *)
(* fr^n a Frobenius of l_n; the classes fixed by T^n are #Pic0 of l_n        *)
(* (CURVE_PIC0_FROBENIUS_FIXED_CARD), which is P_n(1) for the Frobenius      *)
(* polynomial P_n of l_n (CURVE_FROBENIUS_POLY_EVAL_ONE_PIC0 of              *)
(* FLT/curvezeta.ml) whose roots are the alpha_i^n, the p-power parts by     *)
(* C8C_PRIMARY; over the complex numbers this product is the resultant of    *)
(* X^n - 1 and P (C8C_SPLIT_IMAGE, C8C_COMPLEX_POLY_EQ, C8C_XPOW_SUB1_IMAGE, *)
(* C8C_CPRODUCT_SHIFT, C8C_RESULTANT). C12B_EVAL_ONE_CX is a local copy of   *)
(* the one of FLT/curvezeta.ml.                                              *)
(*                                                                           *)
(* Then INT_POLY_RESULTANT_X_POW_ADD_LE_IMP_EQ: monic integer polynomials P  *)
(* and Q of the same degree are equal when |Res(X^n + c, Q)| <= |Res(X^n +   *)
(* c, P)| for all n > 0 and all c in a set S unbounded above and below with  *)
(* Res(X^n + c, P) nonzero.                                                  *)
(*                                                                           *)
(* Top-level helpers: C8C_CPRODUCT_SHIFT, C8C_XPOW_SUB1_IMAGE,               *)
(* C8C_COMPLEX_POLY_EQ, C8C_SPLIT_IMAGE, C11B_MONIC_ROOTS (with its helper   *)
(* C11B_LINEAR_TIMES as a local; both copies of locals of FLT/curvezeta.ml)  *)
(* and the C8CU_* lemmas of the last section. The Multivariate files must    *)
(* load before the curve closure (before FLT/curvebcprincipal.ml).           *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 23 theorems of this file are kept.  *)

needs "Multivariate/transcendentals.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Library/products.ml";;
needs "Library/rational_field.ml";;
needs "FLT/curvebcprincipal.ml";;
needs "FLT/curvebcliesover.ml";;
needs "FLT/complexpowersums.ml";;
needs "FLT/finabelian.ml";;
needs "FLT/tensorreduced.ml";;
needs "FLT/polyresultant.ml";;
needs "FLT/curveconstgenus.ml";;
needs "FLT/curveconstdiff.ml";;
needs "FLT/curveconstfieldext.ml";;
needs "FLT/curvedegreeone.ml";;
needs "FLT/curvecovers.ml";;
needs "FLT/curvebombieri.ml";;
needs "FLT/curveconstfieldext.ml";;
needs "FLT/curvepic0finite.ml";;
needs "FLT/curvezeta.ml";;
needs "Library/finite_fields_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* Lifting divisors along a constant field extension                         *)
(* ------------------------------------------------------------------------- *)

let C8CU_LIFT_PRINCIPAL = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp d.
     field_extension (k,l) h /\ field_extension (k',l') h' /\
     field_extension (k,k') i /\ field_extension (l,l') j /\
     (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
     (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
     (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
            ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
     (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
            lp P = lp Q ==> P = Q) /\
     (!w. curve_place (k',l') h' w /\
          (!v. curve_place (k,l) h v ==> ~(lp v = w))
          ==> (!v. curve_place (k,l) h v
                   ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
     d IN curve_principal_divisors (k,l) h
     ==> frag_extend (\v. frag_of (lp v)) d IN
         curve_principal_divisors (k',l') h'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `(d:(B->bool)frag) IN curve_principal_divisors (k,l) (h:A->B)`
    THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `ring_monomorphism (l,l') (j:B->D) /\ field l /\ field l'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->D)(ring_inv l x) = ring_inv l' (j x)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->D) x IN ring_carrier l' /\ ~(j x = ring_0 l')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism (l,l') (j:B->D)` THEN
    REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ASM_SMT_TAC[RING_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_inv l' ((j:B->D) x) = ring_0 l') /\
    ring_inv l' ((j:B->D) x) IN ring_carrier l'`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FIELD_INV_EQ_0; RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `frag_neg d IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(d:(B->bool)frag) IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})` THEN
    REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `x IN curve_lspace (k,l) (h:A->B) (frag_neg d) /\
    ring_inv l x IN curve_lspace (k,l) h d`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_NEG] THEN
    SIMP_TAC[RING_INV; INT_ADD_RINV; INT_ADD_LINV; INT_LE_REFL;
     ASSUME `(x:B) IN ring_carrier l`;
     ASSUME `!w. curve_place (k,l) (h:A->B) w
                 ==> dest_frag d w = curve_ord l w (x:B)`] THEN
    DISJ2_TAC THEN X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `x:B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FRAG_EXTEND_FRAG_OF_IN THEN
    EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  EXISTS_TAC `(j:B->D) x` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC `?v. curve_place (k,l) (h:A->B) v /\ lp v = (w:D->bool)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:B->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
      `{w | curve_place (k,l) (h:A->B) w}`; `d:(B->bool)frag`; `v:B->bool`]
      DEST_FRAG_EXTEND_FRAG_OF_INJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. curve_place (k,l) (h:A->B) v ==> ~(lp v = (w:D->bool))`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN
        group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})
        ==> dest_frag (frag_extend (\v. frag_of (lp v)) e) (w:D->bool) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE THEN
    EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dest_frag (frag_extend (\v. frag_of (lp v)) (d:(B->bool)frag))
              (w:D->bool) = &0 /\
    dest_frag (frag_extend (\v. frag_of (lp v)) (frag_neg d)) w = &0`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= curve_ord l' (w:D->bool) ((j:B->D) x)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `lp:(B->bool)->(D->bool)`;
      `frag_neg d:(B->bool)frag`; `x:B`]
      CURVE_BASE_CHANGE_LSPACE_LIFT) THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `w:D->bool`) THEN
    ASM_REWRITE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= curve_ord l' (w:D->bool) (ring_inv l' ((j:B->D) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `lp:(B->bool)->(D->bool)`;
      `d:(B->bool)frag`; `ring_inv l x:B`]
      CURVE_BASE_CHANGE_LSPACE_LIFT) THEN
    ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `w:D->bool`) THEN
    ASM_REWRITE_TAC[INT_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
    `(j:B->D) x`] CURVE_ORD_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `&0 <= --curve_ord l' (w:D->bool) ((j:B->D) x)` THEN
  UNDISCH_TAC `&0 <= curve_ord l' (w:D->bool) ((j:B->D) x)` THEN
  INT_ARITH_TAC);;

let C8CU_LIFT_GROUP_HOMOMORPHISM = prove
 (`!(lp:A->B) s t.
     (!x. x IN s ==> lp x IN t)
     ==> group_homomorphism (free_abelian_group s,free_abelian_group t)
                            (frag_extend (\v. frag_of (lp v)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FRAG_EXTEND_FRAG_OF_IN THEN
    EXISTS_TAC `s:A->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[FREE_ABELIAN_GROUP; FRAG_EXTEND_0; FRAG_EXTEND_NEG;
                FRAG_EXTEND_ADD]]);;

let C8CU_LIFT_DESCRIBED = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) lp e.
     (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
            lp P = lp Q ==> P = Q) /\
     (!v. curve_place (k,l) h v
          ==> {y | y IN ring_carrier l /\ j y IN lp v} = v) /\
     (!w. curve_place (k',l') h' w /\
          (!v. curve_place (k,l) h v ==> ~(lp v = w))
          ==> (!v. curve_place (k,l) h v
                   ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
     e IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
     ==> (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
                {y | y IN ring_carrier l /\ j y IN w} = v
                ==> dest_frag (frag_extend (\v. frag_of (lp v)) e) w =
                    dest_frag e v) /\
         (!w. curve_place (k',l') h' w /\
              (!v. curve_place (k,l) h v
                   ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
              ==> dest_frag (frag_extend (\v. frag_of (lp v)) e) w = &0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "INJ")
   (CONJUNCTS_THEN2 (LABEL_TAC "OVER") (CONJUNCTS_THEN2 (LABEL_TAC "NEW")
     ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`w:D->bool`; `v:B->bool`] THEN STRIP_TAC THEN
    USE_THEN "NEW" (MP_TAC o SPEC `w:D->bool`) THEN
    REWRITE_TAC[ASSUME `curve_place (k',l') (h':C->D) w`] THEN
    MATCH_MP_TAC(TAUT `~b /\ (~a ==> g) ==> (a ==> b) ==> g`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `v:B->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B->bool` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `(lp:(B->bool)->(D->bool)) u = w` THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `u:B->bool = v` SUBST_ALL_TAC THENL
     [USE_THEN "OVER" (fun th -> MP_TAC(MP (SPEC `u:B->bool` th)
        (ASSUME `curve_place (k,l) (h:A->B) u`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
      ALL_TAC] THEN
    MATCH_MP_TAC DEST_FRAG_EXTEND_FRAG_OF_INJ THEN
    EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE THEN
    EXISTS_TAC `{w | curve_place (k,l) (h:A->B) w}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `u:B->bool` THEN DISCH_TAC THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_SMT_TAC[]]);;

let CURVE_PIC0_CONORM_INJECTIVE_ALGCLOSED = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D).
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        (?x. transcendental_over (k,l) h x /\
             finite_extension
              (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
                  I) /\
        (?x. transcendental_over (k',l') h' x /\
             finite_extension
              (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
              I) /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        algebraically_closed_field k' /\
        curve_over (k,l) h /\ curve_over (k',l') h'
        ==> ?iota. group_homomorphism
                    (curve_pic0 (k,l) h,curve_pic0 (k',l') h') iota /\
                   (!x y. x IN group_carrier (curve_pic0 (k,l) h) /\
                          y IN group_carrier (curve_pic0 (k,l) h) /\
                          iota x = iota y
                          ==> x = y) /\
                   (!d d'. d IN group_carrier
                              (free_abelian_group
                                {w | curve_place (k,l) h w}) /\
                           curve_divisor_degree (k,l) h d = &0 /\
                           d' IN group_carrier
                              (free_abelian_group
                                {w | curve_place (k',l') h' w}) /\
                           curve_divisor_degree (k',l') h' d' = &0 /\
                           (!w v. curve_place (k',l') h' w /\
                                  curve_place (k,l) h v /\
                                  {y | y IN ring_carrier l /\ j y IN w} = v
                                  ==> dest_frag d' w = dest_frag d v) /\
                           (!w. curve_place (k',l') h' w /\
                                (!v. curve_place (k,l) h v
                                     ==> ~({y | y IN ring_carrier l /\
                                                j y IN w} = v))
                                ==> dest_frag d' w = &0)
                           ==> iota
                                (right_coset
                                  (free_abelian_group
                                    {w | curve_place (k,l) h w})
                                  (curve_principal_divisors (k,l) h INTER
                                   {e | curve_divisor_degree (k,l) h e = &0})
                                  d) =
                               right_coset
                                (free_abelian_group
                                  {w | curve_place (k',l') h' w})
                                (curve_principal_divisors (k',l') h' INTER
                                 {e | curve_divisor_degree (k',l') h' e = &0})
                                d')`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
    `h':C->D`; `i:A->C`; `j:B->D`] CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`; `{w | curve_place (k,l) (h:A->B)
      w}`;
    `{w | curve_place (k',l') (h':C->D) w}`] C8CU_LIFT_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(curve_principal_divisors (k,l) (h:A->B) INTER {e |
      curve_divisor_degree (k,l) h e = &0}) subgroup_of free_abelian_group {w
          | curve_place (k,l) (h:A->B) w} /\ (curve_principal_divisors (k',l')
              (h':C->D) INTER {e | curve_divisor_degree (k',l') h' e = &0})
                  subgroup_of free_abelian_group {w | curve_place (k',l')
                      (h':C->D) w}` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CURVE_PIC0_SUBGROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN group_carrier(free_abelian_group {w | curve_place
      (k,l) (h:A->B) w})
    ==> frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d IN
        group_carrier(free_abelian_group {w | curve_place (k',l') (h':C->D)
            w}) /\
        curve_divisor_degree (k',l') h' (frag_extend (\v. frag_of
            ((lp:(B->bool)->(D->bool)) v)) d) = curve_divisor_degree (k,l) h d`
  (LABEL_TAC "DEG") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `i:A->C`; `j:B->D`; `lp:(B->bool)->(D->bool)`;
          `d:(B->bool)frag`]
     CURVE_BASE_CHANGE_LIFT_DEGREE) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN curve_principal_divisors (k,l) (h:A->B) INTER {e |
      curve_divisor_degree (k,l) h e = &0} ==> frag_extend (\v. frag_of
          ((lp:(B->bool)->(D->bool)) v)) d IN curve_principal_divisors (k',l')
              (h':C->D) INTER {e | curve_divisor_degree (k',l') h' e = &0}`
                  ASSUME_TAC THENL
   [X_GEN_TAC `d:(B->bool)frag` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(d:(B->bool)frag) IN group_carrier(free_abelian_group {w |
        curve_place (k,l) (h:A->B) w})` ASSUME_TAC THENL
     [UNDISCH_TAC `(d:(B->bool)frag) IN curve_principal_divisors (k,l)
         (h:A->B)` THEN
      SIMP_TAC[curve_principal_divisors; IN_ELIM_THM]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
      `h':C->D`; `i:A->C`; `j:B->D`; `lp:(B->bool)->(D->bool)`;
          `d:(B->bool)frag`]
     C8CU_LIFT_PRINCIPAL) THEN ASM_REWRITE_TAC[];
      USE_THEN "DEG" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> ASM_REWRITE_TAC[CONJUNCT2 th])];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN group_carrier(free_abelian_group {w | curve_place
      (k,l) (h:A->B) w})
    ==> right_coset (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
        (curve_principal_divisors (k',l') (h':C->D) INTER {e |
            curve_divisor_degree (k',l') h' e = &0}) (frag_extend (\v. frag_of
                ((lp:(B->bool)->(D->bool)) v)) (@y. y IN right_coset
                    (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
                        (curve_principal_divisors (k,l) (h:A->B) INTER {e |
                            curve_divisor_degree (k,l) h e = &0}) d)) =
        right_coset (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
            (curve_principal_divisors (k',l') (h':C->D) INTER {e |
                curve_divisor_degree (k',l') h' e = &0}) (frag_extend (\v.
                    frag_of ((lp:(B->bool)->(D->bool)) v)) d)`
  (LABEL_TAC "REP") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RIGHT_COSET_HOMOMORPHISM_REPRESENTATIVE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\x. right_coset (free_abelian_group {w | curve_place (k',l')
      (h':C->D) w}) (curve_principal_divisors (k',l') (h':C->D) INTER {e |
          curve_divisor_degree (k',l') h' e = &0}) (frag_extend (\v. frag_of
              ((lp:(B->bool)->(D->bool)) v)) (@y. y IN x))` THEN
  REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
      SIMP_TAC[CURVE_PIC0; ASSUME `field (l:B ring)`; ASSUME `field (l':D
          ring)`] THEN
      REWRITE_TAC[FORALL_IN_GSPEC; IMP_CONJ; RIGHT_FORALL_IMP_THM;
          IN_ELIM_THM] THEN
    CONJ_TAC THENL
       [X_GEN_TAC `d:(B->bool)frag` THEN REPEAT DISCH_TAC THEN
        EXISTS_TAC `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d`
            THEN
        USE_THEN "DEG" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "REP" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
            REWRITE_TAC[th])];
        ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM; IMP_CONJ] THEN
      X_GEN_TAC `x:(B->bool)frag->bool` THEN X_GEN_TAC `d:(B->bool)frag` THEN
      DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
      X_GEN_TAC `y:(B->bool)frag->bool` THEN X_GEN_TAC `e:(B->bool)frag` THEN
      DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `d:(B->bool)frag`;
        `e:(B->bool)frag`] CURVE_PIC0_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      SUBGOAL_THEN `frag_add d e IN group_carrier
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})` ASSUME_TAC
            THENL
       [MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
          `d:(B->bool)frag`; `e:(B->bool)frag`] GROUP_MUL) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[FREE_ABELIAN_GROUP]];
        ALL_TAC] THEN
      USE_THEN "REP" (MP_TAC o SPEC `frag_add d (e:(B->bool)frag)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      USE_THEN "REP" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      USE_THEN "REP" (MP_TAC o SPEC `e:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      USE_THEN "DEG" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "DEG" (MP_TAC o SPEC `e:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
        `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d`;
        `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) e`]
        CURVE_PIC0_MUL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      REWRITE_TAC[FRAG_EXTEND_ADD];
    SIMP_TAC[CURVE_PIC0; ASSUME `field (l:B ring)`] THEN
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `d1:(B->bool)frag` THEN DISCH_TAC THEN DISCH_TAC THEN
      X_GEN_TAC `d2:(B->bool)frag` THEN DISCH_TAC THEN DISCH_TAC THEN
      USE_THEN "REP" (MP_TAC o SPEC `d1:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      USE_THEN "REP" (MP_TAC o SPEC `d2:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      USE_THEN "DEG" (MP_TAC o SPEC `d1:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "DEG" (MP_TAC o SPEC `d2:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k',l') (h':C->D) w}`;
        `curve_principal_divisors (k',l') (h':C->D) INTER
         {e | curve_divisor_degree (k',l') h' e = &0}`;
        `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d1`;
        `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d2`]
        RIGHT_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
        `curve_principal_divisors (k,l) (h:A->B) INTER
         {e | curve_divisor_degree (k,l) h e = &0}`;
        `d1:(B->bool)frag`; `d2:(B->bool)frag`] RIGHT_COSET_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
      DISCH_THEN(MP_TAC o SPECL [`d1:(B->bool)frag`; `d2:(B->bool)frag`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN `group_div (free_abelian_group {w | curve_place (k,l)
          (h:A->B) w})
        d1 d2 IN group_carrier
        (free_abelian_group {w | curve_place (k,l) (h:A->B) w})` ASSUME_TAC
            THENL
       [MATCH_MP_TAC GROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `q = group_div (free_abelian_group {w | curve_place (k,l)
          (h:A->B) w})
        d1 d2` THEN
      USE_THEN "DEG" (MP_TAC o SPEC `q:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
           `h:A->B`;
          `h':C->D`; `j:B->D`; `lp:(B->bool)->(D->bool)`; `q:(B->bool)frag`]
          C8CU_LIFT_DESCRIBED) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
          `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`; `q:(B->bool)frag`;
          `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) q`]
          CURVE_BASE_CHANGE_PRINCIPAL_DESCENT_GEN) THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `curve_divisor_degree (k',l') (h':C->D)
          (frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) q) = &0` THEN
        ASM_REWRITE_TAC[]];
    X_GEN_TAC `d:(B->bool)frag` THEN X_GEN_TAC `d':(D->bool)frag` THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
        `h':C->D`; `j:B->D`; `lp:(B->bool)->(D->bool)`; `d:(B->bool)frag`;
        `d':(D->bool)frag`] CURVE_BASE_CHANGE_LIFT_DIVISOR_EQ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "REP" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th ->
          REWRITE_TAC[th])]]);;

let CURVE_PIC0_CONORM_SEMILINEAR_COMPAT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) iota s t s' t'.
    field_extension (k,l) h /\ field_extension (k',l') h' /\
    field_extension (l,l') j /\
    group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k',l') h') iota /\
    (!d d'. d IN group_carrier
             (free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h d = &0 /\
            d' IN group_carrier
             (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d' = &0 /\
            (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
                   {y | y IN ring_carrier l /\ j y IN w} = v
                   ==> dest_frag d' w = dest_frag d v) /\
            (!w. curve_place (k',l') h' w /\
                 (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                 ==> dest_frag d' w = &0)
            ==> iota
                (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                  (curve_principal_divisors (k,l) h INTER
                   {e | curve_divisor_degree (k,l) h e = &0})
                  d) =
                right_coset (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 d') /\
    (!d. d IN group_carrier
          (free_abelian_group {w | curve_place (k,l) h w}) /\
         curve_divisor_degree (k,l) h d = &0
         ==> ?d'. d' IN group_carrier
                    (free_abelian_group {w | curve_place (k',l') h' w}) /\
                  curve_divisor_degree (k',l') h' d' = &0 /\
                  (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
                         {y | y IN ring_carrier l /\ j y IN w} = v
                         ==> dest_frag d' w = dest_frag d v) /\
                  (!w. curve_place (k',l') h' w /\
                       (!v. curve_place (k,l) h v
                            ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                       ==> dest_frag d' w = &0)) /\
    (s,t) IN group_carrier (curve_semilinear_group (k,l) h) /\
    (s',t') IN group_carrier (curve_semilinear_group (k',l') h') /\
    (!f. f IN ring_carrier l ==> s'(j f) = j(s f))
    ==> !x. x IN group_carrier (curve_pic0 (k,l) h)
            ==> iota (IMAGE (frag_extend (frag_of o IMAGE s)) x) =
                IMAGE (frag_extend (frag_of o IMAGE s')) (iota x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CURVE_SEMILINEAR_GROUP; IN_ELIM_PAIR_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `s1:D->D` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l' (s':D->D)`)) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `s0:B->B` o
    REWRITE_RULE[ring_automorphism; ring_isomorphism] o
    check (fun th -> concl th = `ring_automorphism l (s:B->B)`)) THEN
  SUBGOAL_THEN
   `(!z:D. z IN ring_carrier l'
           ==> s'(s1 z) = z /\ s1(s' z) = z /\
               s' z IN ring_carrier l' /\ s1 z IN ring_carrier l') /\
    (!y:B. y IN ring_carrier l
           ==> s(s0 y) = y /\ s0(s y) = y /\
               s y IN ring_carrier l /\ s0 y IN ring_carrier l) /\
    (!y:B. y IN ring_carrier l ==> j y IN ring_carrier l')`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[field_extension; ring_monomorphism;
      ring_isomorphisms;
      ring_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w SUBSET ring_carrier l'
        ==> {y | y IN ring_carrier l /\ (j:B->D) y IN IMAGE s1 w} =
            IMAGE (s0:B->B) {y | y IN ring_carrier l /\ j y IN w}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; SUBSET] THEN
    REPEAT STRIP_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(s:B->B) x` THEN ASM_SMT_TAC[];
      STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      EXISTS_TAC `(j:B->D) x'` THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`; `t:A->A`;
                 `d:(B->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> if is_exists(rand(snd(strip_forall(concl th))))
                        then MP_TAC(SPEC `d:(B->bool)frag` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `de:(D->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `iota (right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}) d) =
    right_coset (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
           (curve_principal_divisors (k',l') h' INTER
            {e | curve_divisor_degree (k',l') h' e = &0}) de`
  SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `s':D->D`; `t':C->C`;
                 `de:(D->bool)frag`] CURVE_PIC0_IMAGE_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t:A->A` THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[CURVE_DIVISOR_DEGREE_IMAGE];
    MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN EXISTS_TAC `t':C->C` THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[CURVE_DIVISOR_DEGREE_IMAGE];
    MAP_EVERY X_GEN_TAC [`w:D->bool`; `v:B->bool`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k',l') (h':C->D) (IMAGE (s1:D->D) w) /\
                  curve_place (k,l) (h:A->B) (IMAGE (s0:B->B) v)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THENL
       [MAP_EVERY EXISTS_TAC [`s':D->D`; `t':C->C`];
        MAP_EVERY EXISTS_TAC [`s:B->B`; `t:A->A`]] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (s':D->D) (IMAGE s1 w) = w /\
                  IMAGE (s:B->B) (IMAGE s0 v) = v`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN CONJ_TAC THEN
      MATCH_MP_TAC(SET_RULE
        `(!x:X. x IN s ==> (f:X->X) x = x) ==> IMAGE f s = s`) THEN
      ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `s':D->D`;
                   `de:(D->bool)frag`; `IMAGE (s1:D->D) w`]
                  CURVE_DIVISOR_IMAGE_APPLY) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                   `d:(B->bool)frag`; `IMAGE (s0:B->B) v`]
                  CURVE_DIVISOR_IMAGE_APPLY) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rhs(concl th) = `v:B->bool` && is_abs(rand(lhs(concl th))))) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SMT_TAC[CURVE_PLACE_IMP];
    X_GEN_TAC `w:D->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k',l') (h':C->D) (IMAGE (s1:D->D) w)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_IMAGE_INVERSE THEN
      MAP_EVERY EXISTS_TAC [`s':D->D`; `t':C->C`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (s':D->D) (IMAGE s1 w) = w` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
      MATCH_MP_TAC(SET_RULE
        `(!x:X. x IN s ==> (f:X->X) x = x) ==> IMAGE f s = s`) THEN
      ASM_SMT_TAC[CURVE_PLACE_IMP; SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `s':D->D`;
                   `de:(D->bool)frag`; `IMAGE (s1:D->D) w`]
                  CURVE_DIVISOR_IMAGE_APPLY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `w SUBSET ring_carrier (l':D ring)` ASSUME_TAC THENL
     [ASM_SMT_TAC[CURVE_PLACE_IMP]; ASM_SIMP_TAC[]] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `IMAGE (s:B->B) v`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN EXISTS_TAC `t:A->A` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[GSYM IMAGE_o; o_DEF] THEN
    MATCH_MP_TAC(SET_RULE
      `(!x:X. x IN s ==> (f:X->X) x = x) ==> s = IMAGE f s`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

let CURVE_PIC0_CONORM_CORRESPONDENCE = prove
 (`!k l m k' l' m' (h:A->B) (h2:A->C) (j1:B->C) (j2:B->C) (i:A->D)
   (h':D->E) (h2':D->G) (j:B->E) (jm:C->G) (j1':E->G) (j2':E->G) iota.
    field_extension (k,l) h /\ field_extension (k,m) h2 /\
    field_extension (k,k') i /\ field_extension (k',l') h' /\
    field_extension (k',m') h2' /\ field_extension (l,l') j /\
    field_extension (m,m') jm /\
    (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
    (!c. c IN ring_carrier k ==> jm(h2 c) = h2'(i c)) /\
    algebraically_closed_field k /\ ring_char k = 0 /\
    algebraically_closed_field k' /\
    (?x. transcendental_over (k,l) h x /\
         finite_extension
          (subfield_generated l (x INSERT IMAGE h (ring_carrier k)),l)
          I) /\
        (?x. transcendental_over (k,m) h2 x /\
         finite_extension
          (subfield_generated m (x INSERT IMAGE h2 (ring_carrier k)),m)
          I) /\
        (?x. transcendental_over (k',l') h' x /\
         finite_extension
          (subfield_generated l' (x INSERT IMAGE h' (ring_carrier k')),l')
          I) /\
        (?x. transcendental_over (k',m') h2' x /\
         finite_extension
          (subfield_generated m' (x INSERT IMAGE h2' (ring_carrier k')),m')
          I) /\
    curve_over (k,l) h /\ curve_over (k,m) h2 /\
    curve_over (k',l') h' /\ curve_over (k',m') h2' /\
    subfield_generated l'
     (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
    subfield_generated m'
     (IMAGE h2' (ring_carrier k') UNION IMAGE jm (ring_carrier m)) = m' /\
    finite_extension (l,m) j1 /\ algebraic_extension (l,m) j1 /\
    finite_extension (l,m) j2 /\ algebraic_extension (l,m) j2 /\
    (!c. c IN ring_carrier k ==> j1(h c) = h2 c) /\
    (!c. c IN ring_carrier k ==> j2(h c) = h2 c) /\
    (!v. curve_place (k,l) h v
         ==> nsum {w | curve_place (k,m) (j1 o h) w /\
                       !x. x IN ring_carrier l ==> (j1 x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated l v,subring_generated m w) j1
                        {y | y IN w /\
                             (y = ring_0 m \/ ~(ring_inv m y IN w))} *
                       curve_place_degree (k,m) (j1 o h) w) =
             extension_degree (l,m) j1 * curve_place_degree (k,l) h v) /\
    (!d. d IN curve_principal_divisors (k,m) (j2 o h)
         ==> curve_divisor_pushforward (l,m) j2 d IN
             curve_principal_divisors (k,l) h) /\
    finite_extension (l',m') j1' /\ algebraic_extension (l',m') j1' /\
    finite_extension (l',m') j2' /\ algebraic_extension (l',m') j2' /\
    (!c. c IN ring_carrier k' ==> j1'(h' c) = h2' c) /\
    (!c. c IN ring_carrier k' ==> j2'(h' c) = h2' c) /\
    (!v. curve_place (k',l') h' v
         ==> nsum {w | curve_place (k',m') (j1' o h') w /\
                       !x. x IN ring_carrier l' ==> (j1' x IN w <=> x IN v)}
                  (\w. ramification_index
                        (subring_generated l' v,subring_generated m' w) j1'
                        {y | y IN w /\
                             (y = ring_0 m' \/ ~(ring_inv m' y IN w))} *
                       curve_place_degree (k',m') (j1' o h') w) =
             extension_degree (l',m') j1' * curve_place_degree (k',l') h' v) /\
    (!d. d IN curve_principal_divisors (k',m') (j2' o h')
         ==> curve_divisor_pushforward (l',m') j2' d IN
             curve_principal_divisors (k',l') h') /\
    (!f. f IN ring_carrier l ==> j1'(j f) = jm(j1 f)) /\
    (!f. f IN ring_carrier l ==> j2'(j f) = jm(j2 f)) /\
    group_homomorphism (curve_pic0 (k,l) h,curve_pic0 (k',l') h') iota /\
    (!d d'. d IN group_carrier
             (free_abelian_group {w | curve_place (k,l) h w}) /\
            curve_divisor_degree (k,l) h d = &0 /\
            d' IN group_carrier
             (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d' = &0 /\
            (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
                   {y | y IN ring_carrier l /\ j y IN w} = v
                   ==> dest_frag d' w = dest_frag d v) /\
            (!w. curve_place (k',l') h' w /\
                 (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                 ==> dest_frag d' w = &0)
            ==> iota
                (right_coset (free_abelian_group {w | curve_place (k,l) h w})
                  (curve_principal_divisors (k,l) h INTER
                   {e | curve_divisor_degree (k,l) h e = &0})
                  d) =
                right_coset (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 d') /\
    (!d. d IN group_carrier
          (free_abelian_group {w | curve_place (k,l) h w}) /\
         curve_divisor_degree (k,l) h d = &0
         ==> ?d'. d' IN group_carrier
                    (free_abelian_group {w | curve_place (k',l') h' w}) /\
                  curve_divisor_degree (k',l') h' d' = &0 /\
                  (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
                         {y | y IN ring_carrier l /\ j y IN w} = v
                         ==> dest_frag d' w = dest_frag d v) /\
                  (!w. curve_place (k',l') h' w /\
                       (!v. curve_place (k,l) h v
                            ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
                       ==> dest_frag d' w = &0))
    ==> !x. x IN group_carrier (curve_pic0 (k,l) h)
            ==> iota
                 ((\c. right_coset
                      (free_abelian_group {w | curve_place (k,l) h w})
                       (curve_principal_divisors (k,l) h INTER
                        {e | curve_divisor_degree (k,l) h e = &0})
                       (curve_divisor_pushforward (l,m) j2
                         (curve_divisor_pullback (k,l,m) h j1
                           (@d. d IN c))))
                  x) =
                (\c. right_coset
                     (free_abelian_group {w | curve_place (k',l') h' w})
                      (curve_principal_divisors (k',l') h' INTER
                       {e | curve_divisor_degree (k',l') h' e = &0})
                      (curve_divisor_pushforward (l',m') j2'
                        (curve_divisor_pullback (k',l',m') h' j1'
                          (@d. d IN c))))
                 (iota x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (m:C ring) /\ field (l':E ring) /\
                field (m':G ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_has_principal_divisors (k,m) (h2:A->C) /\
                curve_has_principal_divisors (k',m') (h2':D->G)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_OVER_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j1:B->C`;
                 `j2:B->C`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "c1" o BETA_RULE o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                 `j1':E->G`; `j2':E->G`] CURVE_PIC0_CORRESPONDENCE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "c2" o BETA_RULE o CONJUNCT2)] THEN
  X_GEN_TAC `x:(B->bool)frag->bool` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] CURVE_PIC0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `d:(B->bool)frag` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THEN
  FIRST_ASSUM(fun th -> if is_exists(rand(snd(strip_forall(concl th))))
                        then MP_TAC(SPEC `d:(B->bool)frag` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `de:(E->bool)frag` STRIP_ASSUME_TAC) THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `iota (right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}) d) =
    right_coset (free_abelian_group {w | curve_place (k',l') (h':D->E) w})
           (curve_principal_divisors (k',l') h' INTER
            {e | curve_divisor_degree (k',l') h' e = &0}) de`
  SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "c1" (MP_TAC o SPEC `d:(B->bool)frag`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  USE_THEN "c2" (MP_TAC o SPEC `de:(E->bool)frag`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN
   `curve_divisor_pullback (k,l,m) (h:A->B) (j1:B->C) d IN
    group_carrier (free_abelian_group {w | curve_place (k,m) (h2:A->C) w}) /\
    curve_divisor_degree (k,m) h2 (curve_divisor_pullback (k,l,m) h j1 d) =
    &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j1:B->C) o (h:A->B)`;
                   `h2:A->C`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j1:B->C`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j1:B->C`;
                   `d:(B->bool)frag`] CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_pullback (k',l',m') (h':D->E) (j1':E->G) de IN
    group_carrier
     (free_abelian_group {w | curve_place (k',m') (h2':D->G) w}) /\
    curve_divisor_degree (k',m') h2'
     (curve_divisor_pullback (k',l',m') h' j1' de) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':D ring`; `m':G ring`; `(j1':E->G) o (h':D->E)`;
                   `h2':D->G`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_THM]; DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])] THEN
    MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                   `j1':E->G`; `de:(E->bool)frag`] CURVE_DIVISOR_PULLBACK) THEN
    MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                   `j1':E->G`; `de:(E->bool)frag`]
                  CURVE_DIVISOR_DEGREE_PULLBACK) THEN
    ASM_REWRITE_TAC[INT_MUL_RZERO] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_pushforward (l,m) (j2:B->C)
     (curve_divisor_pullback (k,l,m) (h:A->B) (j1:B->C) d) IN
    group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
    curve_divisor_degree (k,l) h
     (curve_divisor_pushforward (l,m) j2
       (curve_divisor_pullback (k,l,m) h j1 d)) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `m:C ring`; `(j2:B->C) o (h:A->B)`;
                   `h2:A->C`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j2:B->C`;
                   `curve_divisor_pullback (k,l,m) (h:A->B) (j1:B->C) d`]
                  CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `h:A->B`; `j2:B->C`;
                   `curve_divisor_pullback (k,l,m) (h:A->B) (j1:B->C) d`]
                  CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_divisor_pushforward (l',m') (j2':E->G)
     (curve_divisor_pullback (k',l',m') (h':D->E) (j1':E->G) de) IN
    group_carrier (free_abelian_group {w | curve_place (k',l') h' w}) /\
    curve_divisor_degree (k',l') h'
     (curve_divisor_pushforward (l',m') j2'
       (curve_divisor_pullback (k',l',m') h' j1' de)) = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k':D ring`; `m':G ring`; `(j2':E->G) o (h':D->E)`;
                   `h2':D->G`] CURVE_PLACE_CONG) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                   `j2':E->G`;
                   `curve_divisor_pullback (k',l',m') (h':D->E) (j1':E->G) de`]
                  CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
    MP_TAC(ISPECL [`k':D ring`; `l':E ring`; `m':G ring`; `h':D->E`;
                   `j2':E->G`;
                   `curve_divisor_pullback (k',l',m') (h':D->E) (j1':E->G) de`]
                  CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `k':D ring`;
                 `l':E ring`; `m':G ring`; `h:A->B`; `h2:A->C`; `j1:B->C`;
                 `i:A->D`; `h':D->E`; `h2':D->G`; `j:B->E`; `jm:C->G`;
                 `j1':E->G`; `d:(B->bool)frag`; `de:(E->bool)frag`]
                CURVE_BASE_CHANGE_PULLBACK_LIES_OVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `m:C ring`; `k':D ring`;
                 `l':E ring`; `m':G ring`; `h:A->B`; `h2:A->C`; `j2:B->C`;
                 `i:A->D`; `h':D->E`; `h2':D->G`; `j:B->E`; `jm:C->G`;
                 `j2':E->G`;
                 `curve_divisor_pullback (k,l,m) (h:A->B) (j1:B->C) d`;
                 `curve_divisor_pullback (k',l',m') (h':D->E) (j1':E->G) de`]
                CURVE_BASE_CHANGE_PUSHFORWARD_LIES_OVER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius on Pic0: the characteristic polynomial                          *)
(* ------------------------------------------------------------------------- *)

let C8C_CPRODUCT_SHIFT = prove
 (`!(g:num->complex) d.
     cproduct {i | i < d} (\i. g(SUC i)) = cproduct (1..d) g`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; CPRODUCT_CLAUSES; CPRODUCT_CLAUSES_NUMSEG;
               FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL;
               ARITH_RULE `1 <= SUC d`; ARITH_EQ] THEN
  REWRITE_TAC[COMPLEX_MUL_SYM]);;

let C8C_XPOW_SUB1_IMAGE = prove
 (`!n. ring_of_int complex_ring o
       poly_sub integer_ring
         (ring_pow (poly_ring integer_ring (:1)) (poly_var integer_ring one) n)
         (poly_const integer_ring (&1)) =
       poly_sub complex_ring
         (ring_pow (poly_ring complex_ring (:1)) (poly_var complex_ring one) n)
         (poly_const complex_ring (ring_1 complex_ring))`,
  GEN_TAC THEN
  MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  DISCH_TAC THEN REWRITE_TAC[POLY_RING_CLAUSES] THEN
  MP_TAC(ISPECL [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `poly_pow integer_ring (poly_var integer_ring one) n:(1->num)->int`;
    `poly_const integer_ring (&1):(1->num)->int`]
    POLY_COMPOSE_HOMOMORPHISM_SUB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_POWERSERIES_POW; RING_POWERSERIES_VAR;
                 RING_POWERSERIES_CONST; INTEGER_RING; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `poly_var integer_ring one:(1->num)->int`; `n:num`]
    POLY_COMPOSE_HOMOMORPHISM_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_POWERSERIES_VAR]; DISCH_THEN SUBST1_TAC]
  THEN
  MP_TAC(ISPECL [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `one`] POLY_COMPOSE_HOMOMORPHISM_VAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(INST_TYPE [`:1`,`:V`] (ISPECL [`integer_ring`; `complex_ring`;
    `ring_of_int complex_ring`; `&1:int`] POLY_COMPOSE_HOMOMORPHISM_CONST)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV]; DISCH_THEN SUBST1_TAC]
  THEN
  REWRITE_TAC[COMPLEX_RING_OF_INT] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_RING_CLAUSES]);;

let C8C_COMPLEX_POLY_EQ = prove
 (`!p q. ring_polynomial complex_ring (p:(1->num)->complex) /\
         ring_polynomial complex_ring q /\
         (!z. poly_eval complex_ring p z = poly_eval complex_ring q z)
         ==> p = q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`;
    `ring_sub (poly_ring complex_ring (:1)) p (q:(1->num)->complex)`]
    INFINITE_INTEGRAL_DOMAIN_POLY_EVAL_ALL_ZERO) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RING_POLYNOMIAL]) THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_SUB] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING; POLY_RING_CLAUSES] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    MATCH_MP_TAC INFINITE_SUPERSET THEN EXISTS_TAC `IMAGE Cx (:real)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC(MATCH_MP INFINITE_IMAGE_INJ
     (prove(`!x y. Cx x = Cx y ==> x = y`, REWRITE_TAC[CX_INJ]))) THEN
    REWRITE_TAC[real_INFINITE];
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM RING_POLYNOMIAL]) THEN
    ASM_SIMP_TAC[POLY_EVAL_SUB; COMPLEX_RING_CLAUSES; COMPLEX_SUB_REFL;
                 IN_UNIV; RING_SUB_REFL]]);;

let C8C_SPLIT_IMAGE = prove
 (`!(P:(1->num)->int) (alpha:num->complex).
     ring_polynomial integer_ring P /\
     (!z. vsum (0..poly_deg integer_ring P)
               (\i. Cx(real_of_int(coeff i P)) * z pow i) =
          cproduct (1..poly_deg integer_ring P) (\i. z - alpha i))
     ==> ring_of_int complex_ring o P =
         ring_product (poly_ring complex_ring (:1))
          {i | i < poly_deg integer_ring P}
          (\i. poly_sub complex_ring (poly_var complex_ring one)
                 (poly_const complex_ring (alpha(SUC i))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(integer_ring,complex_ring) (ring_of_int complex_ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ring_monomorphism] THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SIMP_TAC[CX_INJ; GSYM int_eq];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. coeff i (ring_of_int complex_ring o (P:(1->num)->int)) =
        Cx(real_of_int(coeff i P))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[coeff] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[o_THM; COMPLEX_RING_OF_INT] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_polynomial complex_ring
     (ring_of_int complex_ring o (P:(1->num)->int))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_POLYNOMIAL_COMPOSE THEN
    EXISTS_TAC `integer_ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC C8C_COMPLEX_POLY_EQ THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; RING_PRODUCT] THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(ISPECL [`ring_of_int complex_ring o (P:(1->num)->int)`; `z:complex`]
    POLY_EVAL_COMPLEX_RING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
    `P:(1->num)->int`] POLY_DEG_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`complex_ring`;
    `{i | i < poly_deg integer_ring (P:(1->num)->int)}`;
    `\i. poly_sub complex_ring (poly_var complex_ring one)
           (poly_const complex_ring ((alpha:num->complex)(SUC i)))`;
    `z:complex`] POLY_EVAL_RING_PRODUCT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; FINITE_NUMSEG_LT] THEN
    X_GEN_TAC `a:num` THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
    REWRITE_TAC[RING_POLYNOMIAL_VAR; RING_POLYNOMIAL_CONST;
                COMPLEX_RING_CLAUSES; IN_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  SIMP_TAC[POLY_EVAL_SUB; POLY_EVAL_VAR; POLY_EVAL_CONST; RING_POLYNOMIAL_VAR;
           RING_POLYNOMIAL_CONST; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB;
           IN_UNIV; COMPLEX_RING_PRODUCT; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[BETA_RULE(ISPEC `\i. z - (alpha:num->complex) i`
    C8C_CPRODUCT_SHIFT)]);;

let CURVE_PIC0_FROBENIUS_CHARPOLY_EXISTS =
  let C12B_EVAL_ONE_CX = prove
   (`!p:(1->num)->int.
       ring_polynomial integer_ring p
       ==> Cx(real_of_int(poly_eval integer_ring p (&1))) =
           vsum (0..poly_deg integer_ring p)
                (\i. Cx(real_of_int(coeff i p)))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!i. ring_pow integer_ring (&1) i = &1` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[ring_pow; INTEGER_RING; INT_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:(1->num)->int) IN ring_carrier (poly_ring integer_ring
      (:1))`
     ASSUME_TAC THENL
     [ASM_SIMP_TAC[POLY_RING; IN_ELIM_THM; SUBSET_UNIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[POLY_EVAL_EXPAND; INTEGER_RING; IN_UNIV; INTEGER_RING_SUM] THEN
    REWRITE_TAC[INT_MUL_RID; int_isum; VSUM_CX]) in
  let C8C_TENSOR_LIFT_MONO =
      let hom_in = SMT[ring_homomorphism; SUBSET; IN_IMAGE]
       `!r r' (f:X->Y) x. ring_homomorphism(r,r') f /\ x IN ring_carrier r
                          ==> f x IN ring_carrier r'` in
      let zv = mk_var("z",hd(snd(dest_type(type_of
        `tensor_ring (k:A ring,K:C ring,l:B ring) (i:A->C,h:A->B)`)))) in
      prove
     (`!(k:A ring) (K:C ring) (l:B ring) (L:D ring) i h j0 g0.
            perfect_field k /\ algebraic_extension (k,K) i /\
            field_extension (k,l) h /\ field_extension (l,L) j0 /\
            field_extension (K,L) g0 /\
            (!x. x IN ring_carrier k ==> g0(i x) = j0(h x)) /\
            curve_over (k,l) h /\
            curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k)
            ==> ring_monomorphism (tensor_ring (k,K,l) (i,h),L)
                  (tensor_ring_lift (k,K,l,L) (i,h,g0 o i) (g0,j0))`,
      REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      SUBGOAL_THEN
       `field_extension (k:A ring,K:C ring) i /\
        field (k:A ring) /\ field (l:B ring) /\ field (K:C ring) /\
        field (L:D ring) /\
        ring_homomorphism (k,l) (h:A->B) /\ ring_homomorphism (k,K) (i:A->C) /\
        ring_homomorphism (l,L) (j0:B->D) /\ ring_homomorphism (K,L) (g0:C->D)
          /\
        ring_monomorphism (l,L) j0`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[field_extension; algebraic_extension;
                      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN `~finite_extension (k,l) (h:A->B)` ASSUME_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
          CURVE_OVER_NOT_SEPARABLE) THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC PERFECT_FIELD_IMP_SEPARABLE_EXTENSION THEN
        ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `K:C ring`; `l:B ring`; `L:D ring`; `i:A->C`;
                     `h:A->B`; `(g0:C->D) o (i:A->C)`; `g0:C->D`; `j0:B->D`]
             TENSOR_RING_LIFT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN ASM_MESON_TAC[];
        REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `K:C ring`; `l:B ring`; `i:A->C`; `h:A->B`]
        RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
      MP_TAC(ISPECL [`k:A ring`; `K:C ring`; `l:B ring`; `i:A->C`; `h:A->B`]
        RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN
      X_GEN_TAC zv THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `K:C ring`; `l:B ring`; `i:A->C`; `h:A->B`; zv]
        TENSOR_RING_INDEPENDENT_SUM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:B->bool` (X_CHOOSE_THEN `a:B->C`
        STRIP_ASSUME_TAC)) THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
      SUBGOAL_THEN
       `!y. y IN b ==> (a:B->C) y = ring_0 K`
      ASSUME_TAC THENL
       [MATCH_MP_TAC(ISPECL [`K:C ring`; `L:D ring`; `g0:C->D`; `j0:B->D`;
                             `b:B->bool`; `a:B->C`] RING_INDEPENDENT_IMAGE_SUM)
                               THEN
        ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC(ISPECL
           [`k:A ring`; `l:B ring`; `K:C ring`; `L:D ring`; `h:A->B`;
            `g0:C->D`; `i:A->C`; `j0:B->D`]
            CURVE_BASE_CHANGE_INDEPENDENT_FINITE_CONSTANTS) THEN
          ASM_SMT_TAC[];
          UNDISCH_TAC `ring_monomorphism (l:B ring,L:D ring) j0` THEN
          UNDISCH_TAC `(b:B->bool) SUBSET ring_carrier l` THEN
          REWRITE_TAC[ring_monomorphism; SUBSET] THEN MESON_TAC[];
          FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV) [SYM th]) THEN
          FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            is_eq(concl th) && lhs(concl th) = zv)) THEN
          W(MP_TAC o PART_MATCH (lhand o rand)
            (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
              `ring_homomorphism (tensor_ring (k:A ring,K:C ring,l:B ring)
                 (i:A->C,h:A->B),L:D ring)
                 (tensor_ring_lift (k,K,l,L) (i,h,(g0:C->D) o i)
                   (g0,j0:B->D))`))
            o rand o snd) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
            MATCH_MP_TAC RING_MUL THEN CONJ_TAC THEN MATCH_MP_TAC hom_in THEN
            ASM_SMT_TAC[SUBSET];
            DISCH_THEN SUBST1_TAC] THEN
          MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
          REWRITE_TAC[o_THM] THEN
          W(MP_TAC o PART_MATCH (lhand o rand)
            (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
              `ring_homomorphism (tensor_ring (k:A ring,K:C ring,l:B ring)
                 (i:A->C,h:A->B),L:D ring)
                 (tensor_ring_lift (k,K,l,L) (i,h,(g0:C->D) o i)
                   (g0,j0:B->D))`))
            o rand o snd) THEN
          ANTS_TAC THENL
           [CONJ_TAC THEN MATCH_MP_TAC hom_in THEN ASM_SMT_TAC[SUBSET];
            DISCH_THEN SUBST1_TAC] THEN
          ASM_SMT_TAC[SUBSET]];
        ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = zv)) THEN
      MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism (K:C ring,tensor_ring (k:A ring,K,l:B ring)
          (i:A->C,h:A->B)) (tensor_ring_inl (k,K,l) (i,h))`)] THEN
      MATCH_MP_TAC RING_MUL_LZERO THEN MATCH_MP_TAC hom_in THEN
      ASM_SMT_TAC[SUBSET]) in
  let C8C_LIFT_EMBED =
    let ety = hd(snd(dest_type(type_of
        `tensor_ring (k:A ring,K:E ring,l:B ring) (i:A->E,h:A->B)`))) in
    let vv = mk_var("v",mk_fun_ty `:F` ety) in
    prove
   (`!(k:A ring) (l:B ring) (K:E ring) (L:F ring) (l':D ring)
      (h:A->B) (i:A->E) (h1:E->F) (j1:B->F) (j:B->D) (g:E->D).
       FINITE (ring_carrier k) /\ FINITE (ring_carrier K) /\
       field_extension (k,l) h /\ field_extension (k,K) i /\
       field_extension (K,L) h1 /\ field_extension (l,L) j1 /\
       (!c. c IN ring_carrier k ==> j1(h c) = h1(i c)) /\
       subring_generated L
        (IMAGE h1 (ring_carrier K) UNION IMAGE j1 (ring_carrier l)) = L /\
       curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       field_extension (l,l') j /\ field_extension (K,l') g /\
       (!c. c IN ring_carrier k ==> g(i c) = j(h c))
       ==> ?jn. field_extension (L,l') jn /\
                (!x. x IN ring_carrier l ==> jn(j1 x) = j x) /\
                (!c. c IN ring_carrier K ==> jn(h1 c) = g c)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `field (k:A ring) /\ field (K:E ring) /\ field (l:B ring) /\
      field (L:F ring) /\ field (l':D ring) /\
      ring_homomorphism (k,K) (i:A->E) /\ ring_homomorphism (k,l) (h:A->B) /\
      ring_homomorphism (K,L) (h1:E->F) /\ ring_homomorphism (l,L) (j1:B->F) /\
      ring_homomorphism (l,l') (j:B->D) /\ ring_homomorphism (K,l') (g:E->D)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN `perfect_field (k:A ring) /\ algebraic_extension (k,K)
      (i:A->E)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_FIELD_IMP_PERFECT] THEN
      MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
      ASM_SMT_TAC[FINITE_EQ_FIELD_EXTENSION];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `K:E ring`; `l:B ring`; `L:F ring`; `i:A->E`;
                   `h:A->B`; `j1:B->F`; `h1:E->F`] C8C_TENSOR_LIFT_MONO) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `K:E ring`; `l:B ring`; `l':D ring`; `i:A->E`;
                   `h:A->B`; `j:B->D`; `g:E->D`] C8C_TENSOR_LIFT_MONO) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `K:E ring`; `l:B ring`; `L:F ring`; `i:A->E`;
                   `h:A->B`; `(h1:E->F) o (i:A->E)`; `h1:E->F`; `j1:B->F`]
                  TENSOR_RING_LIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `K:E ring`; `l:B ring`; `l':D ring`; `i:A->E`;
                   `h:A->B`; `(g:E->D) o (i:A->E)`; `g:E->D`; `j:B->D`]
                  TENSOR_RING_LIFT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[algebra_homomorphism; o_THM] THEN ASM_SMT_TAC[];
      REWRITE_TAC[algebra_homomorphism] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `K:E ring`; `l:B ring`; `i:A->E`; `h:A->B`]
      RING_HOMOMORPHISM_TENSOR_RING_INL) THEN
    MP_TAC(ISPECL [`k:A ring`; `K:E ring`; `l:B ring`; `i:A->E`; `h:A->B`]
      RING_HOMOMORPHISM_TENSOR_RING_INR) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_isomorphism
       (tensor_ring (k:A ring,K:E ring,l:B ring) (i:A->E,h:A->B),L:F ring)
       (tensor_ring_lift (k,K,l,L) (i,h,(h1:E->F) o i) (h1,j1:B->F))`
    MP_TAC THENL
     [REWRITE_TAC[RING_ISOMORPHISM_MONOMORPHISM] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism]; ALL_TAC] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `ring_carrier(subring_generated (L:F ring)
        (IMAGE (h1:E->F) (ring_carrier K) UNION
         IMAGE (j1:B->F) (ring_carrier l)))` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[SUBSET_REFL]; ALL_TAC] THEN
      MATCH_MP_TAC SUBRING_GENERATED_MINIMAL THEN CONJ_TAC THENL
       [REWRITE_TAC[UNION_SUBSET; SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
        CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
         [EXISTS_TAC `tensor_ring_inl (k:A ring,K:E ring,l:B ring)
                       (i:A->E,h:A->B) x`;
          EXISTS_TAC `tensor_ring_inr (k:A ring,K:E ring,l:B ring)
                       (i:A->E,h:A->B) x`] THEN
        ASM_SIMP_TAC[] THEN ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE];
        MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `tensor_ring (k:A ring,K:E ring,l:B ring) (i:A->E,h:A->B)`
          THEN
        ASM_REWRITE_TAC[CARRIER_SUBRING_OF]];
      ALL_TAC] THEN
    REWRITE_TAC[ring_isomorphism; ring_isomorphisms] THEN
    DISCH_THEN(X_CHOOSE_THEN vv STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `ring_monomorphism
       (L:F ring,tensor_ring (k:A ring,K:E ring,l:B ring) (i:A->E,h:A->B)) v`
    ASSUME_TAC THENL
     [REWRITE_TAC[ring_monomorphism] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC
     `\y:F. tensor_ring_lift (k:A ring,K:E ring,l:B ring,l':D ring)
        (i:A->E,h:A->B,(g:E->D) o i) (g,j:B->D) (v y)` THEN
    REWRITE_TAC[field_extension; BETA_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(\y:F. tensor_ring_lift (k:A ring,K:E ring,l:B ring,l':D ring)
          (i:A->E,h:A->B,(g:E->D) o i) (g,j:B->D) (v y)) =
        tensor_ring_lift (k,K,l,l') (i,h,g o i) (g,j) o v`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC RING_MONOMORPHISM_COMPOSE THEN
      EXISTS_TAC `tensor_ring (k:A ring,K:E ring,l:B ring) (i:A->E,h:A->B)` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `v ((j1:B->F) x) =
                    tensor_ring_inr (k:A ring,K:E ring,l:B ring) (i:A->E,h:A->B)
                      x`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE]; ASM_SIMP_TAC[]];
      X_GEN_TAC `c:E` THEN DISCH_TAC THEN
      SUBGOAL_THEN `v ((h1:E->F) c) =
                    tensor_ring_inl (k:A ring,K:E ring,l:B ring) (i:A->E,h:A->B)
                      c`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[ring_homomorphism; SUBSET; IN_IMAGE]; ASM_SIMP_TAC[]]]) in
  let C8C_ITER_FROB = prove
   (`!k' l' (h':C->D) fr.
       field_extension (k',l') h' /\ ring_homomorphism (l',l') fr /\
       integral_extension (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c)
       ==> !n. ring_homomorphism (l',l') (ITER n fr) /\
               integral_extension (l',l') (ITER n fr) /\
               algebraic_extension (l',l') (ITER n fr) /\
               (!c. c IN ring_carrier k' ==> ITER n fr (h' c) = h' c)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field (l':D ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_monomorphism (l',l') (fr:D->D)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l':D ring`; `l':D ring`; `fr:D->D`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 l':D`) THEN
      ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `algebraic_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[algebraic_extension; field_extension] THEN
      ASM_SMT_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC; integral_extension;
                    field_extension];
      ALL_TAC] THEN
    SUBGOAL_THEN `!n. algebraic_extension (l',l') (ITER n (fr:D->D))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [SUBGOAL_THEN `ITER 0 (fr:D->D) = I` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; ITER; I_THM];
          ASM_REWRITE_TAC[ALGEBRAIC_EXTENSION_REFL]];
        SUBGOAL_THEN `ITER (SUC n) (fr:D->D) = fr o ITER n fr` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; ITER; o_THM];
          MATCH_MP_TAC ALGEBRAIC_EXTENSION_TRANS THEN
          EXISTS_TAC `l':D ring` THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n c. c IN ring_carrier k' ==> ITER n (fr:D->D) ((h':C->D) c) = h' c`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `field_extension (l',l') (ITER n (fr:D->D))` ASSUME_TAC THENL
     [ASM_SMT_TAC[algebraic_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_homomorphism (l',l') (ITER n (fr:D->D))` ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[integral_extension] THEN
    ASM_SMT_TAC[INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC; algebraic_extension]) in
  let C8C_ITER_PREIMAGE =
    let lemA = prove
     (`!(l':D ring) g.
         (!y. y IN ring_carrier l' ==> g y IN ring_carrier l')
         ==> !n u. u SUBSET ring_carrier l'
                   ==> ITER n (\u. {y | y IN ring_carrier l' /\ g y IN u}) u =
                       {y | y IN ring_carrier l' /\ ITER n g y IN u}`,
      REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
       [REWRITE_TAC[ITER] THEN SET_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `u:D->bool` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [CONJUNCT2 ITER] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; ITER_ALT] THEN ASM_SMT_TAC[]) in
    prove
   (`!(l':D ring) fr.
       (!y. y IN ring_carrier l' ==> fr y IN ring_carrier l')
       ==> !n m u.
             u SUBSET ring_carrier l'
             ==> ITER m (\u. {y | y IN ring_carrier l' /\ ITER n fr y IN u}) u =
                 ITER (n * m) (\u. {y | y IN ring_carrier l' /\ fr y IN u}) u`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n y. y IN ring_carrier l' ==> ITER n (fr:D->D) y IN ring_carrier l'`
    ASSUME_TAC THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
    SUBGOAL_THEN `!n m (y:D). ITER m (ITER n fr) y = ITER (n * m) fr y`
    ASSUME_TAC THENL
     [GEN_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[ITER; MULT_CLAUSES; ITER_ADD];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l':D ring`; `ITER n (fr:D->D)`] lemA) THEN
    MP_TAC(ISPECL [`l':D ring`; `fr:D->D`] lemA) THEN
    ASM_SIMP_TAC[]) in
  let C8C_HALG_LEVEL = prove
   (`!(k':C ring) q n.
       (!a. a IN ring_carrier k' ==> ?m. 0 < m /\ ring_pow k' a (q EXP m) = a)
       ==> !a. a IN ring_carrier k'
               ==> ?m. 0 < m /\ ring_pow k' a ((q EXP n) EXP m) = a`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `a:C` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:C`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[EXP_EXP] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM EXP_EXP] THEN SPEC_TAC(`n:num`,`n:num`) THEN
    INDUCT_TAC THEN ASM_SIMP_TAC[EXP; RING_POW_1; RING_POW_MUL]) in
  let C8C_RING_ENDOMORPHISM_POW_CARD = prove
     (`!k l (h:A->B).
            field_extension (k,l) h /\ FINITE (ring_carrier k)
            ==> ring_endomorphism l (\x. ring_pow l x (CARD (ring_carrier k)))`,
      (* Library/finite_fields.ml *)
      ACCEPT_TAC FIELD_EXTENSION_POW_CARD_RING_ENDOMORPHISM) in
  let C8C_FROB_ON_LEVEL = prove
   (`!(K:E ring) (L:F ring) (l:B ring) (l':D ring) h1 j1 jn (f:D->D).
       field_extension (K,L) h1 /\ field_extension (l,L) j1 /\
       field_extension (L,l') jn /\ FINITE (ring_carrier K) /\
       subring_generated L
        (IMAGE h1 (ring_carrier K) UNION IMAGE j1 (ring_carrier l)) = L /\
       ring_homomorphism (l',l') f /\
       (!c. c IN ring_carrier K ==> f (jn (h1 c)) = jn (h1 c)) /\
       (!x. x IN ring_carrier l
            ==> f (jn (j1 x)) = jn (j1 (ring_pow l x (CARD (ring_carrier K)))))
       ==> !x. x IN ring_carrier L
               ==> f (jn x) = jn (ring_pow L x (CARD (ring_carrier K)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_homomorphism (L,l') (jn:F->D) /\ ring_homomorphism (K,L) (h1:E->F) /\
      ring_homomorphism (l,L) (j1:B->F) /\ field (K:E ring)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:E ring`; `L:F ring`; `h1:E->F`]
      C8C_RING_ENDOMORPHISM_POW_CARD) THEN
    ASM_REWRITE_TAC[ring_endomorphism] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!c. c IN ring_carrier K
          ==> ring_pow L ((h1:E->F) c) (CARD(ring_carrier(K:E ring))) = h1 c`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       `(h1:E->F)(ring_pow K c (CARD(ring_carrier(K:E ring))))` THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
        AP_TERM_TAC THEN MATCH_MP_TAC FINITE_INTEGRAL_DOMAIN_POW_CARD THEN
        ASM_SMT_TAC[FIELD_IMP_INTEGRAL_DOMAIN]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN ring_carrier l
          ==> ring_pow L ((j1:B->F) y) (CARD(ring_carrier(K:E ring))) =
              j1 (ring_pow l y (CARD(ring_carrier K)))`
    ASSUME_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_POW]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(f:D->D) o (jn:F->D)`;
      `(jn:F->D) o (\x. ring_pow (L:F ring) x (CARD(ring_carrier(K:E ring))))`;
      `L:F ring`; `l':D ring`;
      `IMAGE (h1:E->F) (ring_carrier K) UNION IMAGE (j1:B->F) (ring_carrier l)`]
     RING_HOMOMORPHISMS_EQ_FROM_SUBRING_GENERATED) THEN
    ASM_REWRITE_TAC[o_THM] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNION; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[BETA_THM] THEN MESON_TAC[]]) in
  let C8C_ITER_FROB_POW = prove
   (`!(l:B ring) (l':D ring) (j:B->D) fr q.
       ring_homomorphism (l,l') j /\ ring_homomorphism (l',l') fr /\
       (!x. x IN ring_carrier l ==> fr (j x) = j (ring_pow l x q))
       ==> !n x. x IN ring_carrier l
                 ==> ITER n fr (j x) = j (ring_pow l x (q EXP n))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
    ASM_SIMP_TAC[ITER; EXP; RING_POW_1; RING_POW] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    TRANS_TAC EQ_TRANS `ring_pow (l:B ring) x (q EXP n * q)` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_POW_MUL]; REWRITE_TAC[MULT_SYM]]) in
  let C8C_ITER_T = prove
   (`!k' l' (h':C->D) fr tp.
       field_extension (k',l') h' /\ ring_homomorphism (l',l') fr /\
       integral_extension (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') tp /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> tp (right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                right_coset
                 (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 (curve_divisor_pushforward (l',l') fr d))
       ==> !n. 0 < n
               ==> group_homomorphism
                    (curve_pic0 (k',l') h',curve_pic0 (k',l') h') (ITER n tp) /\
                   (!d. d IN group_carrier
                          (free_abelian_group {w | curve_place (k',l') h' w}) /\
                        curve_divisor_degree (k',l') h' d = &0
                        ==> ITER n tp (right_coset
                            (free_abelian_group {w | curve_place (k',l') h' w})
                            (curve_principal_divisors (k',l') h' INTER
                             {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                            right_coset
                             (free_abelian_group {w | curve_place (k',l') h' w})
                             (curve_principal_divisors (k',l') h' INTER
                              {e | curve_divisor_degree (k',l') h' e = &0})
                             (curve_divisor_pushforward (l',l') (ITER n fr)
                               d))`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "hT" (last (CONJUNCTS th)) THEN
                         STRIP_ASSUME_TAC th) THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`]
      C8C_ITER_FROB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `algebraic_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [SUBGOAL_THEN `fr = ITER 1 (fr:D->D)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER_1]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. (!c. c IN ring_carrier k' ==> g ((h':C->D) c) = h' c)
          ==> curve_place (k',l') (g o h') = curve_place (k',l') h' /\
              curve_divisor_degree (k',l') (g o h') =
              curve_divisor_degree (k',l') h'`
    (LABEL_TAC "cong") THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `(g:D->D) o (h':C->D)`;
                     `h':C->D`] CURVE_PLACE_CONG) THEN
      ASM_SIMP_TAC[o_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m d. d IN group_carrier
                 (free_abelian_group {w | curve_place (k',l') (h':C->D) w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> curve_divisor_pushforward (l',l') (ITER m fr) d IN
                group_carrier
                 (free_abelian_group {w | curve_place (k',l') h' w}) /\
                curve_divisor_degree (k',l') h'
                 (curve_divisor_pushforward (l',l') (ITER m fr) d) = &0`
    (LABEL_TAC "push") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "cong" (MP_TAC o SPEC `ITER m (fr:D->D)`) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                     `ITER m (fr:D->D)`; `d:(D->bool)frag`]
        CURVE_DIVISOR_DEGREE_PUSHFORWARD) THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `h':C->D`;
                     `ITER m (fr:D->D)`; `d:(D->bool)frag`]
        CURVE_DIVISOR_PUSHFORWARD_DIVISOR) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!m d. d IN group_carrier
                 (free_abelian_group {w | curve_place (k',l') (h':C->D) w})
            ==> curve_divisor_pushforward (l',l') fr
                 (curve_divisor_pushforward (l',l') (ITER m fr) d) =
                curve_divisor_pushforward (l',l') (ITER (SUC m) fr) d`
    (LABEL_TAC "trans") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ITER (SUC m) fr = ITER m fr o (fr:D->D)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; ITER_ALT]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `l':D ring`; `l':D ring`;
                     `h':C->D`; `fr:D->D`; `ITER m (fr:D->D)`;
                     `d:(D->bool)frag`] CURVE_DIVISOR_PUSHFORWARD_TRANS) THEN
      DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN `!c. c IN ring_carrier k'
                        ==> (ITER m fr o (fr:D->D)) ((h':C->D) c) = h' c`
      ASSUME_TAC THENL [ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
      USE_THEN "cong" (MP_TAC o SPEC `ITER m fr o (fr:D->D)`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM o_ASSOC] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. group_homomorphism
           (curve_pic0 (k',l') h',curve_pic0 (k',l') h') (ITER (SUC n) tp) /\
          (!d. d IN group_carrier
                 (free_abelian_group {w | curve_place (k',l') (h':C->D) w}) /\
               curve_divisor_degree (k',l') h' d = &0
               ==> ITER (SUC n) tp (right_coset
                   (free_abelian_group {w | curve_place (k',l') h' w})
                   (curve_principal_divisors (k',l') h' INTER
                    {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                   right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0})
                    (curve_divisor_pushforward (l',l') (ITER (SUC n) fr) d))`
    ASSUME_TAC THENL
     [INDUCT_TAC THENL
       [SUBGOAL_THEN `ITER (SUC 0)
         (tp:((D->bool)frag->bool)->((D->bool)frag->bool)) = tp /\
                      ITER (SUC 0) fr = (fr:D->D)`
          (fun th -> ASM_REWRITE_TAC[th]) THEN
        REWRITE_TAC[FUN_EQ_THM; ITER];
        ALL_TAC] THEN
      FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih")) THEN
      CONJ_TAC THENL
       [ONCE_REWRITE_TAC[CONJUNCT2 ITER_POINTLESS] THEN
        MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
        EXISTS_TAC `curve_pic0 (k',l') (h':C->D)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `d:(D->bool)frag` THEN STRIP_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o ONCE_DEPTH_CONV)
       [CONJUNCT2 ITER_POINTLESS] THEN
      REWRITE_TAC[o_THM] THEN
      USE_THEN "ih" (MP_TAC o SPEC `d:(D->bool)frag`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "push" (MP_TAC o SPECL [`SUC n`; `d:(D->bool)frag`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      USE_THEN "hT" (MP_TAC o SPEC
       `curve_divisor_pushforward (l',l') (ITER (SUC n) fr) (d:(D->bool)frag)`)
         THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "trans" (MP_TAC o SPECL [`SUC n`; `d:(D->bool)frag`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
      ALL_TAC] THEN
    INDUCT_TAC THEN REWRITE_TAC[LT_REFL] THEN ASM_REWRITE_TAC[]) in
  let C8C_AT_LEVEL = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) f t.

       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       (!a. a IN ring_carrier k'
            ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
       ring_homomorphism (l',l') f /\
       (!c. c IN ring_carrier k' ==> f (h' c) = h' c) /\
       integral_extension (l',l') f /\
       (!x. x IN ring_carrier l
            ==> f (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') t /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> t (right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                right_coset
                 (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 (curve_divisor_pushforward (l',l') f d)) /\
       algebraic_extension (l',l') f
       ==> ?Q (beta:num->complex).
            FINITE {c | c IN group_carrier (curve_pic0 (k',l') h') /\ t c = c}
              /\
            ring_polynomial integer_ring Q /\ monic integer_ring Q /\
            poly_deg integer_ring Q = 2 * curve_genus (k',l') h' /\
            (!z. vsum (0..poly_deg integer_ring Q)
                      (\i. Cx(real_of_int(coeff i Q)) * z pow i) =
                 cproduct (1..poly_deg integer_ring Q) (\i. z - beta i)) /\
            (!m. 0 < m
                 ==> Cx(&(CARD {w | curve_place (k',l') h' w /\
                                    ITER m (\u. {y | y IN ring_carrier l' /\
                                                     f y IN u}) w = w})) =
                     Cx(&(CARD (ring_carrier k)) pow m + &1) -
                     vsum (1..poly_deg integer_ring Q) (\i. beta i pow m)) /\
            poly_eval integer_ring Q (&1) =
            &(CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\ t c =
              c})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `f:D->D`;
                   `t:((D->bool)frag->bool)->((D->bool)frag->bool)`]
      CURVE_PIC0_FROBENIUS_FIXED_CARD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `f:D->D`]
      CURVE_FROBENIUS_FIXED_PLACES_MONIC_POLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`Q:(1->num)->int`; `beta:num->complex`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`Q:(1->num)->int`; `beta:num->complex`] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `f:D->D`; `Q:(1->num)->int`;
                   `beta:num->complex`]
      CURVE_FROBENIUS_POLY_EVAL_ONE_PIC0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[]) in
  let C8C_LEVEL_EMBED = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) (k1:E ring) (l1:F ring)
      (i:A->E) (h1:E->F) (j1:B->F) n.
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       field_extension (k,k1) i /\ FINITE (ring_carrier k1) /\
       field_extension (k1,l1) h1 /\ field_extension (l,l1) j1 /\
       (!c. c IN ring_carrier k ==> j1 (h c) = h1 (i c)) /\
       extension_degree (k,k1) i = n /\
       subring_generated l1
        (IMAGE h1 (ring_carrier k1) UNION IMAGE j1 (ring_carrier l)) = l1
       ==> ?jn. field_extension (l1,l') jn /\
                (!x. x IN ring_carrier l ==> jn (j1 x) = j x) /\
                (!c. c IN ring_carrier k1
                     ==> jn (h1 c) IN IMAGE h' (ring_carrier k')) /\
                CARD (ring_carrier k1) = CARD (ring_carrier k) EXP n`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`] CURVE_BASE_CHANGE_FINITE_CONSTANT_MAP)
                     THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `i0:A->C` STRIP_ASSUME_TAC)]
       THEN
    MP_TAC(ISPECL [`k:A ring`; `k1:E ring`; `k':C ring`; `i:A->E`; `i0:A->C`]
      ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMP_ALGEBRAIC_EXTENSION THEN
        ASM_SMT_TAC[FINITE_EQ_FIELD_EXTENSION];
        ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
      DISCH_THEN(X_CHOOSE_THEN `e:E->C` STRIP_ASSUME_TAC)] THEN
    SUBGOAL_THEN `field_extension (k1,l') ((h':C->D) o (e:E->C))` ASSUME_TAC
      THENL
     [SUBGOAL_THEN `ring_homomorphism (k1,l') ((h':C->D) o (e:E->C))`
      ASSUME_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `k':C ring` THEN
        ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN `field (k1:E ring) /\ field (l':D ring)` STRIP_ASSUME_TAC
        THENL
       [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
      ASM_REWRITE_TAC[field_extension] THEN
      MP_TAC(ISPECL [`k1:E ring`; `l':D ring`; `(h':C->D) o (e:E->C)`]
        FIELD_HOMOMORPHISM_IMP_MONOMORPHISM) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
      DISCH_THEN(MP_TAC o SPEC `ring_1 k1:E`) THEN
      ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k1:E ring`; `l1:F ring`;
                   `l':D ring`; `h:A->B`; `i:A->E`; `h1:E->F`; `j1:B->F`;
                   `j:B->D`; `(h':C->D) o (e:E->C)`] C8C_LIFT_EMBED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[o_THM] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `jn:F->D` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:E` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN
      UNDISCH_TAC `ring_homomorphism(k1,k') (e:E->C)` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[];
      MP_TAC(ISPECL [`i:A->E`; `k:A ring`; `k1:E ring`] CARD_EXTENSION_DEGREE)
        THEN
      ASM_REWRITE_TAC[]]) in
  let C8C_LEVEL_GEN = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr tp n.
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       (!a. a IN ring_carrier k'
            ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
       ring_homomorphism (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       integral_extension (l',l') fr /\
       (!x. x IN ring_carrier l
            ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') tp /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> tp (right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                right_coset
                 (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 (curve_divisor_pushforward (l',l') fr d)) /\
       0 < n /\
       (?(k1:E ring) (l1:F ring) (i:A->E) (h1:E->F) (j1:B->F).
          field_extension (k,k1) i /\ FINITE(ring_carrier k1) /\
          field_extension (k1,l1) h1 /\ field_extension (l,l1) j1 /\
          (!c. c IN ring_carrier k ==> j1(h c) = h1(i c)) /\
          finite_extension (l,l1) j1 /\
          curve_over (k1,l1) h1 /\
          finitely_generated_extension (k1,l1) h1 /\
          extension_degree (k,k1) i = n /\
          subring_generated l1
           (IMAGE h1 (ring_carrier k1) UNION IMAGE j1 (ring_carrier l)) = l1 /\
          curve_lspace (k1,l1) h1 frag_0 = IMAGE h1 (ring_carrier k1))
       ==> ?Q (beta:num->complex).
            FINITE {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                        ITER n tp c = c} /\
            ring_polynomial integer_ring Q /\ monic integer_ring Q /\
            poly_deg integer_ring Q = 2 * curve_genus (k',l') h' /\
            (!z. vsum (0..poly_deg integer_ring Q)
                      (\i. Cx(real_of_int(coeff i Q)) * z pow i) =
                 cproduct (1..poly_deg integer_ring Q) (\i. z - beta i)) /\
            (!m. 0 < m
                 ==> Cx(&(CARD {w | curve_place (k',l') h' w /\
                                    ITER (n * m) (\u. {y | y IN ring_carrier l'
                                      /\
                                                     fr y IN u}) w = w})) =
                     Cx(&(CARD (ring_carrier k)) pow (n * m) + &1) -
                     vsum (1..poly_deg integer_ring Q) (\i. beta i pow m)) /\
            poly_eval integer_ring Q (&1) =
            &(CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                        ITER n tp c = c})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `k1:E ring`; `l1:F ring`; `i:A->E`;
                   `h1:E->F`; `j1:B->F`; `n:num`] C8C_LEVEL_EMBED) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_THEN `jn:F->D` STRIP_ASSUME_TAC)]
       THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`]
      C8C_ITER_FROB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `fr:D->D`;
                   `CARD (ring_carrier (k:A ring))`] C8C_ITER_FROB_POW) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`k1:E ring`; `l1:F ring`; `l:B ring`; `l':D ring`;
                   `h1:E->F`; `j1:B->F`; `jn:F->D`; `ITER n (fr:D->D)`]
      C8C_FROB_ON_LEVEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `c:E` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(jn:F->D) (h1 (c:E)) IN IMAGE (h':C->D) (ring_carrier k')`
        MP_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[IN_IMAGE]] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[];
        X_GEN_TAC `x:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_POW]];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `subfield_generated l'
       (IMAGE (h':C->D) (ring_carrier k') UNION IMAGE (jn:F->D) (ring_carrier
         l1)) =
      l'`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBFIELD_GENERATED_SUPERSET] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC
       `ring_carrier (subfield_generated l'
          (IMAGE (h':C->D) (ring_carrier k') UNION
           IMAGE (j:B->D) (ring_carrier l)))` THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[SUBSET_REFL]; MATCH_MP_TAC SUBFIELD_GENERATED_MONO] THEN
      SUBGOAL_THEN `!x. x IN ring_carrier l ==> (j1:B->F) x IN ring_carrier l1`
      ASSUME_TAC THENL
       [UNDISCH_TAC `field_extension (l,l1) (j1:B->F)` THEN
        REWRITE_TAC[field_extension; ring_monomorphism; ring_homomorphism;
                    SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_UNION; IN_IMAGE] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!a. a IN ring_carrier k'
          ==> ?m. 0 < m /\
                  ring_pow k' a (CARD (ring_carrier (k1:E ring)) EXP m) = (a:C)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC C8C_HALG_LEVEL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
                   `tp:((D->bool)frag->bool)->((D->bool)frag->bool)`]
                     C8C_ITER_T) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k1:E ring`; `l1:F ring`; `k':C ring`; `l':D ring`;
                   `h1:E->F`; `h':C->D`; `jn:F->D`; `ITER n (fr:D->D)`;
                   `ITER n (tp:((D->bool)frag->bool)->((D->bool)frag->bool))`]
                     C8C_AT_LEVEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Q:(1->num)->int` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `beta:num->complex` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{w | curve_place (k',l') (h':C->D) w /\
           ITER (n * m) (\u. {y | y IN ring_carrier l' /\ fr y IN u}) w = w} =
      {w | curve_place (k',l') h' w /\
           ITER m (\u. {y | y IN ring_carrier l' /\ ITER n fr y IN u}) w = w}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `w:D->bool` THEN
      ASM_CASES_TAC `curve_place (k',l') (h':C->D) w` THEN ASM_REWRITE_TAC[]
        THEN
      MP_TAC(ISPECL [`l':D ring`; `fr:D->D`] C8C_ITER_PREIMAGE) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `ring_homomorphism (l',l') (fr:D->D)` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          MESON_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`n:num`; `m:num`; `w:D->bool`]) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[CURVE_PLACE_IMP];
        DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_POW; REAL_POW_POW]) in
  let C8C_LEVEL =
    let th1 = CURVE_CONSTANT_EXTENSION_OF_FINITE in
    let evs = fst(strip_exists(rand(snd(strip_forall(concl th1))))) in
    let tyE = hd(snd(dest_type(type_of(el 0 evs))))
    and tyF = hd(snd(dest_type(type_of(el 1 evs)))) in
    let gen = INST_TYPE [tyE,`:E`; tyF,`:F`] C8C_LEVEL_GEN in
    prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr tp n.
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       (!a. a IN ring_carrier k'
            ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
       ring_homomorphism (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       integral_extension (l',l') fr /\
       (!x. x IN ring_carrier l
            ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') tp /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> tp (right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                right_coset
                 (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 (curve_divisor_pushforward (l',l') fr d)) /\
       0 < n
       ==> ?Q (beta:num->complex).
            FINITE {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                        ITER n tp c = c} /\
            ring_polynomial integer_ring Q /\ monic integer_ring Q /\
            poly_deg integer_ring Q = 2 * curve_genus (k',l') h' /\
            (!z. vsum (0..poly_deg integer_ring Q)
                      (\i. Cx(real_of_int(coeff i Q)) * z pow i) =
                 cproduct (1..poly_deg integer_ring Q) (\i. z - beta i)) /\
            (!m. 0 < m
                 ==> Cx(&(CARD {w | curve_place (k',l') h' w /\
                                    ITER (n * m) (\u. {y | y IN ring_carrier l'
                                      /\
                                                     fr y IN u}) w = w})) =
                     Cx(&(CARD (ring_carrier k)) pow (n * m) + &1) -
                     vsum (1..poly_deg integer_ring Q) (\i. beta i pow m)) /\
            poly_eval integer_ring Q (&1) =
            &(CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                        ITER n tp c = c})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `fr:D->D`;
                   `tp:((D->bool)frag->bool)->((D->bool)frag->bool)`; `n:num`]
      gen) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC CURVE_CONSTANT_EXTENSION_OF_FINITE THEN
    REPEAT CONJ_TAC THEN
    TRY(ASM_MESON_TAC[field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM]) THEN
    ASM_ARITH_TAC) in
  let C8C_FIX_PRODUCT = prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr tp (P:(1->num)->int)
      (alpha:num->complex) n.
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       (!a. a IN ring_carrier k'
            ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
       ring_homomorphism (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       integral_extension (l',l') fr /\
       (!x. x IN ring_carrier l
            ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') tp /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> tp (right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                right_coset
                 (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 (curve_divisor_pushforward (l',l') fr d)) /\
       (!n. 0 < n
            ==> Cx(&(CARD {w | curve_place (k',l') h' w /\
                               ITER n (\u. {y | y IN ring_carrier l' /\
                                                fr y IN u}) w = w})) =
                Cx(&(CARD (ring_carrier k)) pow n + &1) -
                vsum (1..poly_deg integer_ring P) (\i. alpha i pow n)) /\
       0 < n
       ==> FINITE {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                       ITER n tp c = c} /\
           Cx(&(CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                          ITER n tp c = c})) =
           cproduct (1..poly_deg integer_ring P) (\i. Cx(&1) - alpha i pow n)`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> LABEL_TAC "cnt" (el 17 (CONJUNCTS th)) THEN
                         STRIP_ASSUME_TAC th) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`; `h:A->B`;
                   `h':C->D`; `j:B->D`; `fr:D->D`;
                     `tp:((D->bool)frag->bool)->((D->bool)frag->bool)`; `n:num`]
                       C8C_LEVEL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:(1->num)->int` (X_CHOOSE_THEN
      `beta:num->complex`
     (fun th -> LABEL_TAC "lev" (el 5 (CONJUNCTS th)) THEN
                LABEL_TAC "fac" (el 4 (CONJUNCTS th)) THEN
                LABEL_TAC "ev" (el 6 (CONJUNCTS th)) THEN
                STRIP_ASSUME_TAC th))) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `Q:(1->num)->int` C12B_EVAL_ONE_CX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "fac" (MP_TAC o SPEC `Cx(&1)`) THEN
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ev" SUBST1_TAC THEN REWRITE_TAC[int_of_num_th] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC COMPLEX_POWER_SUMS_EQ_IMP_ONE_SUB_PRODUCTS_EQ THEN
    X_GEN_TAC `r:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_POW_POW] THEN
    SUBGOAL_THEN `0 < r /\ 0 < n * r` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[LT_MULT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "lev" (MP_TAC o C MP (ASSUME `0 < r`) o SPEC `r:num`) THEN
    USE_THEN "cnt" (MP_TAC o C MP (ASSUME `0 < n * r`) o SPEC `n * r:num`) THEN
    DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP
     (COMPLEX_RING `!x a b:complex. x - a = x - b ==> b = a`))) in
  let C8C_PRIMARY = prove
   (`!k' l' (h':C->D) (f:((D->bool)frag->bool)->((D->bool)frag->bool)) p.
       field l' /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') f /\
       FINITE {c | c IN group_carrier (curve_pic0 (k',l') h') /\ f c = c} /\
       prime p
       ==> CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\ f c = c /\
                     ?m. group_pow (curve_pic0 (k',l') h') c (p EXP m) =
                         group_id (curve_pic0 (k',l') h')} =
           p EXP index p
            (CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\ f c = c})`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `{c | c IN group_carrier (curve_pic0 (k',l') (h':C->D)) /\
           (f:((D->bool)frag->bool)->((D->bool)frag->bool)) c = c}
      subgroup_of (curve_pic0 (k',l') h')`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism (curve_pic0 (k',l') (h':C->D),curve_pic0 (k',l') h')
         (f:((D->bool)frag->bool)->((D->bool)frag->bool))` THEN
      REWRITE_TAC[subgroup_of; group_homomorphism; SUBSET; IN_ELIM_THM;
                  FORALL_IN_IMAGE] THEN
      SIMP_TAC[GROUP_ID; GROUP_INV; GROUP_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `abelian_group (curve_pic0 (k',l') (h':C->D))` ASSUME_TAC THENL
     [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`subgroup_generated (curve_pic0 (k',l') (h':C->D))
        {c | c IN group_carrier (curve_pic0 (k',l') h') /\
             (f:((D->bool)frag->bool)->((D->bool)frag->bool)) c = c}`;
      `p:num`] FINITE_ABELIAN_GROUP_PRIMARY_CARD) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      ABELIAN_SUBGROUP_GENERATED;
                 GROUP_POW_SUBGROUP_GENERATED; CONJUNCT2 SUBGROUP_GENERATED]
                   THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_ASSOC]) in
  let C8C_RESULTANT = prove
   (`!(P:(1->num)->int) (alpha:num->complex) n N.
       ring_polynomial integer_ring P /\ monic integer_ring P /\
       EVEN (poly_deg integer_ring P) /\
       (!z. vsum (0..poly_deg integer_ring P)
                 (\i. Cx(real_of_int(coeff i P)) * z pow i) =
            cproduct (1..poly_deg integer_ring P) (\i. z - alpha i)) /\
       Cx(&N) =
       cproduct (1..poly_deg integer_ring P) (\i. Cx(&1) - alpha i pow n)
       ==> poly_resultant integer_ring
            (poly_sub integer_ring
              (ring_pow (poly_ring integer_ring (:1))
                (poly_var integer_ring one) n)
              (poly_const integer_ring (&1))) P = &N`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPEC `complex_ring` RING_HOMOMORPHISM_INTEGER_RING_OF_INT) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_monomorphism(integer_ring,complex_ring) (ring_of_int complex_ring)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ring_monomorphism] THEN
      REWRITE_TAC[COMPLEX_RING_OF_INT] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      SIMP_TAC[CX_INJ; GSYM int_eq];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_polynomial integer_ring
       (poly_sub integer_ring
         (ring_pow (poly_ring integer_ring (:1)) (poly_var integer_ring one) n)
         (poly_const integer_ring (&1)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_POLYNOMIAL_SUB THEN
      REWRITE_TAC[RING_POLYNOMIAL_CONST; INTEGER_RING; IN_UNIV] THEN
      REWRITE_TAC[RING_POLYNOMIAL] THEN MATCH_MP_TAC RING_POW THEN
      REWRITE_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_VAR];
      ALL_TAC] THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism]) THEN
    REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
    MP_TAC(ISPECL [`ring_of_int complex_ring`; `integer_ring`; `complex_ring`;
      `poly_sub integer_ring
        (ring_pow (poly_ring integer_ring (:1)) (poly_var integer_ring one) n)
        (poly_const integer_ring (&1))`; `P:(1->num)->int`]
      POLY_RESULTANT_HOMOMORPHISM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN CONJ_TAC THEN
      MATCH_MP_TAC POLY_DEG_MONOMORPHIC_IMAGE THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[C8C_XPOW_SUB1_IMAGE] THEN
    MP_TAC(ISPECL [`complex_ring`; `ring_of_int complex_ring o
      (P:(1->num)->int)`;
      `n:num`; `\i. (alpha:num->complex)(SUC i)`]
      POLY_RESULTANT_X_POW_SUB_1_ROOTS) THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MP_TAC(ISPECL [`integer_ring`; `complex_ring`; `ring_of_int complex_ring`;
      `P:(1->num)->int`] POLY_DEG_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC C8C_SPLIT_IMAGE THEN
       ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[COMPLEX_RING_PRODUCT; FINITE_NUMSEG_LT; COMPLEX_RING_SUB;
             COMPLEX_RING_POW; COMPLEX_RING_OF_INT] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[int_of_num_th; BETA_RULE(ISPEC
      `\i. Cx(&1) - (alpha:num->complex) i pow n` C8C_CPRODUCT_SHIFT)] THEN
    ASM_REWRITE_TAC[]) in
  prove
   (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) fr T.
       field_extension (k,l) h /\ field_extension (k',l') h' /\
       field_extension (l,l') j /\
       FINITE (ring_carrier k) /\ algebraically_closed_field k' /\
       curve_over (k,l) h /\ curve_over (k',l') h' /\
       finitely_generated_extension (k,l) h /\
       curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
       subfield_generated l'
        (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
       (!a. a IN ring_carrier k'
            ==> ?n. 0 < n /\ ring_pow k' a (CARD (ring_carrier k) EXP n) = a) /\
       ring_homomorphism (l',l') fr /\
       (!c. c IN ring_carrier k' ==> fr (h' c) = h' c) /\
       integral_extension (l',l') fr /\
       (!x. x IN ring_carrier l
            ==> fr (j x) = j (ring_pow l x (CARD (ring_carrier k)))) /\
       group_homomorphism (curve_pic0 (k',l') h',curve_pic0 (k',l') h') T /\
       (!d. d IN group_carrier
                  (free_abelian_group {w | curve_place (k',l') h' w}) /\
            curve_divisor_degree (k',l') h' d = &0
            ==> T (right_coset
                    (free_abelian_group {w | curve_place (k',l') h' w})
                    (curve_principal_divisors (k',l') h' INTER
                     {e | curve_divisor_degree (k',l') h' e = &0}) d) =
                right_coset
                 (free_abelian_group {w | curve_place (k',l') h' w})
                 (curve_principal_divisors (k',l') h' INTER
                  {e | curve_divisor_degree (k',l') h' e = &0})
                 (curve_divisor_pushforward (l',l') fr d))
       ==> ?P (alpha:num->complex).
            ring_polynomial integer_ring P /\ monic integer_ring P /\
            poly_deg integer_ring P = 2 * curve_genus (k',l') h' /\
            coeff 0 P = &(CARD (ring_carrier k)) pow curve_genus (k',l') h' /\
            (!z. vsum (0..poly_deg integer_ring P)
                      (\i. Cx(real_of_int(coeff i P)) * z pow i) =
                 cproduct (1..poly_deg integer_ring P) (\i. z - alpha i)) /\
            (!n. 0 < n
                 ==> FINITE {w | curve_place (k',l') h' w /\
                                 ITER n (\u. {y | y IN ring_carrier l' /\
                                                  fr y IN u}) w = w} /\
                     Cx(&(CARD {w | curve_place (k',l') h' w /\
                                    ITER n (\u. {y | y IN ring_carrier l' /\
                                                     fr y IN u}) w = w})) =
                     Cx(&(CARD (ring_carrier k)) pow n + &1) -
                     vsum (1..poly_deg integer_ring P) (\i. alpha i pow n)) /\
            (!n. 0 < n
                 ==> FINITE {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                                 ITER n T c = c} /\
                     Cx(&(CARD {c | c IN group_carrier (curve_pic0 (k',l') h')
                       /\
                                    ITER n T c = c})) =
                     cproduct (1..poly_deg integer_ring P)
                      (\i. Cx(&1) - alpha i pow n) /\
                     poly_resultant integer_ring
                      (poly_sub integer_ring
                        (ring_pow (poly_ring integer_ring (:1))
                          (poly_var integer_ring one) n)
                        (poly_const integer_ring (&1))) P =
                     &(CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                                 ITER n T c = c}) /\
                     (!p. prime p
                     ==> CARD {c | c IN group_carrier (curve_pic0 (k',l') h') /\
                                        ITER n T c = c /\
                                        ?m. group_pow (curve_pic0 (k',l') h') c
                                             (p EXP m) =
                                            group_id (curve_pic0 (k',l') h')} =
                              p EXP index p
                               (num_of_int(abs(poly_resultant integer_ring
                                 (poly_sub integer_ring
                                   (ring_pow (poly_ring integer_ring (:1))
                                     (poly_var integer_ring one) n)
                                   (poly_const integer_ring (&1))) P)))))`,
    MAP_EVERY X_GEN_TAC [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `j:B->D`; `fr:D->D`;
      `tp:((D->bool)frag->bool)->((D->bool)frag->bool)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`]
      C8C_ITER_FROB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `algebraic_extension (l',l') (fr:D->D)` ASSUME_TAC THENL
     [SUBGOAL_THEN `fr = ITER 1 (fr:D->D)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ITER_1]; ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `j:B->D`; `fr:D->D`]
      CURVE_FROBENIUS_FIXED_PLACES_MONIC_POLY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`P:(1->num)->int`; `alpha:num->complex`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`P:(1->num)->int`; `alpha:num->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
      `h:A->B`; `h':C->D`; `j:B->D`; `fr:D->D`;
      `tp:((D->bool)frag->bool)->((D->bool)frag->bool)`;
      `P:(1->num)->int`; `alpha:num->complex`; `n:num`] C8C_FIX_PRODUCT) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `fr:D->D`;
      `tp:((D->bool)frag->bool)->((D->bool)frag->bool)`] C8C_ITER_T) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`P:(1->num)->int`; `alpha:num->complex`; `n:num`;
      `CARD {c | c IN group_carrier (curve_pic0 (k',l') (h':C->D)) /\
                 ITER n (tp:((D->bool)frag->bool)->((D->bool)frag->bool)) c =
                 c}`]
      C8C_RESULTANT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[EVEN_DOUBLE]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`;
      `ITER n (tp:((D->bool)frag->bool)->((D->bool)frag->bool))`; `p:num`]
      C8C_PRIMARY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `field_extension (k',l') (h':C->D)` THEN
      SIMP_TAC[field_extension];
      REWRITE_TAC[]]);;
