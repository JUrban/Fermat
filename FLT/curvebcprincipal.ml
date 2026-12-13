(* ========================================================================= *)
(* Two theorems over algebraically closed fields, with no new constant.      *)
(* Principal divisors descend along a base change: for k and k'              *)
(* algebraically closed and l' = k'(l), a divisor of l whose lift to l' is   *)
(* principal is principal.                                                   *)
(* Values prescribed in L(e): given, for each of finitely many distinct      *)
(* places v_a, an element of L(e - sum over b <> a of v_b) outside L(e - sum *)
(* over b of v_b), and t_a of order e(v_a) at v_a, any values c_a are taken  *)
(* by t_a p at v_a for some p in L(e).                                       *)
(*                                                                           *)
(* Descent: the lift of d is frag_extend (\v. frag_of (lp v)) d for the      *)
(* canonical lift lp (CURVE_BASE_CHANGE_LIFT_DIVISOR_EQ); a nonzero element  *)
(* of its L-space gives one of L(d) through the span lemma                   *)
(* CURVE_BASE_CHANGE_LSPACE_SUBSET_SPAN                                      *)
(* (CURVE_BASE_CHANGE_LIFT_LSPACE_NONZERO); with d' = div(f'), f'^-1 and f'  *)
(* give nonzero x in L(d) and y in L(-d), and x y in L(0) = h(k) forces d =  *)
(* div(x^-1). The theorem holds without characteristic 0                     *)
(* (CURVE_BASE_CHANGE_PRINCIPAL_DESCENT_GEN). Prescribed values: the step    *)
(* element g_a has order -e(v_a) at v_a and order at least 1 - e(v_b) at the *)
(* other places (CURVE_LSPACE_STEP_ORDERS), and curvelinsys.ml's             *)
(* CURVE_EVAL_INTERPOLATE on the image of the places gives p.                *)
(*                                                                           *)
(* Some hypotheses are kept where the proofs do not need them: the descent   *)
(* does not use ring_char k = 0; the prescribed values use of curve_over     *)
(* only the nonzero place degrees, and not that e is a divisor.              *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 8 theorems of this file are kept.    *)

needs "FLT/curvebcgenus.ml";;

(* ------------------------------------------------------------------------- *)
(* The lift of d is d'                                                       *)
(* ------------------------------------------------------------------------- *)

(* A divisor d' with the values of d at the places over the places of l and  *)
(* 0 at the new places is the push-forward of d along the lift lp            *)
let CURVE_BASE_CHANGE_LIFT_DIVISOR_EQ = prove
 (`!k l k' l' (h:A->B) (h':C->D) (j:B->D) lp d d'.
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        (!v. curve_place (k,l) h v
             ==> {y | y IN ring_carrier l /\ j y IN lp v} = v) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v ==> ~(lp v = w))
             ==> (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d' IN group_carrier(free_abelian_group
                            {w | curve_place (k',l') h' w}) /\
        (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
               {y | y IN ring_carrier l /\ j y IN w} = v
               ==> dest_frag d' w = dest_frag d v) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v
                  ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
             ==> dest_frag d' w = &0)
        ==> frag_extend (\v. frag_of (lp v)) d = d'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pl") (CONJUNCTS_THEN2
   (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "res") (CONJUNCTS_THEN2
   (LABEL_TAC "new") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "over") (LABEL_TAC "off"))))))))
  THEN
  MATCH_MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`]
    CURVE_DIVISOR_EQ) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
                   `{v | curve_place (k,l) (h:A->B) v}`;
                   `{w | curve_place (k',l') (h':C->D) w}`;
                   `d:(B->bool)frag`] FRAG_EXTEND_FRAG_OF_IN) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `?v. curve_place (k,l) (h:A->B) v /\ (lp:(B->bool)->(D->bool)) v = w`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `v:B->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST_ALL_TAC o SYM))) THEN
    MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
                   `{v | curve_place (k,l) (h:A->B) v}`;
                   `d:(B->bool)frag`; `v:B->bool`]
      DEST_FRAG_EXTEND_FRAG_OF_INJ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "over" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "res" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ q) <=> p ==> ~q`]) THEN
    MP_TAC(ISPECL [`lp:(B->bool)->(D->bool)`;
                   `{v | curve_place (k,l) (h:A->B) v}`;
                   `d:(B->bool)frag`; `w:D->bool`]
      DEST_FRAG_EXTEND_FRAG_OF_NOT_IMAGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "off" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "new" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Nonzero elements of L-spaces descend                                      *)
(* ------------------------------------------------------------------------- *)

(* A nonzero element of L(lp_* d) on l' gives a nonzero element of L(d), by  *)
(* the span lemma CURVE_BASE_CHANGE_LSPACE_SUBSET_SPAN                       *)
let CURVE_BASE_CHANGE_LIFT_LSPACE_NONZERO = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) lp d f'.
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
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        (!P. curve_place (k,l) h P ==> curve_place (k',l') h' (lp P)) /\
        (!P f. curve_place (k,l) h P /\ f IN ring_carrier l
               ==> curve_ord l' (lp P) (j f) = curve_ord l P f) /\
        (!P Q. curve_place (k,l) h P /\ curve_place (k,l) h Q /\
               lp P = lp Q ==> P = Q) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v ==> ~(lp v = w))
             ==> (!v. curve_place (k,l) h v
                      ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))) /\
        d IN group_carrier (free_abelian_group {w | curve_place (k,l) h w}) /\
        f' IN curve_lspace (k',l') h' (frag_extend (\v. frag_of (lp v)) d) /\
        ~(f' = ring_0 l')
        ==> ?f. f IN curve_lspace (k,l) h d /\ ~(f = ring_0 l)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `lp:(B->bool)->(D->bool)`; `d:(B->bool)frag`; `f':D`]
    CURVE_BASE_CHANGE_LSPACE_SUBSET_SPAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `c:num->C`
    (X_CHOOSE_THEN `g:num->B` STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `?a:num. a IN s /\ ~((g:num->B) a = ring_0 l)` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(g:num->B) a` THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ ~q) <=> p ==> q`])] THEN
  UNDISCH_TAC `~((f':D) = ring_0 l')` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `f':D`)) THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN BETA_TAC THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:num->B) a = ring_0 l` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (l,l') (j:B->D) /\ ring_homomorphism (k',l') (h':C->D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP RING_HOMOMORPHISM_0 o check (fun th ->
    rand(concl th) = `j:B->D`)) THEN
  MATCH_MP_TAC RING_MUL_RZERO THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC `k':C ring` THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors descend                                                *)
(* ------------------------------------------------------------------------- *)

(* The theorem without ring_char k = 0: d' = lp_* d, 1/x in L(d') and x in   *)
(* L(-d') for d' = div(x) give nonzero f in L(d) and g in L(-d), and f g in  *)
(* L(0) = h(k) gives d = div(1/f)                                            *)
let CURVE_BASE_CHANGE_PRINCIPAL_DESCENT_GEN = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d d'.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\
        algebraically_closed_field k' /\
        (?x0. transcendental_over (k,l) h x0 /\
              finite_extension
               (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l)
                   I) /\
        (?x0. transcendental_over (k',l') h' x0 /\
              finite_extension
               (subfield_generated l'
                (x0 INSERT IMAGE h' (ring_carrier k')),l')
               I) /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d' IN group_carrier(free_abelian_group
                            {w | curve_place (k',l') h' w}) /\
        (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
               {y | y IN ring_carrier l /\ j y IN w} = v
               ==> dest_frag d' w = dest_frag d v) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v
                  ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
             ==> dest_frag d' w = &0) /\
        d' IN curve_principal_divisors (k',l') h'
        ==> d IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `field (l:B ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(?f. f IN curve_lspace (k,l) (h:A->B) d /\ ~(f = ring_0 l)) /\
    (?g. g IN curve_lspace (k,l) (h:A->B) (frag_neg d) /\ ~(g = ring_0 l))`
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN `f:B` STRIP_ASSUME_TAC)
                   (X_CHOOSE_THEN `g:B` STRIP_ASSUME_TAC)) THENL
   [SUBGOAL_THEN `field (l':D ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `field_extension (k',l') (h':C->D)` THEN
      SIMP_TAC[field_extension];
      ALL_TAC] THEN
    UNDISCH_TAC `d' IN curve_principal_divisors (k',l') (h':C->D)` THEN
    REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:D` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `ring_inv l' (x:D) IN curve_lspace (k',l') (h':C->D) d' /\
      ~(ring_inv l' x = ring_0 l') /\
      x IN curve_lspace (k',l') h' (frag_neg d')`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FIELD_INV_EQ_0; curve_lspace; IN_ELIM_THM; RING_INV;
                   DEST_FRAG_NEG] THEN
      CONJ_TAC THEN X_GEN_TAC `w:D->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                     `x:D`] CURVE_ORD_INV) THEN
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `frag_neg d IN
      group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `d IN group_carrier(free_abelian_group
                            {w | curve_place (k,l) (h:A->B) w})` THEN
      REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM; FRAG_SUPPORT_NEG];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                   `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`]
      CURVE_BASE_CHANGE_CANONICAL_LIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `lp:(B->bool)->(D->bool)` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `frag_extend (\v. frag_of ((lp:(B->bool)->(D->bool)) v)) d = d'`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `j:B->D`;
                           `lp:(B->bool)->(D->bool)`; `d:(B->bool)frag`;
                           `d':(D->bool)frag`]
                               CURVE_BASE_CHANGE_LIFT_DIVISOR_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                           `lp:(B->bool)->(D->bool)`; `d:(B->bool)frag`;
                           `ring_inv l' (x:D)`]
                               CURVE_BASE_CHANGE_LIFT_LSPACE_NONZERO) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                           `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                           `lp:(B->bool)->(D->bool)`;
                           `frag_neg d:(B->bool)frag`; `x:D`]
        CURVE_BASE_CHANGE_LIFT_LSPACE_NONZERO) THEN
      ASM_REWRITE_TAC[FRAG_EXTEND_NEG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `curve_lspace (k,l) (h:A->B) frag_0 = IMAGE h (ring_carrier k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC o check (fun th ->
      is_exists(concl th) && type_of(fst(dest_exists(concl th))) = `:B`)) THEN
    MATCH_MP_TAC CURVE_CONSTANTS_BASE_ALGCLOSED_TRANSCENDENTAL THEN
    EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_mul l f g IN IMAGE (h:A->B) (ring_carrier k)`
  MP_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhs(concl th) = `curve_lspace (k,l) (h:A->B) frag_0`)) THEN
    SUBST1_TAC(FRAG_MODULE
     `frag_0 = frag_add d (frag_neg d):(B->bool)frag`) THEN
    MATCH_MP_TAC CURVE_LSPACE_MUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC)] THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(f:B) IN curve_lspace (k,l) (h:A->B) d` THEN
  UNDISCH_TAC `(g:B) IN curve_lspace (k,l) (h:A->B) (frag_neg d)` THEN
  ASM_REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_NEG] THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `ring_inv l (f:B)` THEN
  ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `v:B->bool`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`]
    CURVE_ORD_INV) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `f:B`;
                 `g:B`] CURVE_ORD_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `c:A`]
    CURVE_ORD_CONST) THEN
  ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Principal divisors descend along a base change                            *)
(* ------------------------------------------------------------------------- *)

let CURVE_BASE_CHANGE_PRINCIPAL_DESCENT = prove
 (`!k l k' l' (h:A->B) (h':C->D) (i:A->C) (j:B->D) d d'.
        field_extension (k,l) h /\ field_extension (k',l') h' /\
        field_extension (k,k') i /\ field_extension (l,l') j /\
        (!c. c IN ring_carrier k ==> j(h c) = h'(i c)) /\
        algebraically_closed_field k /\ ring_char k = 0 /\
        algebraically_closed_field k' /\
        (?x0. transcendental_over (k,l) h x0 /\
              finite_extension
               (subfield_generated l (x0 INSERT IMAGE h (ring_carrier k)),l)
                   I) /\
        (?x0. transcendental_over (k',l') h' x0 /\
              finite_extension
               (subfield_generated l'
                (x0 INSERT IMAGE h' (ring_carrier k')),l')
               I) /\
        curve_over (k,l) h /\ curve_over (k',l') h' /\
        subfield_generated l'
         (IMAGE h' (ring_carrier k') UNION IMAGE j (ring_carrier l)) = l' /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        d' IN group_carrier(free_abelian_group
                            {w | curve_place (k',l') h' w}) /\
        (!w v. curve_place (k',l') h' w /\ curve_place (k,l) h v /\
               {y | y IN ring_carrier l /\ j y IN w} = v
               ==> dest_frag d' w = dest_frag d v) /\
        (!w. curve_place (k',l') h' w /\
             (!v. curve_place (k,l) h v
                  ==> ~({y | y IN ring_carrier l /\ j y IN w} = v))
             ==> dest_frag d' w = &0) /\
        d' IN curve_principal_divisors (k',l') h'
        ==> d IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `k':C ring`; `l':D ring`;
                 `h:A->B`; `h':C->D`; `i:A->C`; `j:B->D`;
                 `d:(B->bool)frag`; `d':(D->bool)frag`]
    CURVE_BASE_CHANGE_PRINCIPAL_DESCENT_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]]);;
