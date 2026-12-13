(* ========================================================================= *)
(* The base change of a subfield of k((t)) along any field extension         *)
(* (k,l): the general forms of the lemmas of FLT/modcurve_basechange         *)
(* div.ml and FLT/modcurve_basechangefix.ml, which are for the               *)
(* rational field.                                                           *)
(*                                                                           *)
(* (1) Elements of l that are linearly independent over k stay independent   *)
(* over k((t)) inside l((t)): the constants are linearly disjoint from the   *)
(* series (LAURENT_CONST_COEFFMAP_INDEPENDENT_GEN).                          *)
(* (2) Every element of the base change l.E of a subfield E of k((t)) is a   *)
(* quotient of two elements of the span of the image of E over the           *)
(* constants (LAURENT_BASE_CHANGE_SPAN_DIV_GEN); finitely many constants     *)
(* are combinations of an independent family, so span elements have          *)
(* representations over a common independent family                          *)
(* (LAURENT_BASE_CHANGE_SPAN_BASIS_REP_GEN); for E over k, an element of     *)
(* k((t)) whose image lies in l.E lies in E                                  *)
(* (LAURENT_BASE_CHANGE_INTER_COEFFMAP).                                     *)
(*                                                                           *)
(* The file needs FLT/modcurve_basechangefix.ml and                          *)
(* FLT/modcurve_basechangediv.ml. The texts are read under                   *)
(* prioritize_num with type_invention_error on; the interface is restored    *)
(* at the end.                                                               *)
(* ========================================================================= *)

let mg_g6_laurent_bc_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/modcurve_basechangefix.ml";;
type_invention_error := false;;
needs "FLT/modcurve_basechangediv.ml";;
type_invention_error := mg_g6_laurent_bc_saved_tie;;

let mg_g6_laurent_bc_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* Section 1. The constants are linearly disjoint from the series.           *)
(* ========================================================================= *)

let LAURENT_CONST_COEFFMAP_INDEPENDENT_GEN = prove
 (`!(k:A ring) (l:B ring) h b
    (u:B->((1->num)->A)#((1->num)->A)->bool).
        field k /\ field l /\ ring_homomorphism (k,l) h /\ FINITE b /\
        ring_independent (k,l) h b /\
        (!x. x IN b ==> u x IN ring_carrier(laurent_field k)) /\
        ring_sum (laurent_field l) b
          (\x. ring_mul (laurent_field l) (laurent_const l x)
                 (laurent_coeffmap (k,l) h (u x))) =
        ring_0(laurent_field l)
        ==> !x. x IN b ==> u x = ring_0(laurent_field k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!x. x IN b
        ==> (x:B) IN ring_carrier l /\
            laurent_const l x IN ring_carrier(laurent_field l) /\
            laurent_coeffmap (k,l) h
              ((u:B->((1->num)->A)#((1->num)->A)->bool) x) IN
            ring_carrier(laurent_field l) /\
            !i. laurent_coeff l i (laurent_coeffmap (k,l) h (u x)) =
                h(laurent_coeff k i (u x))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LAURENT_CONST] THEN MATCH_MP_TAC LAURENT_COEFFMAP THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. x IN b
          ==> laurent_coeff k i
                ((u:B->((1->num)->A)#((1->num)->A)->bool) x) = ring_0 k`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:int` THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `b:B->bool`]
      RING_INDEPENDENT_FINITE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC
     `\x. laurent_coeff k i
            ((u:B->((1->num)->A)#((1->num)->A)->bool) x)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER] THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `laurent_coeff (l:B ring) i` o
      check (is_eq o concl)) THEN
    MP_TAC(ISPECL
     [`l:B ring`; `i:int`;
      `\x. ring_mul (laurent_field l) (laurent_const (l:B ring) x)
             (laurent_coeffmap (k,l) (h:A->B)
               ((u:B->((1->num)->A)#((1->num)->A)->bool) x))`;
      `b:B->bool`] LAURENT_COEFF_SUM_FINITE) THEN
    ASM_SIMP_TAC[RING_MUL; LRF_COEFF_0] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[LAURENT_COEFF_CONST_MUL_FIELD] THEN
    MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o
      CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    ASM_SIMP_TAC[LAURENT_COEFF_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `k:A ring` LAURENT_COEFF_EQ) THEN
  ASM_SIMP_TAC[RING_0; LRF_COEFF_0]);;

(* ========================================================================= *)
(* Section 2. The base change as quotients of span elements.                 *)
(* ========================================================================= *)

(* The subfield generated by the image of k and a multiplicatively closed    *)
(* set tt consists of quotients of elements of the span of tt (the local     *)
(* lemma of FLT/modcurve_basechangediv.ml, with its proof).                  *)
let RING_SPAN_QUOTIENTS_SUBFIELD_GENERATED = prove
 (`!(k:A ring) (L:C ring) (c:A->C) (tt:C->bool) (x:C).
      field L /\ ring_homomorphism(k,L) c /\ tt SUBSET ring_carrier L /\
      ring_1 L IN tt /\
      (!a b. a IN tt /\ b IN tt ==> ring_mul L a b IN tt) /\
      x IN ring_carrier
            (subfield_generated L (IMAGE c (ring_carrier k) UNION tt))
      ==> ?a b. a IN ring_span (k,L) c tt /\ b IN ring_span (k,L) c tt /\
                ~(b = ring_0 L) /\ ring_mul L x b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_1 L IN ring_span (k,L) (c:A->C) tt` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SPAN_INC THEN ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_span (k,L) (c:A->C) tt subring_of L` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[subring_of; RING_SPAN_SUBSET; RING_SPAN_ADD;
                    RING_SPAN_0] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(y:C) IN ring_carrier L` ASSUME_TAC THENL
       [ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
      MP_TAC(ISPECL [`c:A->C`; `k:A ring`; `L:C ring`; `tt:C->bool`;
                     `ring_neg k (ring_1 k):A`; `y:C`] RING_SPAN_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `c:A->C`]
        RING_HOMOMORPHISM_NEG) THEN
      MP_TAC(ISPECL [`k:A ring`; `L:C ring`; `c:A->C`]
        RING_HOMOMORPHISM_1) THEN
      ASM_SIMP_TAC[RING_NEG; RING_1; RING_MUL_LNEG; RING_MUL_LID];
      MATCH_MP_TAC RING_SPAN_MUL_CLOSED_GENERATORS THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[RING_SPAN_INC; RING_MUL; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (c:A->C) (ring_carrier k) UNION tt SUBSET ring_span (k,L) c tt`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNION_SUBSET; RING_SPAN_SUPERSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A->C) a IN ring_carrier L` ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:A->C`; `k:A ring`; `L:C ring`; `tt:C->bool`;
                   `a:A`; `ring_1 L:C`] RING_SPAN_MUL) THEN
    ASM_SIMP_TAC[RING_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:C ring`; `ring_span (k,L) (c:A->C) tt`]
    SUBFIELD_OF_SUBRING_QUOTIENTS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_UNIT] THEN
    ASM_MESON_TAC[RING_SPAN_SUBSET; SUBSET];
    DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    SUBFIELD_GENERATED_MINIMAL)) THEN
  DISCH_THEN(MP_TAC o SPEC `IMAGE (c:A->C) (ring_carrier k) UNION tt`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `y:C` THEN
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`y:C`; `ring_1 L:C`] THEN
    SUBGOAL_THEN `(y:C) IN ring_span (k,L) (c:A->C) tt` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(y:C) IN ring_carrier L` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_DIV_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:C` o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:C`; `v:C`] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:C`; `v:C`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:C) IN ring_carrier L /\ (v:C) IN ring_carrier L`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SPAN_SUBSET; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_LINV;
               RING_MUL_RID]);;

let LAURENT_BASE_CHANGE_SPAN_DIV_GEN = prove
 (`!(k:A ring) (l:B ring) h f0 x.
        field k /\ field l /\ ring_homomorphism (k,l) h /\
        ring_carrier f0 subfield_of laurent_field k /\
        x IN ring_carrier(laurent_base_change (k,l) h f0)
        ==> ?a b. a IN ring_span (l,laurent_field l) (laurent_const l)
                         (IMAGE (laurent_coeffmap (k,l) h)
                                (ring_carrier f0)) /\
                  b IN ring_span (l,laurent_field l) (laurent_const l)
                         (IMAGE (laurent_coeffmap (k,l) h)
                                (ring_carrier f0)) /\
                  ~(b = ring_0(laurent_field l)) /\
                  ring_mul (laurent_field l) x b = a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_carrier f0 subring_of laurent_field (k:A ring)`
  MP_TAC THENL [ASM_MESON_TAC[subfield_of]; ALL_TAC] THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[laurent_base_change]) THEN
  MATCH_MP_TAC RING_SPAN_QUOTIENTS_SUBFIELD_GENERATED THEN
  ASM_SIMP_TAC[LAURENT_FIELD; LAURENT_CONST] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; IMP_CONJ;
              RIGHT_FORALL_IMP_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; SUBSET];
    ASM_SMT_TAC[RING_HOMOMORPHISM_1];
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; SUBSET]]);;

(* ========================================================================= *)
(* Section 3. A common independent family for finitely many span elements.   *)
(* ========================================================================= *)

new_type_abbrev("lbc_la",`:((1->num)->A)#((1->num)->A)->bool`);;
new_type_abbrev("lbc_lb",`:((1->num)->B)#((1->num)->B)->bool`);;

let LAURENT_BASE_CHANGE_SPAN_BASIS_REP_GEN = prove
 (`!(k:A ring) (l:B ring) h f0 s.
        field k /\ field l /\ ring_homomorphism (k,l) h /\
        ring_carrier f0 subfield_of laurent_field k /\
        (!a. a IN ring_carrier k ==> laurent_const k a IN ring_carrier f0) /\
        FINITE s /\
        s SUBSET ring_span (l,laurent_field l) (laurent_const l)
                   (IMAGE (laurent_coeffmap (k,l) h) (ring_carrier f0))
        ==> ?b w. FINITE b /\ ring_independent (k,l) h b /\
                  (!z x. z IN s /\ x IN b ==> w z x IN ring_carrier f0) /\
                  (!z. z IN s
                       ==> z = ring_sum (laurent_field l) b
                                 (\x. ring_mul (laurent_field l)
                                        (laurent_const l x)
                                        (laurent_coeffmap (k,l) h (w z x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ring_carrier f0 subring_of laurent_field (k:A ring)`
  ASSUME_TAC THENL [ASM_MESON_TAC[subfield_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN IMAGE (laurent_coeffmap (k,l) (h:A->B)) (ring_carrier f0)
        ==> y IN ring_carrier(laurent_field l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN s
        ==> ?u c. FINITE u /\
                  u SUBSET IMAGE (laurent_coeffmap (k,l) (h:A->B))
                                 (ring_carrier f0) /\
                  (!y. y IN u ==> (c:lbc_lb->B) y IN ring_carrier l) /\
                  ring_sum (laurent_field l) u
                    (\y. ring_mul (laurent_field l)
                           (laurent_const l (c y)) y) = z`
  (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
   [X_GEN_TAC `z:lbc_lb` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:lbc_lb` o GEN_REWRITE_RULE I [SUBSET]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_SPAN_FINITARY) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:lbc_lb->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(u:lbc_lb->bool) SUBSET ring_carrier(laurent_field l)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC
     `(z:lbc_lb) IN ring_span (l,laurent_field l) (laurent_const l) u` THEN
    ASM_SIMP_TAC[RING_SPAN_FINITE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`uu:lbc_lb->lbc_lb->bool`; `cc:lbc_lb->lbc_lb->B`] THEN
  DISCH_THEN(LABEL_TAC "A") THEN
  ABBREV_TAC
   `tt = {(cc:lbc_lb->lbc_lb->B) z y | z IN s /\
                                       y IN (uu:lbc_lb->lbc_lb->bool) z}` THEN
  SUBGOAL_THEN `FINITE (tt:B->bool) /\ tt SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tt" THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `tt:B->bool`]
    RING_SPAN_INDEPENDENT_SUBSET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE (b:B->bool) /\ b SUBSET ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUBSET_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?lam. !c. c IN tt
              ==> (!x. x IN b ==> (lam:B->B->A) c x IN ring_carrier k) /\
                  ring_sum l b (\x. ring_mul l (h (lam c x)) x) = c`
  (X_CHOOSE_THEN `lam:B->B->A` (LABEL_TAC "co")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:B) IN ring_span (k,l) (h:A->B) b` MP_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SPAN_FINITE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?pp. !y. y IN IMAGE (laurent_coeffmap (k,l) (h:A->B)) (ring_carrier f0)
             ==> (pp:lbc_lb->lbc_la) y IN ring_carrier f0 /\
                 laurent_coeffmap (k,l) h (pp y) = y`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z y x. z IN s /\ y IN (uu:lbc_lb->lbc_lb->bool) z /\ x IN b
            ==> (cc:lbc_lb->lbc_lb->B) z y IN tt /\
                cc z y IN ring_carrier l /\
                (lam:B->B->A) (cc z y) x IN ring_carrier k /\
                y IN IMAGE (laurent_coeffmap (k,l) (h:A->B))
                           (ring_carrier f0) /\
                (pp:lbc_lb->lbc_la) y IN ring_carrier f0 /\
                x IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(cc:lbc_lb->lbc_lb->B) z y IN tt` ASSUME_TAC THENL
     [EXPAND_TAC "tt" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:lbc_lb) IN IMAGE (laurent_coeffmap (k,l) (h:A->B))
                          (ring_carrier f0)`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `b:B->bool` THEN
  EXISTS_TAC
   `\(z:lbc_lb) (x:B).
        ring_sum (laurent_field k) ((uu:lbc_lb->lbc_lb->bool) z)
          (\y. ring_mul (laurent_field k)
                 (laurent_const k ((lam:B->B->A) (cc z y) x))
                 ((pp:lbc_lb->lbc_la) y))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`z:lbc_lb`; `x:B`] THEN STRIP_TAC THEN
    MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:lbc_lb` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:lbc_lb` THEN DISCH_TAC THEN
  USE_THEN "A" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(z:lbc_lb) IN s`))) THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
    check (fun th -> is_eq(concl th) && rand(concl th) = `z:lbc_lb`)) THEN
  SUBGOAL_THEN
   `(!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l) /\
    (!c. c IN ring_carrier l
         ==> laurent_const (l:B ring) c IN ring_carrier(laurent_field l)) /\
    (!a. a IN ring_carrier k
         ==> laurent_const (k:A ring) a IN ring_carrier(laurent_field k)) /\
    (!v. v IN ring_carrier(laurent_field k)
         ==> laurent_coeffmap (k,l) (h:A->B) v IN
             ring_carrier(laurent_field l)) /\
    (!v:lbc_la. v IN ring_carrier f0 ==> v IN ring_carrier(laurent_field k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_SMT_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_SMT_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_SMT_TAC[];
      GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_SMT_TAC[];
      UNDISCH_TAC `ring_carrier f0 subring_of laurent_field (k:A ring)` THEN
      SIMP_TAC[subring_of; SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN (uu:lbc_lb->lbc_lb->bool) z
         ==> (cc:lbc_lb->lbc_lb->B) z y IN tt /\
             y IN ring_carrier(laurent_field l) /\
             (pp:lbc_lb->lbc_la) y IN ring_carrier(laurent_field k) /\
             laurent_coeffmap (k,l) (h:A->B) (pp y) = y) /\
    (!x:B. x IN b
           ==> x IN ring_carrier l /\
               laurent_const l x IN ring_carrier(laurent_field l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `y:lbc_lb` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(y:lbc_lb) IN IMAGE (laurent_coeffmap (k,l) (h:A->B))
                            (ring_carrier f0)`
      ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN EXPAND_TAC "tt" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y x. y IN (uu:lbc_lb->lbc_lb->bool) z /\ x IN b
          ==> (lam:B->B->A) ((cc:lbc_lb->lbc_lb->B) z y) x IN
              ring_carrier k /\
              (h:A->B) (lam (cc z y) x) IN ring_carrier l /\
              laurent_const l (h (lam (cc z y) x)) IN
              ring_carrier(laurent_field l) /\
              laurent_const k (lam (cc z y) x) IN
              ring_carrier(laurent_field k)`
  (LABEL_TAC "ml") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(lam:B->B->A) ((cc:lbc_lb->lbc_lb->B) z y) x IN ring_carrier k`
    ASSUME_TAC THENL
     [USE_THEN "co" (MP_TAC o SPEC `(cc:lbc_lb->lbc_lb->B) z y`) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `ring_sum (laurent_field l) ((uu:lbc_lb->lbc_lb->bool) z)
      (\y. ring_sum (laurent_field l) b
             (\x. ring_mul (laurent_field l) (laurent_const l x)
                    (ring_mul (laurent_field l)
                       (laurent_const l
                         ((h:A->B) ((lam:B->B->A) (cc z y) x))) y)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:lbc_lb` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(cc:lbc_lb->lbc_lb->B) z y IN tt` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "co" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th
      (ASSUME `(cc:lbc_lb->lbc_lb->B) z y IN tt`)))) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [SYM th]) THEN
    MP_TAC(ISPECL
     [`\x:B. ring_mul l ((h:A->B) ((lam:B->B->A)
                ((cc:lbc_lb->lbc_lb->B) z y) x)) x`;
      `b:B->bool`]
     (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
       `ring_homomorphism (l,laurent_field l)
          (laurent_const (l:B ring))`))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`laurent_field (l:B ring)`;
      `laurent_const (l:B ring) o
       (\x:B. ring_mul l ((h:A->B) ((lam:B->B->A)
                 ((cc:lbc_lb->lbc_lb->B) z y) x)) x)`;
      `y:lbc_lb`; `b:B->bool`] RING_SUM_RMUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[o_THM; RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN
    MP_TAC(ISPECL [`l:B ring`; `laurent_field (l:B ring)`;
                   `laurent_const (l:B ring)`] RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(h:A->B) ((lam:B->B->A) ((cc:lbc_lb->lbc_lb->B) z y) x)`;
      `x:B`]) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(RING_RULE
     `!r a b c:A.
        ring_mul r (ring_mul r a b) c = ring_mul r b (ring_mul r a c)`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`laurent_field (l:B ring)`;
    `\(y:lbc_lb) (x:B).
        ring_mul (laurent_field l) (laurent_const l x)
          (ring_mul (laurent_field l)
             (laurent_const l ((h:A->B) ((lam:B->B->A)
                ((cc:lbc_lb->lbc_lb->B) z y) x))) y)`;
    `(uu:lbc_lb->lbc_lb->bool) z`; `b:B->bool`] RING_SUM_SWAP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`laurent_field (l:B ring)`;
    `\y:lbc_lb. ring_mul (laurent_field l)
                  (laurent_const l ((h:A->B) ((lam:B->B->A)
                     ((cc:lbc_lb->lbc_lb->B) z y) x))) y`;
    `laurent_const (l:B ring) x`; `(uu:lbc_lb->lbc_lb->bool) z`]
    RING_SUM_LMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\y:lbc_lb. ring_mul (laurent_field k)
                  (laurent_const k ((lam:B->B->A)
                     ((cc:lbc_lb->lbc_lb->B) z y) x))
                  ((pp:lbc_lb->lbc_la) y)`;
    `(uu:lbc_lb->lbc_lb->bool) z`]
   (MATCH_MP RING_HOMOMORPHISM_SUM (ASSUME
     `ring_homomorphism (laurent_field k,laurent_field l)
        (laurent_coeffmap (k,l) (h:A->B))`))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `y:lbc_lb` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (l:B ring)`;
                 `laurent_coeffmap (k,l) (h:A->B)`]
    RING_HOMOMORPHISM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`laurent_const k ((lam:B->B->A) ((cc:lbc_lb->lbc_lb->B) z y) x)`;
    `(pp:lbc_lb->lbc_la) y`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC LAURENT_COEFFMAP_CONST THEN
  REMOVE_THEN "ml" (MP_TAC o SPECL [`y:lbc_lb`; `x:B`]) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Section 4. The descent: k((t)) meets the base change l.E in E.            *)
(* ========================================================================= *)

let LAURENT_BASE_CHANGE_INTER_COEFFMAP = prove
 (`!(k:A ring) (l:B ring) h f0 z.
        field k /\ field l /\ ring_homomorphism (k,l) h /\
        ring_carrier f0 subfield_of laurent_field k /\
        (!a. a IN ring_carrier k ==> laurent_const k a IN ring_carrier f0) /\
        z IN ring_carrier(laurent_field k)
        ==> (laurent_coeffmap (k,l) h z IN
             ring_carrier(laurent_base_change (k,l) h f0) <=>
             z IN ring_carrier f0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
    RING_HOMOMORPHISM_LAURENT_COEFFMAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `l:B ring` LAURENT_CONST) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `k:A ring` LRF_BASICS) THEN
  MP_TAC(ISPEC `l:B ring` LRF_BASICS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!v:lbc_la. v IN ring_carrier f0 ==> v IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v. v IN ring_carrier(laurent_field k)
         ==> laurent_coeffmap (k,l) (h:A->B) v IN
             ring_carrier(laurent_field l)) /\
    (!c. c IN ring_carrier l
         ==> laurent_const (l:B ring) c IN ring_carrier(laurent_field l))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN REWRITE_TAC[laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[IN_UNION] THEN DISJ2_TAC THEN
    MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f0:lbc_la ring`;
                 `laurent_coeffmap (k,l) (h:A->B) z`]
    LAURENT_BASE_CHANGE_SPAN_DIV_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `sp = ring_span (l,laurent_field l) (laurent_const l)
           (IMAGE (laurent_coeffmap (k,l) (h:A->B)) (ring_carrier f0))` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:lbc_lb` (X_CHOOSE_THEN `b:lbc_lb`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(a:lbc_lb) IN ring_carrier(laurent_field l) /\
    b IN ring_carrier(laurent_field l)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`laurent_const (l:B ring)`; `l:B ring`; `laurent_field (l:B ring)`;
      `IMAGE (laurent_coeffmap (k,l) (h:A->B)) (ring_carrier f0)`]
     RING_SPAN_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `f0:lbc_la ring`;
                 `{a:lbc_lb,b}`] LAURENT_BASE_CHANGE_SPAN_BASIS_REP_GEN) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; INSERT_SUBSET;
                  EMPTY_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:B->bool`
   (X_CHOOSE_THEN `w:lbc_lb->B->lbc_la`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "wf") (LABEL_TAC "rep")))))) THEN
  REMOVE_THEN "rep" (fun th ->
    ASSUME_TAC(SYM(MATCH_MP th (SET_RULE `(a:lbc_lb) IN {a,b}`))) THEN
    ASSUME_TAC(SYM(MATCH_MP th (SET_RULE `(b:lbc_lb) IN {a,b}`)))) THEN
  SUBGOAL_THEN
   `!x:B. x IN bs
          ==> x IN ring_carrier l /\
              (w:lbc_lb->B->lbc_la) a x IN ring_carrier f0 /\
              w b x IN ring_carrier f0`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "wf" (fun th ->
      MP_TAC(SPECL [`a:lbc_lb`; `x:B`] th) THEN
      MP_TAC(SPECL [`b:lbc_lb`; `x:B`] th)) THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:B` o REWRITE_RULE[SUBSET] o
      MATCH_MP RING_INDEPENDENT_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN bs
          ==> laurent_const l x IN ring_carrier(laurent_field l) /\
              (w:lbc_lb->B->lbc_la) a x IN ring_carrier(laurent_field k) /\
              w b x IN ring_carrier(laurent_field k) /\
              laurent_coeffmap (k,l) (h:A->B) (w a x) IN
              ring_carrier(laurent_field l) /\
              laurent_coeffmap (k,l) h (w b x) IN
              ring_carrier(laurent_field l)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `bs:B->bool`;
    `\x:B. ring_sub (laurent_field k)
             (ring_mul (laurent_field k) z ((w:lbc_lb->B->lbc_la) b x))
             (w a x)`] LAURENT_CONST_COEFFMAP_INDEPENDENT_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ring_sum (laurent_field l) bs
        (\x:B. ring_sub (laurent_field l)
                 (ring_mul (laurent_field l)
                    (laurent_coeffmap (k,l) (h:A->B) z)
                    (ring_mul (laurent_field l) (laurent_const l x)
                       (laurent_coeffmap (k,l) h
                          ((w:lbc_lb->B->lbc_la) b x))))
                 (ring_mul (laurent_field l) (laurent_const l x)
                    (laurent_coeffmap (k,l) h (w a x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (l:B ring)`;
                     `laurent_coeffmap (k,l) (h:A->B)`]
        RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (l:B ring)`;
                     `laurent_coeffmap (k,l) (h:A->B)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      MATCH_MP_TAC(RING_RULE
       `!r c z b a:A.
          ring_mul r c (ring_sub r (ring_mul r z b) a) =
          ring_sub r (ring_mul r z (ring_mul r c b)) (ring_mul r c a)`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`laurent_field (l:B ring)`;
      `\x:B. ring_mul (laurent_field l)
               (laurent_coeffmap (k,l) (h:A->B) z)
               (ring_mul (laurent_field l) (laurent_const l x)
                  (laurent_coeffmap (k,l) h
                     ((w:lbc_lb->B->lbc_la) b x)))`;
      `\x:B. ring_mul (laurent_field l) (laurent_const l x)
               (laurent_coeffmap (k,l) (h:A->B)
                  ((w:lbc_lb->B->lbc_la) a x))`;
      `bs:B->bool`] RING_SUM_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`laurent_field (l:B ring)`;
      `\x:B. ring_mul (laurent_field l) (laurent_const l x)
               (laurent_coeffmap (k,l) (h:A->B)
                  ((w:lbc_lb->B->lbc_la) b x))`;
      `laurent_coeffmap (k,l) (h:A->B) z`; `bs:B->bool`] RING_SUM_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RING_SUB_REFL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "zd") THEN
  SUBGOAL_THEN
   `?x:B. x IN bs /\
          ~((w:lbc_lb->B->lbc_la) b x = ring_0(laurent_field k))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC
     `?x:B. x IN bs /\
            ~((w:lbc_lb->B->lbc_la) b x = ring_0(laurent_field k))` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o
      REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`]) THEN
    DISCH_TAC THEN
    UNDISCH_TAC `~(b:lbc_lb = ring_0(laurent_field l))` THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rand(concl th) = `b:lbc_lb`)) THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`laurent_field (k:A ring)`; `laurent_field (l:B ring)`;
                   `laurent_coeffmap (k,l) (h:A->B)`]
      RING_HOMOMORPHISM_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z = ring_mul (laurent_field k) ((w:lbc_lb->B->lbc_la) a x)
          (ring_inv (laurent_field k) (w b x))`
  SUBST1_TAC THENL
   [REMOVE_THEN "zd" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `!r z b a ib:A.
        ring_mul r z b = a /\ ring_mul r b ib = ring_1 r
        ==> z = ring_mul r a ib`)) THEN
    EXISTS_TAC `(w:lbc_lb->B->lbc_la) b x` THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    MATCH_MP_TAC IN_SUBFIELD_MUL THEN ASM_SIMP_TAC[IN_SUBFIELD_INV]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_g6_laurent_bc_saved_interface;;
type_invention_error := mg_g6_laurent_bc_saved_tie;;
