(* ========================================================================= *)
(* Annuli attached to component charts. For an annulus (dom,t,q) of a        *)
(* function field l over a valued field (k,v) and a component chart (fb,s)   *)
(* (w,r) (cdom,nodes,pm) of l, the annulus is attached at a node x when t is *)
(* integral with residue a uniformizer at x and every function of order 0 on *)
(* dom is, up to the power of t given by its order at x, a unit at every     *)
(* place of dom.                                                             *)
(*                                                                           *)
(* Properties: the absolute value of the parameter at a place of an attached *)
(* annulus is < 1; attachment passes to a smaller annulus with the same      *)
(* parameter; for an annulus attached at both ends (parameters t and t' with *)
(* t' * t = q), the orders of a function on dom add up to the orders of its  *)
(* residues at the two nodes and the weighted sum of the logarithms of mu(t) *)
(* is log mu c + a' log mu q.                                                *)
(* Hence mu c * mu q zpow a' <= 1 and mu q zpow a <= mu c, and equality      *)
(* mu c = mu q zpow a forces order 0 on dom and a' = --a.                    *)
(* Two attached constants give opposite orders at the two nodes; and         *)
(* a + a' >= 0 with mu(f) <= 1 on dom, < 1 if mu c < 1 or a + a' > 0.        *)
(*                                                                           *)
(* Definition and theorems:                                                  *)
(*   curve_annulus_attached                                                  *)
(*   CURVE_ANNULUS_ATTACHED_ABV_EVAL_LT_ONE                                  *)
(*   CURVE_ANNULUS_ATTACHED_RESTRICT_DOM                                     *)
(*   CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV                                  *)
(*   CURVE_ANNULUS_ATTACHED_ABV_MUL_MODULUS_ZPOW_LE_ONE                      *)
(*   CURVE_ANNULUS_ATTACHED_MODULUS_ZPOW_LE_ABV                              *)
(*   CURVE_ANNULUS_ATTACHED_ORD_RESIDUE_EQ_NEG                               *)
(*   CURVE_ANNULUS_ATTACHED_ORD_RESIDUE_NEG_AND_ABV                          *)
(*   CURVE_ANNULUS_BAND                                                      *)
(*   CURVE_ANNULUS_PARAM_SUB_ZPOW_FACTS                                      *)
(*   CURVE_ANNULUS_ORD_MUL_PRODUCT_PARAM_SUB                                 *)
(*   CURVE_ANNULUS_ATTACHED_ORD_ADD_NONNEG_ABV_LE_ONE                        *)
(*   RING_PRODUCT_ZPOW_CONST_BASE                                            *)
(*   RING_PRODUCT_ZPOW_SPLIT_BASE                                            *)
(*   VALUATION_SUBRING_ZPOW_NONNEG                                           *)
(*   VALUATION_SUBRING_PRODUCT_ZPOW_NONNEG                                   *)
(*   RING_PRODUCT_ZPOW_SUB_SPLIT                                             *)
(*   VALUATION_SUBRING_MAXIMAL_MUL                                           *)
(*   VALUATION_SUBRING_ZPOW_PRODUCT_MAXIMAL                                  *)
(*   UNIT_GROUP_ZPOW_INV_NEG                                                 *)
(*   VALUATION_SUBRING_ZPOW_MAXIMAL                                          *)
(*   RING_PRODUCT_ZPOW_NONZERO                                               *)
(*   VALUATION_SUBRING_ZPOW_PRODUCT_SUB_RATIO                                *)
(*   ISUM_INDICATOR_GAP                                                      *)
(*   CURVE_ANNULUS_EVAL_PRODUCT_PARAM_SUB                                    *)
(*   CURVE_ANNULUS_EVAL_SUB_CONST                                            *)
(*   CURVE_ANNULUS_EVAL_MUL_PRODUCT_PARAM_SUB                                *)
(*   RING_PRODUCT_ZPOW_SUB_NONZERO                                           *)
(*   CURVE_ANNULUS_CIRCLE_GENERIC_PLACE                                      *)
(*   CURVE_ANNULUS_UNIT_SUB_MAXIMAL                                          *)
(*   CURVE_ANNULUS_CIRCLE_RESIDUE_EQ                                         *)
(*   CURVE_ANNULUS_CIRCLE_VALUATION_SUBRING                                  *)
(*   CURVE_ANNULUS_SUM_ORD_EQ_ORD_ADD_ORD                                    *)
(*   COMPONENT_CHART_EXISTS_DOM_EVAL_UNITS                                   *)
(*   COMPONENT_CHART_ABV_EVAL_SUB_EQ                                         *)
(*   CURVE_ANNULUS_ATTACHED_PARAM_RATIO_RESIDUE                              *)
(*   COMPONENT_CHART_COMAP_FIBRE_PARAM_LAWS                                  *)
(*   COMPONENT_CHART_SEMILINEAR_COMAP_EXISTS                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 69 theorems of this file are kept.  *)

needs "Multivariate/transcendentals.ml";;
needs "FLT/curveannulus.ml";;
needs "FLT/curveresiduedisc.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Library/fieldtheory_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The attachment of an annulus to a component chart                         *)
(* ------------------------------------------------------------------------- *)

(* An annulus An attached to a component chart C at the node x: x in the     *)
(* nodes of C; the parameter t in the integers w of C with residue of order  *)
(* 1 at x; for every f in w with nonzero residue and order 0 at every place  *)
(* of dom, the function times t^(-m), m the order of the residue of f at x,  *)
(* evaluates to a unit of v at every place of dom (the integer power in the  *)
(* unit group of k).                                                         *)
let curve_annulus_attached = new_definition
 `curve_annulus_attached (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                         (dom:(B->bool)->bool,t:B,q:A)
                         (fb:C ring,s:A->C) (w:B->bool,r:B->C)
                         (cdom:(B->bool)->bool,nodes:(C->bool)->bool,
                          pm:(B->bool)->(C->bool)) (x:C->bool) <=>
  x IN nodes /\ t IN w /\ curve_ord fb x (r t) = &1 /\
  (!f. f IN w /\ ~(r f = ring_0 fb) /\
       (!P. P IN dom ==> curve_ord l P f = &0)
       ==> !P. P IN dom
               ==> let u = ring_mul k (curve_eval (k,l) h P f)
                             (group_zpow (unit_group k)
                               (curve_eval (k,l) h P t)
                               (--(curve_ord fb x (r f)))) in
                   u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v)`;;

(* ------------------------------------------------------------------------- *)
(* The parameter at the places of an attached annulus                        *)
(* ------------------------------------------------------------------------- *)

let CURVE_ANNULUS_ATTACHED_ABV_EVAL_LT_ONE = prove
 (`!k l (h:A->B) v (mu:A->real) dom t q (fb:C ring) (s:A->C) w (r:B->C)
    cdom nodes pm x f.
     field_extension (k,l) h /\ valuation_subring k v /\
     absolute_value k mu /\
     (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     curve_annulus (k,l) h v (dom,t,q) /\
     curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                            (cdom,nodes,pm) x /\
     f IN w /\ ~(r f = ring_0 fb) /\ &0 < curve_ord fb x (r f) /\
     (!Q. Q IN dom ==> curve_ord l Q f = &0)
     ==> !Q. Q IN dom
             ==> mu (curve_eval (k,l) h Q f) < &1 /\
                 mu (curve_eval (k,l) h Q f) =
                 mu (curve_eval (k,l) h Q t) zpow curve_ord fb x (r f)`,
  let fr = prove
   (`!(a:real) b. &0 <= a /\ a <= &1 /\ b <= &1 /\ a * b = &1 ==> a = &1`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:real`; `b:real`; `&1:real`] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID] THEN
    REPEAT(POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 (k:A ring) = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier k
          ==> &0 <= (mu:A->real) y /\ (mu y = &0 <=> y = ring_0 k)`
  ASSUME_TAC THENL [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
  SUBGOAL_THEN `v subring_of (k:A ring) /\ !x:A. x IN v ==> x IN
      ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!a:A. a IN v ==> (mu:A->real) a <= &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?n. curve_ord (fb:C ring) x ((r:B->C) f) = &n /\ ~(n = 0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `curve_ord (fb:C ring) x ((r:B->C) f)` INT_OF_NUM_EXISTS) THEN
    ASM_SIMP_TAC[INT_LT_IMP_LE] THEN STRIP_TAC THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `&0 < curve_ord (fb:C ring) x ((r:B->C) f)` THEN
    ASM_REWRITE_TAC[INT_LT_REFL];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1 o funpow 4 CONJUNCT2 o
              GEN_REWRITE_RULE I [curve_annulus]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  UNDISCH_TAC
   `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q) (fb:C ring,s:A->C)
                           (w,r) (cdom,nodes,pm) x` THEN
  REWRITE_TAC[curve_annulus_attached] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; GROUP_ZPOW_POW; UNIT_GROUP_POW;
                  UNIT_GROUP] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_ZPOW_POW] THEN
  MAP_EVERY ABBREV_TAC
   [`et = curve_eval (k,l) (h:A->B) Q t`;
    `ef = curve_eval (k,l) (h:A->B) Q f`] THEN
  SUBGOAL_THEN `(et:A) IN ring_carrier k /\ (ef:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["et"; "ef"] THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mu:A->real) et < &1 /\ &0 <= mu et` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `et:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(mu:A->real) et <= &1 /\ ~(mu (ring_inv k et) <= &1) /\
      &0 <= mu et /\ ~(mu et = &0)` MP_TAC THENL
     [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(mu:A->real) et = &1` THEN
    ASM_REWRITE_TAC[REAL_INV_1; REAL_LE_REFL] THEN
    UNDISCH_TAC `~((mu:A->real) et = &1)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `u = ring_mul k (ef:A) (ring_inv k (ring_pow k et n))` THEN
  SUBGOAL_THEN `(mu:A->real) u = &1` MP_TAC THENL
   [MATCH_MP_TAC fr THEN EXISTS_TAC `(mu:A->real) (ring_inv k u)` THEN
    SUBGOAL_THEN `(mu:A->real) u * mu (ring_inv k u) = &1` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `u:A`; `ring_inv k (u:A)`]
        ABSOLUTE_VALUE_MUL) THEN
      ASM_SIMP_TAC[FIELD_MUL_RINV; ABSOLUTE_VALUE_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "u" THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_POW;
               RING_INV; RING_POW] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(mu:A->real) ef = mu et pow n` SUBST1_TAC THENL
   [SUBGOAL_THEN `~((mu:A->real) et pow n = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_EQ_0]; ALL_TAC] THEN
    UNDISCH_TAC `(mu:A->real) ef * inv (mu et pow n) = &1` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_POW_1_LT]);;

(* ------------------------------------------------------------------------- *)
(* Restriction of an attachment to a smaller annulus                         *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_UNIT_MUL = prove
 (`!k (v:A->bool) a b.
     valuation_subring k v /\
     a IN v /\ ~(a = ring_0 k) /\ ring_inv k a IN v /\
     b IN v /\ ~(b = ring_0 k) /\ ring_inv k b IN v
     ==> ring_mul k a b IN v /\ ~(ring_mul k a b = ring_0 k) /\
         ring_inv k (ring_mul k a b) IN v`,
  REWRITE_TAC[valuation_subring] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; FIELD_MUL_EQ_0; RING_INV_MUL]);;

let REGULAR_PROLONGATION_ZPOW = prove
 (`!k l (h:A->B) v (fb:C ring) s w (r:B->C) y n.
     regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
     y IN w /\ ~(r y = ring_0 fb)
     ==> group_zpow (unit_group l) y n IN w /\
         r (group_zpow (unit_group l) y n) =
         group_zpow (unit_group fb) (r y) n`,
  let finv = prove
   (`!k a b:C. field k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
               ring_mul k a b = ring_1 k ==> b = ring_inv k a`,
    FIELD_TAC) in
  let frinv = prove
   (`!k a:B. field k /\ a IN ring_carrier k /\ ~(a = ring_0 k)
             ==> ring_mul k a (ring_inv k a) = ring_1 k`,
    FIELD_TAC) in
  REWRITE_TAC[regular_prolongation] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field l /\ (w:B->bool) subring_of l` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `~((y:B) = ring_0 l) /\ ring_inv l y IN w`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l /\ ring_inv l y IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN w ==> (r:B->C) z IN ring_carrier fb`
  ASSUME_TAC THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
               RING_POW_SUBRING_GENERATED] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(r:B->C) (ring_inv l y) = ring_inv fb (r y)` ASSUME_TAC THENL
   [MATCH_MP_TAC finv THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:B`; `ring_inv l (y:B)`]) THEN
    ASM_SIMP_TAC[frinv] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:int` INT_IMAGE) THEN
  ASM_SIMP_TAC[UNIT_GROUP_ZPOW_POW; RING_INV_POW; IN_SUBRING_POW]);;

let CURVE_ANNULUS_PARAM_SUB_EVAL = prove
 (`!k l (h:A->B) v dom t q R.
     field_extension (k,l) h /\ curve_annulus (k,l) h v (dom,t,q) /\
     R IN dom
     ==> ring_sub l t (h (curve_eval (k,l) h R t)) IN ring_carrier l /\
         ~(ring_sub l t (h (curve_eval (k,l) h R t)) = ring_0 l) /\
         curve_ord l R (ring_sub l t (h (curve_eval (k,l) h R t))) = &1 /\
         !P. P IN dom /\ ~(P = R)
             ==> curve_eval (k,l) h P
                   (ring_sub l t (h (curve_eval (k,l) h R t))) =
                 ring_sub k (curve_eval (k,l) h P t)
                            (curve_eval (k,l) h R t) /\
                 curve_ord l P
                   (ring_sub l t (h (curve_eval (k,l) h R t))) = &0`,
  let curve_annulus_eval_param_inj = prove
   (`!k l (h:A->B) v dom t q P R.
       curve_annulus (k,l) h v (dom,t,q) /\ P IN dom /\ R IN dom /\
       curve_eval (k,l) h P t = curve_eval (k,l) h R t
       ==> P = R`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
    FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o funpow 4 CONJUNCT2 o
      GEN_REWRITE_RULE I [curve_annulus]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
      FIRST_ASSUM(MP_TAC o SPEC `curve_eval (k,l) (h:A->B) P t` o
      CONJUNCT1 o funpow 5 CONJUNCT2 o GEN_REWRITE_RULE I [curve_annulus]) THEN
      REWRITE_TAC(CONJUNCTS th)) THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`P:B->bool`; `R:B->bool`] o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B) /\ field k /\ field l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `!a. a IN ring_carrier k ==> (h:A->B) a IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `R:B->bool` o CONJUNCT1 o funpow 6 CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_annulus]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:B) IN ring_carrier l` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [curve_annulus]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) R t` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l t ((h:A->B) c) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_sub l t ((h:A->B) c) = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `curve_ord l R (ring_sub l t ((h:A->B) c)) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o
    GEN_REWRITE_RULE I [curve_annulus]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o funpow 4 CONJUNCT2 o
    GEN_REWRITE_RULE I [curve_annulus]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) (ring_neg k c) IN P /\ P subring_of l`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `curve_place (k,l) (h:A->B) P` THEN
    REWRITE_TAC[curve_place; valuation_subring] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l t ((h:A->B) c) = ring_add l t (h (ring_neg k c))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[ring_sub; MATCH_MP RING_HOMOMORPHISM_NEG th]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_add l t ((h:A->B) (ring_neg k c)) IN P` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) h P (ring_add l t ((h:A->B) (ring_neg k c))) =
                ring_sub k (curve_eval (k,l) h P t) c`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_CONST; RING_NEG; ring_sub];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(ring_sub k (curve_eval (k,l) (h:A->B) P t) c = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB_EQ_0; CURVE_EVAL_IN_CARRIER] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(P:B->bool = R)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC curve_annulus_eval_param_inj THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                          `dom:(B->bool)->bool`; `t:B`; `q:A`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_add l t ((h:A->B) (ring_neg k c)) = ring_0 l)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_add l t ((h:A->B) (ring_neg k c))`] CURVE_EVAL_EQ_0)
                     THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                 `ring_add l t ((h:A->B) (ring_neg k c))`]
                     CURVE_PLACE_MEM_ORD) THEN
  ASM_SIMP_TAC[RING_ADD; RING_NEG] THEN INT_ARITH_TAC);;

let REGULAR_PROLONGATION_PARAM_SUB_CONST = prove
 (`!k l (h:A->B) v (fb:C ring) s w (r:B->C) x t c.
     field_extension (k,l) h /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     t IN w /\ curve_ord fb x (r t) = &1 /\ c IN ring_carrier k /\
     c IN v /\ ~(ring_inv k c IN v)
     ==> ring_sub l t (h c) IN w /\ r (ring_sub l t (h c)) = r t /\
         ~(r t = ring_0 fb)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B) /\ field k /\ field l`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) c IN w /\ (r:B->C) t IN ring_carrier fb`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `~((r:B->C) t = ring_0 fb)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb x ((r:B->C) t) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv l ((h:A->B) c) = h (ring_inv k c)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `(r:B->C) ((h:A->B) c) = ring_0 fb` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  REWRITE_TAC[ring_sub] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD o
    check (fun th -> rand(concl th) = `r:B->C`)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_NEG o
    check (fun th -> rand(concl th) = `r:B->C`)) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ring_neg l ((h:A->B) c) IN w` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_SUBRING_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG_0; RING_ADD_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Annuli attached at both ends: orders and logarithms                       *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_LOG_ZPOW = prove
 (`!k (mu:A->real) e n.
     field k /\ absolute_value k mu /\ e IN ring_carrier k /\
     ~(e = ring_0 k)
     ==> log(mu(group_zpow (unit_group k) e n)) = real_of_int n * log(mu e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (mu:A->real) e` ASSUME_TAC THENL
   [ASM_SMT_TAC[absolute_value; REAL_LT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field]; ALL_TAC] THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)
    (SPEC `n:int` INT_IMAGE) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; UNIT_GROUP_POW; UNIT_GROUP; int_of_num_th;
              int_neg_th] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_INV; RING_POW; LOG_POW;
               LOG_INV; REAL_POW_LT; REAL_MUL_LNEG]);;

let ABSOLUTE_VALUE_LOG_UNIT = prove
 (`!k (v:A->bool) (mu:A->real) u.
     field k /\ absolute_value k mu /\ v subring_of k /\
     (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v
     ==> log(mu u) = &0`,
  let fr = prove
   (`!a:real. &0 < a /\ inv a <= &1 ==> &1 <= a`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`a:real`; `inv(a:real)`; `&1:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                 REAL_MUL_RID]) in
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (mu:A->real) u` ASSUME_TAC THENL
   [ASM_SMT_TAC[absolute_value; REAL_LT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(mu:A->real) u <= &1 /\ inv(mu u) <= &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `u:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_MESON_TAC[RING_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mu:A->real) u = &1` (fun th -> REWRITE_TAC[th; LOG_1]) THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) <= &1 /\ &1 <= a ==> a = &1`) THEN
  ASM_SIMP_TAC[fr]);;

let FIELD_EXTENSION_ZPOW = prove
 (`!k l (h:A->B) (e:A) (n:int).
     field_extension (k,l) h /\ e IN ring_carrier k /\ ~(e = ring_0 k)
     ==> h(group_zpow (unit_group k) e n) =
         group_zpow (unit_group l) (h e) n`,
  REWRITE_TAC[field_extension; ring_monomorphism] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`unit_group k:A group`; `unit_group l:B group`; `h:A->B`]
    GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]);;

let UNIT_GROUP_ZPOW_MUL_CANCEL = prove
 (`!l (x:B) u c f (n:int).
     field l /\ x IN ring_carrier l /\ ~(x = ring_0 l) /\
     u IN ring_carrier l /\ c IN ring_carrier l /\ ~(c = ring_0 l) /\
     f IN ring_carrier l
     ==> ring_mul l
           (ring_inv l (ring_mul l c (group_zpow (unit_group l) x n)))
           (ring_mul l f (group_zpow (unit_group l) (ring_mul l x u) n)) =
         ring_mul l (ring_mul l (ring_inv l c) f)
           (group_zpow (unit_group l) u n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[UNIT_GROUP_ZPOW_MUL] THEN
  MP_TAC(ISPECL [`l:B ring`; `x:B`; `n:int`] UNIT_GROUP_ZPOW_FIELD) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:B ring`; `u:B`; `n:int`] UNIT_GROUP_ZPOW_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`group_zpow (unit_group l) (u:B) n`,`b:B`) THEN
  SPEC_TAC(`group_zpow (unit_group l) (x:B) n`,`a:B`) THEN
  REPEAT STRIP_TAC THEN FIELD_TAC);;

let FIELD_EXTENSION_SUB_FACTOR =
  let fid = prove
   (`!l t z:B. field l /\ t IN ring_carrier l /\ z IN ring_carrier l /\
        ~(z = ring_0 l)
        ==> ring_sub l t z =
            ring_mul l (ring_neg l z)
              (ring_sub l (ring_1 l) (ring_mul l t (ring_inv l z)))`,
    FIELD_TAC) in
  prove
 (`!k l (h:A->B) (e:A) (t:B).
     field_extension (k,l) h /\ e IN ring_carrier k /\ ~(e = ring_0 k) /\
     t IN ring_carrier l
     ==> ring_sub l t (h e) =
         ring_mul l (h(ring_neg k e))
           (ring_sub l (ring_1 l) (ring_mul l t (h(ring_inv k e))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:A`]
    RING_MONOMORPHISM_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_monomorphism(k,l) (h:A->B)` THEN
    SIMP_TAC[ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) e IN ring_carrier l` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
    THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `e:A` (MATCH_MP RING_HOMOMORPHISM_INV
    (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
  MP_TAC(SPEC `e:A` (MATCH_MP RING_HOMOMORPHISM_NEG
    (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC fid THEN ASM_REWRITE_TAC[]);;

let REGULAR_PROLONGATION_NONZERO = prove
 (`!k l (h:A->B) v (fb:C ring) s w (r:B->C) f.
     regular_prolongation (k,l) h v (fb,s) (w,r) /\ f IN w /\
     ~(r f = ring_0 fb)
     ==> f IN ring_carrier l /\ ~(f = ring_0 l)`,
  REWRITE_TAC[regular_prolongation] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  DISCH_TAC THEN UNDISCH_TAC `~((r:B->C) f = ring_0 fb)` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  ASM_REWRITE_TAC[SUBRING_GENERATED]);;

(* Form: the second annulus is given by its parameter t' with t' IN
   ring_carrier l and ring_mul l t' t = h q; that (dom,t',q) is an annulus is
   derived in the proof (local lemma fl2, the inversion of an annulus
   parameter). Rank-one form: the absolute value mu with a IN v <=> mu a <=
   &1; a finite set Y SUBSET dom with order 0 off Y; the product of the
   valuations is stated through log mu as a sum. *)
let CURVE_ANNULUS_SUM_ORD_EQ_ORD_ADD_ORD = prove
 (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C) x
    (fb':D ring) (s':A->D) w' (r':B->D) x'.
   field_extension (k,l) h /\ valuation_subring k v /\ absolute_value k mu /\
     (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     curve_annulus (k,l) h v (dom,t,q) /\ t' IN ring_carrier l /\
     ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
     regular_prolongation (k,l) h v (fb,s) (w,r) /\
     curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
     t IN w /\ curve_ord fb x (r t) = &1 /\
     regular_prolongation (k,l) h v (fb',s') (w',r') /\
     curve_place (subfield_generated fb' (IMAGE s' v),fb') I x' /\
     t' IN w' /\ curve_ord fb' x' (r' t') = &1 /\
     (!f. f IN w /\ ~(r f = ring_0 fb) /\
          (!P. P IN dom ==> curve_ord l P f = &0)
          ==> !P. P IN dom
                  ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                (group_zpow (unit_group k)
                                  (curve_eval (k,l) h P t)
                                  (--(curve_ord fb x (r f)))) in
                      u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
     (!f. f IN w' /\ ~(r' f = ring_0 fb') /\
          (!P. P IN dom ==> curve_ord l P f = &0)
          ==> !P. P IN dom
                  ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                (group_zpow (unit_group k)
                                  (curve_eval (k,l) h P t')
                                  (--(curve_ord fb' x' (r' f)))) in
                      u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
     (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
              ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t)))
     ==> !Y. FINITE Y
             ==> !f c. f IN w /\ ~(r f = ring_0 fb) /\
                       c IN ring_carrier k /\ ~(c = ring_0 k) /\
                       ring_mul l (ring_inv l (h c)) f IN w' /\
                       ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\
                       Y SUBSET dom /\
                       (!P. P IN dom /\ ~(P IN Y) ==> curve_ord l P f = &0)
                       ==> isum Y (\P. curve_ord l P f) =
                           curve_ord fb x (r f) +
                           curve_ord fb' x' (r' (ring_mul l (ring_inv l (h
                               c)) f)) /\
                           sum Y (\P. real_of_int(curve_ord l P f) *
                                     log(mu(curve_eval (k,l) h P t))) =
                           log(mu c) +
                           real_of_int(curve_ord fb' x'
                             (r' (ring_mul l (ring_inv l (h c)) f))) *
                           log(mu q)`,
  let fl0 = prove
       (`!k l (h:A->B) x.
           field_extension (k,l) h /\ x IN ring_carrier k /\ ~(x = ring_0 k)
           ==> h x IN ring_carrier l /\ ~(h x = ring_0 l)`,
        (* Library/fieldtheory.ml *)
        ACCEPT_TAC FIELD_EXTENSION_IMAGE_NONZERO) in
  let fl1 = prove
   (`!k l (h:A->B) v dom t t' q P.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k) /\
       t' IN ring_carrier l /\ ring_mul l t' t = h q /\ P IN dom
       ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
           t IN ring_carrier l /\ t IN P /\ ~(t = ring_0 l) /\
           curve_ord l P t = &0 /\ t' IN P /\ ~(t' = ring_0 l) /\
           curve_ord l P t' = &0 /\
           ring_mul k (curve_eval (k,l) h P t') (curve_eval (k,l) h P t) = q`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o funpow 2 CONJUNCT2 o
                GEN_REWRITE_RULE I [curve_annulus]) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
                GEN_REWRITE_RULE I [curve_annulus]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o
                GEN_REWRITE_RULE I [curve_annulus]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o funpow 4 CONJUNCT2 o
                GEN_REWRITE_RULE I [curve_annulus]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
    SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) q IN ring_carrier l /\ ~(h q = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[fl0]; ALL_TAC] THEN
    SUBGOAL_THEN `~(t:B = ring_0 l) /\ ~(t':B = ring_0 l)` STRIP_ASSUME_TAC
      THENL
     [CONJ_TAC THEN DISCH_TAC THEN
      UNDISCH_TAC `ring_mul l t' t = (h:A->B) q` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l P (t:B) = &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `t:B`]
        CURVE_EVAL_EQ_0) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `t:B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord l P (t':B) = &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `t':B`;
                     `t:B`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `q:A`]
        CURVE_ORD_CONST) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(t':B) IN P` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `t':B`]
        CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `t':B`; `t:B`]
      CURVE_EVAL_MUL) THEN
    ASM_SIMP_TAC[CURVE_EVAL_CONST] THEN MESON_TAC[]) in
  let fl3 = prove
   (`!k (e:A) c0 x y w.
       field k /\ e IN ring_carrier k /\ c0 IN ring_carrier k /\ ~(c0 = ring_0
         k) /\
       x IN ring_carrier k /\ ~(x = ring_0 k) /\ y IN ring_carrier k /\
       ~(y = ring_0 k) /\ w IN ring_carrier k /\ ring_mul k w y = ring_1 k
       ==> ring_mul k (ring_mul k e (ring_inv k (ring_mul k c0 (ring_mul k x
         y)))) x =
           ring_mul k (ring_mul k e (ring_inv k c0)) w`,
    FIELD_TAC) in
  let fl2 = prove
   (`!k l (h:A->B) v dom t t' q.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k) /\
       t' IN ring_carrier l /\ ring_mul l t' t = h q
       ==> curve_annulus (k,l) h v (dom,t',q)`,
    (REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`] fl1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "f") THEN
      SUBGOAL_THEN `field (k:A ring) /\ field (l:B ring)` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
      SUBGOAL_THEN `!x:A. x IN v ==> x IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [curve_annulus]) THEN
      DISCH_THEN(fun th -> MAP_EVERY (fun (s,c) -> LABEL_TAC s c)
        (zip ["a1";"a2";"a3";"a4";"a5";"a6";"a7";"a8"] (CONJUNCTS th))) THEN
      REWRITE_TAC[curve_annulus] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC) THENL
    [
     (X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
         USE_THEN "f" (MP_TAC o C MP (ASSUME `(P:B->bool) IN dom`) o SPEC
           `P:B->bool`) THEN
         STRIP_TAC THEN
         USE_THEN "a5" (MP_TAC o C MP (ASSUME `(P:B->bool) IN dom`) o SPEC
           `P:B->bool`) THEN
         DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m0:A`
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             ASSUME_TAC)))))))) THEN
         SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P t' = (m0:A)` ASSUME_TAC THENL
          [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
           MAP_EVERY EXISTS_TAC [`k:A ring`; `curve_eval (k,l) (h:A->B) P t`]
             THEN
           ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; CURVE_EVAL_IN_CARRIER] THEN
           ASM_SMT_TAC[RING_MUL_SYM; CURVE_EVAL_IN_CARRIER];
           ALL_TAC] THEN
         SUBGOAL_THEN `~(m0:A = ring_0 k)` ASSUME_TAC THENL
          [DISCH_TAC THEN
           UNDISCH_TAC `q = ring_mul k (curve_eval (k,l) (h:A->B) P t) m0` THEN
           ASM_SIMP_TAC[RING_MUL_RZERO; CURVE_EVAL_IN_CARRIER];
           ALL_TAC] THEN
         ASM_REWRITE_TAC[]) THEN
     (CONJ_TAC THENL
          [ASM_SMT_TAC[];
           EXISTS_TAC `curve_eval (k,l) (h:A->B) P t` THEN ASM_REWRITE_TAC[]
             THEN
           MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER]]);
     (X_GEN_TAC `c:A` THEN
         DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `m:A`
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             ASSUME_TAC)))))) THEN
         SUBGOAL_THEN `~(m:A = ring_0 k)` ASSUME_TAC THENL
          [DISCH_TAC THEN UNDISCH_TAC `q = ring_mul k c (m:A)` THEN
           ASM_SIMP_TAC[RING_MUL_RZERO];
           ALL_TAC] THEN
         USE_THEN "a6" (MP_TAC o SPEC `m:A`) THEN
         ANTS_TAC THENL
          [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
            [ASM_SMT_TAC[];
             EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
             MATCH_MP_TAC RING_MUL_SYM THEN ASM_SIMP_TAC[]];
           ALL_TAC] THEN
         SUBGOAL_THEN
          `!P. P IN dom /\ curve_eval (k,l) (h:A->B) P t' = c <=>
               P IN dom /\ curve_eval (k,l) h P t = m`
          (fun th -> REWRITE_TAC[th]) THEN
         X_GEN_TAC `P:B->bool` THEN ASM_CASES_TAC `(P:B->bool) IN dom` THEN
         ASM_REWRITE_TAC[] THEN
         USE_THEN "f" (MP_TAC o C MP (ASSUME `(P:B->bool) IN dom`) o
                       SPEC `P:B->bool`) THEN
         STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
         MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THENL
          [MAP_EVERY EXISTS_TAC [`k:A ring`; `c:A`];
           MAP_EVERY EXISTS_TAC [`k:A ring`; `m:A`]] THEN
         ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; CURVE_EVAL_IN_CARRIER] THEN
         ASM_SMT_TAC[RING_MUL_SYM; CURVE_EVAL_IN_CARRIER]);
     (X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
         USE_THEN "f" (MP_TAC o C MP (ASSUME `(P:B->bool) IN dom`) o
                       SPEC `P:B->bool`) THEN STRIP_TAC THEN
         USE_THEN "a7" (MP_TAC o C MP (ASSUME `(P:B->bool) IN dom`) o
                        SPEC `P:B->bool`) THEN DISCH_TAC) THEN
     (SUBGOAL_THEN
          `~(curve_eval (k,l) (h:A->B) P t' = ring_0 k) /\
           ~(curve_eval (k,l) h P t = ring_0 k)` STRIP_ASSUME_TAC THENL
          [MP_TAC(ISPECL [`k:A ring`; `curve_eval (k,l) (h:A->B) P t'`;
                          `curve_eval (k,l) (h:A->B) P t`] FIELD_MUL_EQ_0) THEN
           ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER; DE_MORGAN_THM];
           ALL_TAC] THEN
         MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
           `curve_eval (k,l) (h:A->B) P t'`] fl0) THEN
         MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
           `curve_eval (k,l) (h:A->B) P t`] fl0) THEN
         ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN STRIP_TAC THEN STRIP_TAC)
           THEN
     (SUBGOAL_THEN
          `(h:A->B) q = ring_mul l (h(curve_eval (k,l) h P t'))
                                   (h(curve_eval (k,l) h P t))` ASSUME_TAC THENL
          [SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
            [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
           FIRST_ASSUM(MP_TAC o SPECL [`curve_eval (k,l) (h:A->B) P t'`;
             `curve_eval (k,l) (h:A->B) P t`] o MATCH_MP RING_HOMOMORPHISM_MUL)
               THEN
           ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
           ALL_TAC] THEN
         SUBGOAL_THEN
          `ring_mul l (ring_sub l t' (h(curve_eval (k,l) (h:A->B) P t'))) t =
           ring_mul l (h(curve_eval (k,l) h P t'))
                      (ring_neg l (ring_sub l t (h(curve_eval (k,l) h P t))))`
         ASSUME_TAC THENL
          [ASM_SIMP_TAC[RING_SUB_RDISTRIB; RING_NEG_SUB; RING_SUB_LDISTRIB];
           ALL_TAC]) THEN
     (SUBGOAL_THEN
          `~(ring_sub l t (h(curve_eval (k,l) (h:A->B) P t)) = ring_0 l)`
         ASSUME_TAC THENL
          [DISCH_TAC THEN UNDISCH_TAC
            `curve_ord l P (ring_sub l t (h(curve_eval (k,l) (h:A->B) P t))) =
              &1` THEN
           ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
           ALL_TAC]) THEN
     (SUBGOAL_THEN
          `~(ring_sub l t' (h(curve_eval (k,l) (h:A->B) P t')) = ring_0 l)`
         ASSUME_TAC THENL
          [DISCH_TAC THEN UNDISCH_TAC
            `ring_mul l (ring_sub l t' (h(curve_eval (k,l) (h:A->B) P t'))) t =
             ring_mul l (h(curve_eval (k,l) h P t'))
                      (ring_neg l (ring_sub l t (h(curve_eval (k,l) h P t))))`
                        THEN
           ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL_LZERO] THEN
           MP_TAC(ISPECL [`l:B ring`; `h(curve_eval (k,l) (h:A->B) P t'):B`;
             `ring_neg l (ring_sub l t (h(curve_eval (k,l) (h:A->B) P t)))`]
             FIELD_MUL_EQ_0) THEN
           ASM_SIMP_TAC[RING_NEG; RING_SUB; RING_NEG_EQ_0] THEN MESON_TAC[];
           ALL_TAC]) THEN
     (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
           `ring_sub l t' (h(curve_eval (k,l) (h:A->B) P t'))`; `t:B`]
           CURVE_ORD_MUL) THEN
         MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
           `h(curve_eval (k,l) (h:A->B) P t'):B`;
           `ring_neg l (ring_sub l t (h(curve_eval (k,l) (h:A->B) P t)))`]
           CURVE_ORD_MUL) THEN
         MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
           `curve_eval (k,l) (h:A->B) P t'`] CURVE_ORD_CONST) THEN
         MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
           `ring_sub l t (h(curve_eval (k,l) (h:A->B) P t))`] CURVE_ORD_NEG)
             THEN
         ASM_SIMP_TAC[RING_SUB; RING_NEG; RING_NEG_EQ_0; CURVE_EVAL_IN_CARRIER]
           THEN
         INT_ARITH_TAC);
     (X_GEN_TAC `f:B` THEN STRIP_TAC THEN
       USE_THEN "a8" (MP_TAC o SPEC `f:B`) THEN
       ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
       DISCH_THEN(X_CHOOSE_THEN `m0:int` (X_CHOOSE_THEN `c0:A`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
           "u0"))))) THEN
       SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
        [ASM_SMT_TAC[]; ALL_TAC] THEN
       EXISTS_TAC `--m0:int` THEN
       EXISTS_TAC `ring_mul k (c0:A) (group_zpow (unit_group k) q m0)` THEN
       REWRITE_TAC[INT_NEG_NEG] THEN
       ASM_SIMP_TAC[RING_MUL; UNIT_GROUP_ZPOW_IN_CARRIER; FIELD_MUL_EQ_0;
                    UNIT_GROUP_ZPOW_NONZERO] THEN
       X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
       USE_THEN "u0" (MP_TAC o C MP (ASSUME `(P:B->bool) IN dom`) o SPEC
         `P:B->bool`) THEN
       USE_THEN "f" (MP_TAC o C MP (ASSUME `(P:B->bool) IN dom`) o SPEC
         `P:B->bool`) THEN
       STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
       SUBGOAL_THEN `~(curve_eval (k,l) (h:A->B) P t = ring_0 k) /\
                     ~(curve_eval (k,l) (h:A->B) P t' = ring_0 k)`
                       STRIP_ASSUME_TAC THENL
        [CONJ_TAC THEN DISCH_TAC THEN
         UNDISCH_TAC `~(q:A = ring_0 k)` THEN EXPAND_TAC "q" THEN
         FIRST_X_ASSUM SUBST1_TAC THEN
         ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; CURVE_EVAL_IN_CARRIER];
         ALL_TAC] THEN
       SUBGOAL_THEN
        `group_zpow (unit_group k) (q:A) m0 =
         ring_mul k (group_zpow (unit_group k) (curve_eval (k,l) (h:A->B) P t')
           m0)
                    (group_zpow (unit_group k) (curve_eval (k,l) h P t) m0)`
       SUBST1_TAC THENL
        [EXPAND_TAC "q" THEN
         MATCH_MP_TAC UNIT_GROUP_ZPOW_MUL THEN
           ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER];
         ALL_TAC] THEN
       SUBGOAL_THEN
        `ring_mul k (group_zpow (unit_group k) (curve_eval (k,l) (h:A->B) P t)
          (--m0))
                    (group_zpow (unit_group k) (curve_eval (k,l) h P t) m0) =
                      ring_1 k`
       ASSUME_TAC THENL
        [MP_TAC(ISPECL [`k:A ring`; `curve_eval (k,l) (h:A->B) P t`;
          `--m0:int`; `m0:int`]
           UNIT_GROUP_ZPOW_ADD) THEN
         ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER; INT_ADD_LINV; UNIT_GROUP_ZPOW_POW]
           THEN
         REWRITE_TAC[ring_pow] THEN MESON_TAC[];
         ALL_TAC] THEN
       W(fun (_,w) -> SUBGOAL_THEN (mk_eq(lhand(lhand(rand
         w)),lhand(lhand(lhand w)))) SUBST1_TAC) THENL
        [MATCH_MP_TAC fl3 THEN
         ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER; UNIT_GROUP_ZPOW_IN_CARRIER;
                      UNIT_GROUP_ZPOW_NONZERO];
         REWRITE_TAC[]])
    ]) in
  let curve_annulus_attached_sum_ord_log_abv_induct = prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C) x
      (fb':D ring) (s':A->D) w' (r':B->D) x'.
     field_extension (k,l) h /\ valuation_subring k v /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     curve_annulus (k,l) h v (dom,t,q) /\ curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
       t IN w /\ curve_ord fb x (r t) = &1 /\
       regular_prolongation (k,l) h v (fb',s') (w',r') /\
       curve_place (subfield_generated fb' (IMAGE s' v),fb') I x' /\
       t' IN w' /\ curve_ord fb' x' (r' t') = &1 /\
       (!f. f IN w /\ ~(r f = ring_0 fb) /\
            (!P. P IN dom ==> curve_ord l P f = &0)
            ==> !P. P IN dom
                    ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                  (group_zpow (unit_group k)
                                    (curve_eval (k,l) h P t)
                                    (--(curve_ord fb x (r f)))) in
                        u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
       (!f. f IN w' /\ ~(r' f = ring_0 fb') /\
            (!P. P IN dom ==> curve_ord l P f = &0)
            ==> !P. P IN dom
                    ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                  (group_zpow (unit_group k)
                                    (curve_eval (k,l) h P t')
                                    (--(curve_ord fb' x' (r' f)))) in
                        u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t)))
       ==> !Y. FINITE Y
               ==> !f c. f IN w /\ ~(r f = ring_0 fb) /\
                         c IN ring_carrier k /\ ~(c = ring_0 k) /\
                         ring_mul l (ring_inv l (h c)) f IN w' /\
                         ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\
                         Y SUBSET dom /\
                         (!P. P IN dom /\ ~(P IN Y) ==> curve_ord l P f = &0)
                         ==> isum Y (\P. curve_ord l P f) =
                             curve_ord fb x (r f) +
                             curve_ord fb' x' (r' (ring_mul l (ring_inv l (h
                                 c)) f)) /\
                             sum Y (\P. real_of_int(curve_ord l P f) *
                                       log(mu(curve_eval (k,l) h P t))) =
                             log(mu c) +
                             real_of_int(curve_ord fb' x'
                               (r' (ring_mul l (ring_inv l (h c)) f))) *
                             log(mu q)`,
    let absolute_value_log_mul_zpow_neg = prove
     (`!k (mu:A->real) c e (n:int).
         field k /\ absolute_value k mu /\ c IN ring_carrier k /\
         ~(c = ring_0 k) /\ e IN ring_carrier k /\ ~(e = ring_0 k)
         ==> log(mu(ring_mul k c
                     (group_zpow (unit_group k) (ring_neg k e) (--n)))) =
             log(mu c) - real_of_int n * log(mu e)`,
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_neg k e IN ring_carrier k /\ ~(ring_neg k (e:A) = ring_0 k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_neg k (e:A)`; `--(n:int)`]
        UNIT_GROUP_ZPOW_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `&0 < (mu:A->real) c /\
        &0 < mu(group_zpow (unit_group k) (ring_neg k e) (--n))`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[absolute_value; REAL_LT_LE]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; LOG_MUL] THEN
      MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `ring_neg k (e:A)`; `--(n:int)`]
        ABSOLUTE_VALUE_LOG_ZPOW) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_NEG; int_neg_th] THEN REAL_ARITH_TAC) in
    let curve_annulus_two_end_mul_zpow_unit = prove
     (`!k l (h:A->B) v dom t t' q (fb:C ring) (s:A->C) w (r:B->C) x R g
        (n:int).
         field_extension (k,l) h /\ valuation_subring k v /\
         curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k) /\
         ring_mul l t' t = h q /\
         regular_prolongation (k,l) h v (fb,s) (w,r) /\
         curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
         t' IN w /\ curve_ord fb x (r t') = &1 /\ R IN dom /\
         g IN w /\ ~(r g = ring_0 fb)
         ==> ring_mul l g
               (group_zpow (unit_group l)
                 (ring_sub l (ring_1 l)
                   (ring_mul l t (h (ring_inv k (curve_eval (k,l) h R t))))) n)
             IN w /\
             r (ring_mul l g
                  (group_zpow (unit_group l)
                    (ring_sub l (ring_1 l)
                      (ring_mul l t (h (ring_inv k (curve_eval (k,l) h R t)))))
                    n)) = r g`,
      let curve_annulus_two_end_one_sub_unit = prove
       (`!k l (h:A->B) v dom t t' q (fb:C ring) (s:A->C) w (r:B->C) R.
           field_extension (k,l) h /\ valuation_subring k v /\
           curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k) /\
           ring_mul l t' t = h q /\
           regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
           t' IN w /\ ~(r t' = ring_0 fb) /\ R IN dom
           ==> ring_sub l (ring_1 l)
               (ring_mul l t (h (ring_inv k (curve_eval (k,l) h R t)))) IN w /\
               r (ring_sub l (ring_1 l)
                    (ring_mul l t (h (ring_inv k (curve_eval (k,l) h R t))))) =
               ring_1 fb`,
        let fid = prove
       (`!l a b c d:B. field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
              c IN ring_carrier l /\ d IN ring_carrier l /\ ~(a = ring_0 l) /\
              ~(c = ring_0 l) /\ ring_mul l a b = ring_mul l c d
              ==> ring_mul l b (ring_inv l c) = ring_mul l d (ring_inv l a)`,
          FIELD_TAC) in
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `field k /\ field l /\ ring_monomorphism(k,l) (h:A->B) /\
                      ring_homomorphism(k,l) h /\
                      (v:A->bool) subring_of k /\ (w:B->bool) subring_of l /\
                      ring_homomorphism(subring_generated l w,fb) (r:B->C) /\
                      IMAGE r w = ring_carrier fb /\
                      (!x. x IN ring_carrier k ==> (h x IN w <=> x IN v)) /\
                      (!x. x IN w ==> (r x = ring_0 fb <=>
                                       x = ring_0 l \/ ~(ring_inv l x IN w)))`
        STRIP_ASSUME_TAC THENL
         [UNDISCH_TAC `field_extension (k,l) (h:A->B)` THEN
          UNDISCH_TAC `valuation_subring k (v:A->bool)` THEN
          UNDISCH_TAC
            `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
      REWRITE_TAC[regular_prolongation; field_extension; valuation_subring] THEN
          REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
          ASM_SMT_TAC[ring_monomorphism];
          ALL_TAC] THEN
        ASSUME_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `t:B`]
          CURVE_EVAL_IN_CARRIER) THEN
        FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
          GEN_REWRITE_RULE I [curve_annulus]) THEN
        FIRST_ASSUM(MP_TAC o SPEC `R:B->bool` o CONJUNCT1 o funpow 4 CONJUNCT2 o
          GEN_REWRITE_RULE I [curve_annulus]) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
          X_CHOOSE_THEN `m:A` (fun th' -> MAP_EVERY ASSUME_TAC (CONJUNCTS th'))
            (last(CONJUNCTS th))) THEN
        ABBREV_TAC `e = curve_eval (k,l) (h:A->B) R t` THEN
        SUBGOAL_THEN `(m:A) IN ring_carrier k` ASSUME_TAC THENL
         [UNDISCH_TAC `(v:A->bool) subring_of k` THEN
          REWRITE_TAC[subring_of; SUBSET] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(m:A = ring_0 k)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `~(q:A = ring_0 k)` THEN
          ASM_SIMP_TAC[RING_MUL_RZERO];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(ring_inv k (m:A) IN v)` ASSUME_TAC THENL
         [UNDISCH_TAC `(m:A) = ring_0 k \/ ~(ring_inv k m IN v)` THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(h:A->B) m IN w /\ (r:B->C) (h m) = ring_0 fb`
        STRIP_ASSUME_TAC THENL
         [SUBGOAL_THEN `(h:A->B) m IN w` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[] THEN DISJ2_TAC THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
            FIELD_HOMOMORPHISM_INV) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:A`) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          ASM_SIMP_TAC[RING_INV];
          ALL_TAC] THEN
        SUBGOAL_THEN `(h:A->B) e IN w /\ h e IN ring_carrier l /\
                      h m IN ring_carrier l /\ ~(h e = ring_0 l) /\
                      ~(t' = ring_0 l) /\ t' IN ring_carrier l /\
                      ring_mul l t' t = ring_mul l (h e) (h m)`
        STRIP_ASSUME_TAC THENL
         [SUBGOAL_THEN `(h:A->B) e IN w` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
           [ASM_SMT_TAC[subring_of; SUBSET];
            ASM_SMT_TAC[subring_of; SUBSET];
            MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `e:A`]
              RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[];
            DISCH_TAC THEN UNDISCH_TAC `~((r:B->C) t' = ring_0 fb)` THEN
            ASM_REWRITE_TAC[] THEN
            FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
            REWRITE_TAC[SUBRING_GENERATED];
            ASM_SMT_TAC[subring_of; SUBSET];
            MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
              (ASSUME `ring_homomorphism(k,l) (h:A->B)`)) THEN ASM_SIMP_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_mul l t ((h:A->B) (ring_inv k e)) =
                      ring_mul l (h m) (ring_inv l t')` SUBST1_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
            FIELD_HOMOMORPHISM_INV) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:A`) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC fid THEN ASM_REWRITE_TAC[] THEN
          MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL
            (ASSUME `ring_homomorphism(k,l) (h:A->B)`)) THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_inv l t' IN (w:B->bool)` ASSUME_TAC THENL
         [UNDISCH_TAC `~((r:B->C) t' = ring_0 fb)` THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_mul l ((h:A->B) m) (ring_inv l t') IN w /\
                      (r:B->C) (ring_mul l (h m) (ring_inv l t')) = ring_0 fb`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
          SUBGOAL_THEN `(r:B->C) (ring_mul l ((h:A->B) m) (ring_inv l t')) =
                    ring_mul fb (r (h m)) (r (ring_inv l t'))` SUBST1_TAC THENL
           [MP_TAC(SPECL [`(h:A->B) m`; `ring_inv l (t':B)`]
              (MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
                `ring_homomorphism(subring_generated l w,fb) (r:B->C)`))) THEN
            ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
            REWRITE_TAC[SUBRING_GENERATED];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_LZERO THEN
          ASM_SMT_TAC[FUN_IN_IMAGE];
          ALL_TAC] THEN
        ABBREV_TAC `X = ring_mul l ((h:A->B) m) (ring_inv l t')` THEN
        SUBGOAL_THEN `ring_1 l IN (w:B->bool)` ASSUME_TAC THENL
         [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
        SUBGOAL_THEN `(r:B->C) (ring_1 l) = ring_1 fb` ASSUME_TAC THENL
         [MP_TAC(MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
            `ring_homomorphism(subring_generated l w,fb) (r:B->C)`)) THEN
          REWRITE_TAC[SUBRING_GENERATED];
          ALL_TAC] THEN
        SUBGOAL_THEN `(r:B->C) (ring_sub l (ring_1 l) X) =
                      ring_sub fb (r (ring_1 l)) (r X)` SUBST1_TAC THENL
         [MP_TAC(SPECL [`ring_1 l:B`; `X:B`]
            (MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
              `ring_homomorphism(subring_generated l w,fb) (r:B->C)`))) THEN
          ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
          REWRITE_TAC[ring_sub; SUBRING_GENERATED];
          ALL_TAC] THEN
        ASM_SIMP_TAC[IN_SUBRING_SUB; RING_SUB_RZERO; RING_1]) in
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `field fb /\ (w:B->bool) subring_of l /\
                    ring_homomorphism(subring_generated l w,fb) (r:B->C) /\
                    IMAGE r w = ring_carrier fb`
      STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[regular_prolongation; curve_place;
                                    valuation_subring]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((r:B->C) t' = ring_0 fb)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `curve_ord fb x ((r:B->C) t') = &1` THEN
        ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
        `w:B->bool`; `r:B->C`; `R:B->bool`] curve_annulus_two_end_one_sub_unit)
            THEN
      ASM_REWRITE_TAC[] THEN
      ABBREV_TAC `u = ring_sub l (ring_1 l)
                       (ring_mul l t ((h:A->B)
                         (ring_inv k (curve_eval (k,l) h R t))))` THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `~(ring_1 fb:C = ring_0 fb)` ASSUME_TAC THENL
       [ASM_SMT_TAC[field]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `u:B`; `n:int`]
        REGULAR_PROLONGATION_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP_ZPOW_1] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL] THEN
      SUBGOAL_THEN `(r:B->C) g IN ring_carrier fb` ASSUME_TAC THENL
       [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
      REWRITE_TAC[SUBRING_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:B`; `group_zpow (unit_group l) (u:B) n`]) THEN
      ASM_SIMP_TAC[RING_MUL_RID]) in
    let unit_group_zpow_scale_param_sub = prove
     (`!k l (h:A->B) (e:A) (t:B) c f (n:int).
         field_extension (k,l) h /\ e IN ring_carrier k /\ ~(e = ring_0 k) /\
         t IN ring_carrier l /\ c IN ring_carrier k /\ ~(c = ring_0 k) /\
         f IN ring_carrier l
         ==> ring_mul k c (group_zpow (unit_group k) (ring_neg k e) n)
               IN ring_carrier k /\
             ~(ring_mul k c (group_zpow (unit_group k) (ring_neg k e) n) =
               ring_0 k) /\
             ring_mul l
               (ring_inv l
               (h (ring_mul k c (group_zpow (unit_group k) (ring_neg k e) n))))
             (ring_mul l f (group_zpow (unit_group l) (ring_sub l t (h e)) n)) =
             ring_mul l (ring_mul l (ring_inv l (h c)) f)
               (group_zpow (unit_group l)
                 (ring_sub l (ring_1 l) (ring_mul l t (h (ring_inv k e)))) n)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      SUBGOAL_THEN `ring_homomorphism(k,l) (h:A->B)` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_monomorphism(k,l) (h:A->B)` THEN
        SIMP_TAC[ring_monomorphism]; ALL_TAC] THEN
      SUBGOAL_THEN `!z:A. z IN ring_carrier k ==> (h:A->B) z IN ring_carrier l`
      ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
        SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_neg k e IN ring_carrier k /\ ~(ring_neg k (e:A) = ring_0 k)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_NEG; RING_NEG_EQ_0]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `ring_neg k (e:A)`; `n:int`]
        UNIT_GROUP_ZPOW_FIELD) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
        ALL_TAC] THEN
      MP_TAC(SPECL [`c:A`; `group_zpow (unit_group k) (ring_neg k (e:A)) n`]
        (MATCH_MP RING_HOMOMORPHISM_MUL
          (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[FIELD_EXTENSION_ZPOW; FIELD_EXTENSION_SUB_FACTOR] THEN
      MATCH_MP_TAC UNIT_GROUP_ZPOW_MUL_CANCEL THEN
      ASM_SIMP_TAC[RING_SUB; RING_1; RING_MUL] THEN
      MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_INV]) in
    let curve_annulus_attached_both_ord_zero = prove
     (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) w (r:B->C) x
        (fb':D ring) w' (r':B->D) x' f c.
         field_extension (k,l) h /\ valuation_subring k v /\
         absolute_value k mu /\
         (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
         curve_annulus (k,l) h v (dom,t,q) /\
         curve_annulus (k,l) h v (dom,t',q) /\ ring_mul l t' t = h q /\
         (!f. f IN w /\ ~(r f = ring_0 fb) /\
              (!P. P IN dom ==> curve_ord l P f = &0)
              ==> !P. P IN dom
                      ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                    (group_zpow (unit_group k)
                                      (curve_eval (k,l) h P t)
                                      (--(curve_ord fb x (r f)))) in
                          u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
         (!f. f IN w' /\ ~(r' f = ring_0 fb') /\
              (!P. P IN dom ==> curve_ord l P f = &0)
              ==> !P. P IN dom
                      ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                    (group_zpow (unit_group k)
                                      (curve_eval (k,l) h P t')
                                      (--(curve_ord fb' x' (r' f)))) in
                          u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
         f IN w /\ ~(r f = ring_0 fb) /\ f IN ring_carrier l /\
         ~(f = ring_0 l) /\ (!P. P IN dom ==> curve_ord l P f = &0) /\
         c IN ring_carrier k /\ ~(c = ring_0 k) /\
         ring_mul l (ring_inv l (h c)) f IN w' /\
         ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\
         (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                  ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t)))
         ==> curve_ord fb x (r f) +
             curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f)) = &0 /\
             log(mu c) +
         real_of_int(curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f))) *
             log(mu q) = &0`,
      let curve_annulus_attached_both_log_eval = prove
       (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) w (r:B->C) x
          (fb':D ring) w' (r':B->D) x' f c P.
           field_extension (k,l) h /\ valuation_subring k v /\
           absolute_value k mu /\
           (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
           curve_annulus (k,l) h v (dom,t,q) /\
           curve_annulus (k,l) h v (dom,t',q) /\ ring_mul l t' t = h q /\
           (!f. f IN w /\ ~(r f = ring_0 fb) /\
                (!P. P IN dom ==> curve_ord l P f = &0)
                ==> !P. P IN dom
                        ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                      (group_zpow (unit_group k)
                                        (curve_eval (k,l) h P t)
                                        (--(curve_ord fb x (r f)))) in
                            u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
           (!f. f IN w' /\ ~(r' f = ring_0 fb') /\
                (!P. P IN dom ==> curve_ord l P f = &0)
                ==> !P. P IN dom
                        ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                      (group_zpow (unit_group k)
                                        (curve_eval (k,l) h P t')
                                        (--(curve_ord fb' x' (r' f)))) in
                            u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
           f IN w /\ ~(r f = ring_0 fb) /\ f IN ring_carrier l /\
           ~(f = ring_0 l) /\ (!P. P IN dom ==> curve_ord l P f = &0) /\
           c IN ring_carrier k /\ ~(c = ring_0 k) /\
           ring_mul l (ring_inv l (h c)) f IN w' /\
           ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\ P IN dom
           ==> real_of_int(curve_ord fb x (r f) +
                     curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f))) *
               log(mu(curve_eval (k,l) h P t)) =
               log(mu c) +
         real_of_int(curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f))) *
               log(mu q)`,
        let curve_annulus_attached_log_eval = prove
         (`!k l (h:A->B) v (mu:A->real) dom t q (fb:C ring) w (r:B->C) x f P.
             field_extension (k,l) h /\ valuation_subring k v /\
             absolute_value k mu /\
             (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
             curve_annulus (k,l) h v (dom,t,q) /\
             (!f. f IN w /\ ~(r f = ring_0 fb) /\
                  (!P. P IN dom ==> curve_ord l P f = &0)
                  ==> !P. P IN dom
                          ==> let u = ring_mul k (curve_eval (k,l) h P f)
                                        (group_zpow (unit_group k)
                                          (curve_eval (k,l) h P t)
                                          (--(curve_ord fb x (r f)))) in
                              u IN v /\ ~(u = ring_0 k) /\ ring_inv k u IN v) /\
             f IN w /\ ~(r f = ring_0 fb) /\
             (!P. P IN dom ==> curve_ord l P f = &0) /\ P IN dom
             ==> ~(curve_eval (k,l) h P f = ring_0 k) /\
                 log(mu(curve_eval (k,l) h P f)) =
                 real_of_int(curve_ord fb x (r f)) *
                 log(mu(curve_eval (k,l) h P t))`,
          REPEAT GEN_TAC THEN
          DISCH_THEN(fun th -> let cs = CONJUNCTS th in
            MAP_EVERY ASSUME_TAC cs THEN
            MP_TAC(MP (SPEC `P:B->bool` (MP (SPEC `f:B` (el 5 cs))
                         (end_itlist CONJ [el 6 cs; el 7 cs; el 8 cs]))) (el 9
                             cs))) THEN
          CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
      SUBGOAL_THEN `field k /\ (v:A->bool) subring_of k` STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[field_extension; valuation_subring]; ALL_TAC] THEN
          SUBGOAL_THEN
           `!y:A. y IN ring_carrier k
                  ==> &0 <= (mu:A->real) y /\ (mu y = &0 <=> y = ring_0 k)`
          ASSUME_TAC THENL [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
        FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o funpow 4 CONJUNCT2 o
            GEN_REWRITE_RULE I [curve_annulus]) THEN
          ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
            CURVE_EVAL_IN_CARRIER) THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `t:B`]
            CURVE_EVAL_IN_CARRIER) THEN
          ABBREV_TAC `ef = curve_eval (k,l) (h:A->B) P f` THEN
          ABBREV_TAC `et = curve_eval (k,l) (h:A->B) P t` THEN
          ABBREV_TAC `a = curve_ord fb x ((r:B->C) f)` THEN
          REPEAT DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `et:A`; `--a:int`] UNIT_GROUP_ZPOW_FIELD) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          ABBREV_TAC `z = group_zpow (unit_group k) (et:A) (--a)` THEN
          SUBGOAL_THEN `~(ef:A = ring_0 k)` ASSUME_TAC THENL
           [DISCH_TAC THEN UNDISCH_TAC `~(ring_mul k (ef:A) z = ring_0 k)` THEN
            ASM_SIMP_TAC[RING_MUL_LZERO];
            ALL_TAC] THEN
          ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`;
                         `ring_mul k (ef:A) z`] ABSOLUTE_VALUE_LOG_UNIT) THEN
          ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `et:A`; `--a:int`]
            ABSOLUTE_VALUE_LOG_ZPOW) THEN
          ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `&0 < (mu:A->real) ef /\ &0 < mu z` STRIP_ASSUME_TAC THENL
           [CONJ_TAC THEN
          MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; LOG_MUL; int_neg_th] THEN
          REAL_ARITH_TAC) in
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `field k /\ field l /\ ring_monomorphism(k,l) (h:A->B) /\
                      ring_homomorphism(k,l) h /\ (v:A->bool) subring_of k`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[field_extension; valuation_subring; ring_monomorphism];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_inv l ((h:A->B) c) = h(ring_inv k c)`
         (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
            FIELD_HOMOMORPHISM_INV) THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k c IN ring_carrier k /\ ~(ring_inv k c:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
        SUBGOAL_THEN `(mu:A->real) (ring_inv k c) = inv(mu c)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[ABSOLUTE_VALUE_INV]; ALL_TAC] THEN
        ABBREV_TAC `ci = ring_inv k (c:A)` THEN
        SUBGOAL_THEN `(h:A->B) ci IN ring_carrier l` ASSUME_TAC THENL
         [UNDISCH_TAC `ring_homomorphism(k,l) (h:A->B)` THEN
          REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ci:A`]
          RING_MONOMORPHISM_EQ_0) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        ABBREV_TAC `ff = ring_mul l ((h:A->B) ci) f` THEN
      SUBGOAL_THEN `!Q. Q IN dom ==> curve_ord l Q (ff:B) = &0` ASSUME_TAC THENL
         [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
          SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q` ASSUME_TAC THENL
           [FIRST_ASSUM(MP_TAC o SPEC `Q:B->bool` o CONJUNCT1 o
              GEN_REWRITE_RULE I [curve_annulus]) THEN ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          EXPAND_TAC "ff" THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                         `(h:A->B) ci`; `f:B`] CURVE_ORD_MUL) THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `ci:A`]
            CURVE_ORD_CONST) THEN
          ASM_SIMP_TAC[INT_ADD_LID];
          ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                 `dom:(B->bool)->bool`; `t:B`; `q:A`; `fb:C ring`; `w:B->bool`;
                       `r:B->C`; `x:C->bool`; `f:B`; `P:B->bool`]
                           curve_annulus_attached_log_eval) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                       `dom:(B->bool)->bool`; `t':B`; `q:A`; `fb':D ring`;
                     `w':B->bool`; `r':B->D`; `x':D->bool`; `ff:B`; `P:B->bool`]
          curve_annulus_attached_log_eval) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `curve_place (k,l) (h:A->B) P` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC `P:B->bool` o CONJUNCT1 o
            GEN_REWRITE_RULE I [curve_annulus]) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(SPEC `P:B->bool` (CONJUNCT1(funpow 4 CONJUNCT2
          (GEN_REWRITE_RULE I [curve_annulus]
            (ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t,q)`))))) THEN
        MP_TAC(SPEC `P:B->bool` (CONJUNCT1(funpow 4 CONJUNCT2
          (GEN_REWRITE_RULE I [curve_annulus]
            (ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t',q)`))))) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
        DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
        SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
            GEN_REWRITE_RULE I [curve_annulus]) THEN
          UNDISCH_TAC `(v:A->bool) subring_of k` THEN
          REWRITE_TAC[subring_of; SUBSET] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(f:B) IN P /\ (h:A->B) ci IN P` STRIP_ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `f:B`]
            CURVE_PLACE_MEM_ORD) THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                         `(h:A->B) ci`] CURVE_PLACE_MEM_ORD) THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `ci:A`]
            CURVE_ORD_CONST) THEN
          ASM_SIMP_TAC[INT_LE_REFL];
          ALL_TAC] THEN
        SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P ff =
                      ring_mul k ci (curve_eval (k,l) h P f) /\
                      q = ring_mul k (curve_eval (k,l) h P t')
                                     (curve_eval (k,l) h P t)`
        STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "ff" THEN ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `q:A`]
            CURVE_EVAL_CONST) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            rand(concl th) = `(h:A->B) q`)) THEN
          ASM_SIMP_TAC[CURVE_EVAL_MUL];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!y:A. y IN ring_carrier k
                ==> &0 <= (mu:A->real) y /\ (mu y = &0 <=> y = ring_0 k)`
        ASSUME_TAC THENL [ASM_SMT_TAC[absolute_value]; ALL_TAC] THEN
      MAP_EVERY (fun tm -> ASSUME_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                                                `P:B->bool`; tm]
                                               CURVE_EVAL_IN_CARRIER))
         [`f:B`; `t:B`; `t':B`] THEN
        MAP_EVERY ABBREV_TAC
         [`ef = curve_eval (k,l) (h:A->B) P f`;
          `et = curve_eval (k,l) (h:A->B) P t`;
          `et' = curve_eval (k,l) (h:A->B) P t'`] THEN
        SUBGOAL_THEN `&0 < (mu:A->real) ef /\ &0 < mu et /\ &0 < mu et' /\
                      &0 < mu c /\ &0 < mu ci` STRIP_ASSUME_TAC THENL
         [REPEAT CONJ_TAC THEN
          MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        UNDISCH_TAC `log((mu:A->real) (curve_eval (k,l) (h:A->B) P ff)) =
                     real_of_int (curve_ord fb' x' ((r':B->D) ff)) *
                     log (mu et')` THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; LOG_MUL; LOG_INV; int_add_th;
                     REAL_LT_INV; REAL_LT_MUL] THEN
        UNDISCH_TAC `log((mu:A->real) ef) =
                   real_of_int (curve_ord fb x ((r:B->C) f)) * log (mu et)` THEN
        REAL_ARITH_TAC) in
      REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                     `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`;
                     `w:B->bool`; `r:B->C`; `x:C->bool`; `fb':D ring`;
                         `w':B->bool`;
                     `r':B->D`; `x':D->bool`; `f:B`; `c:A`; `Q1:B->bool`]
        curve_annulus_attached_both_log_eval) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                     `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`;
                     `w:B->bool`; `r:B->C`; `x:C->bool`; `fb':D ring`;
                         `w':B->bool`;
                     `r':B->D`; `x':D->bool`; `f:B`; `c:A`; `Q2:B->bool`]
        curve_annulus_attached_both_log_eval) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!y:A. y IN ring_carrier k
              ==> &0 <= (mu:A->real) y /\ (mu y = &0 <=> y = ring_0 k)`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[absolute_value; field_extension]; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (mu:A->real) (curve_eval (k,l) (h:A->B) Q1 t) /\
                    &0 < mu (curve_eval (k,l) h Q2 t)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
        ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER] THEN
        MP_TAC(CONJUNCT1(funpow 4 CONJUNCT2 (GEN_REWRITE_RULE I [curve_annulus]
          (ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t,q)`)))) THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ABBREV_TAC
       `S = real_of_int(curve_ord fb x ((r:B->C) f) +
                        curve_ord fb' x' ((r':B->D)
                          (ring_mul l (ring_inv l ((h:A->B) c)) f)))` THEN
      ABBREV_TAC
       `R = log((mu:A->real) c) +
            real_of_int(curve_ord fb' x' ((r':B->D)
              (ring_mul l (ring_inv l ((h:A->B) c)) f))) * log(mu q)` THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `(S:real) = &0` ASSUME_TAC THENL
       [MP_TAC(SPECL [`S:real`;
                      `log((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t))`;
                      `log((mu:A->real)(curve_eval (k,l) (h:A->B) Q2 t))`]
          REAL_EQ_MUL_LCANCEL) THEN
        ASM_SIMP_TAC[LOG_INJ];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[int_eq; int_of_num_th] THEN ASM_REWRITE_TAC[];
        UNDISCH_TAC
         `S * log((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t)) = R` THEN
        ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN REAL_ARITH_TAC]) in
    let curve_annulus_divide_param_sub_zpow = prove
     (`!k l (h:A->B) v dom t q (fb:C ring) (s:A->C) w (r:B->C) x R f.
         field_extension (k,l) h /\ valuation_subring k v /\
         curve_annulus (k,l) h v (dom,t,q) /\
         regular_prolongation (k,l) h v (fb,s) (w,r) /\
         curve_place (subfield_generated fb (IMAGE s v),fb) I x /\
         t IN w /\ curve_ord fb x (r t) = &1 /\
         R IN dom /\ f IN w /\ ~(r f = ring_0 fb)
         ==> let g = ring_mul l f
                      (group_zpow (unit_group l)
                        (ring_sub l t (h (curve_eval (k,l) h R t)))
                        (--(curve_ord l R f))) in
             g IN w /\ ~(r g = ring_0 fb) /\ curve_ord l R g = &0 /\
             (!P'. P' IN dom /\ ~(P' = R)
                   ==> curve_ord l P' g = curve_ord l P' f) /\
             curve_ord fb x (r g) = curve_ord fb x (r f) - curve_ord l R f`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `field k /\ field l /\ field fb /\ (w:B->bool) subring_of l /\
                    (v:A->bool) subring_of k /\
                    ring_homomorphism(subring_generated l w,fb) (r:B->C) /\
                    IMAGE r w = ring_carrier fb`
      STRIP_ASSUME_TAC THENL
       [RULE_ASSUM_TAC(REWRITE_RULE[regular_prolongation; curve_place;
                                    valuation_subring]) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o SPEC `R:B->bool` o CONJUNCT1 o funpow 4 CONJUNCT2 o
        GEN_REWRITE_RULE I [curve_annulus]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                    `dom:(B->bool)->bool`; `t:B`; `q:A`; `R:B->bool`]
                        CURVE_ANNULUS_PARAM_SUB_EVAL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                    `s:A->C`; `w:B->bool`; `r:B->C`; `x:C->bool`; `t:B`;
                    `curve_eval (k,l) (h:A->B) R t`]
                        REGULAR_PROLONGATION_PARAM_SUB_CONST) THEN
      ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN STRIP_TAC THEN
      ABBREV_TAC `c = curve_eval (k,l) (h:A->B) R t` THEN
      ABBREV_TAC `y = ring_sub l t ((h:A->B) c)` THEN
      ABBREV_TAC `n = curve_ord l R (f:B)` THEN
      MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                    `s:A->C`; `w:B->bool`; `r:B->C`; `y:B`; `--n:int`]
                        REGULAR_PROLONGATION_ZPOW) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ABBREV_TAC `z = group_zpow (unit_group l) (y:B) (--n)` THEN
      SUBGOAL_THEN `(f:B) IN ring_carrier l /\ ~(f = ring_0 l) /\
                    (z:B) IN ring_carrier l /\ ~(z = ring_0 l) /\
                    (r:B->C) f IN ring_carrier fb /\ r t IN ring_carrier fb`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "z" THEN
        ASM_SIMP_TAC[UNIT_GROUP_ZPOW_FIELD] THEN
        REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[subring_of; SUBSET];
          DISCH_TAC THEN UNDISCH_TAC `~((r:B->C) f = ring_0 fb)` THEN
          ASM_REWRITE_TAC[] THEN
          FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
          REWRITE_TAC[SUBRING_GENERATED];
          ASM_SMT_TAC[FUN_IN_IMAGE];
          ASM_SMT_TAC[FUN_IN_IMAGE]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(r:B->C) (ring_mul l f z) = ring_mul fb (r f) (r z)`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
        ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
        REWRITE_TAC[SUBRING_GENERATED] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `(r:B->C) z IN ring_carrier fb /\ ~(r z = ring_0 fb)`
      STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[UNIT_GROUP_ZPOW_FIELD]; ALL_TAC] THEN
      SUBGOAL_THEN `curve_ord fb x ((r:B->C) z) = --n * &1` ASSUME_TAC THENL
       [UNDISCH_TAC `curve_ord fb x ((r:B->C) t) = &1` THEN
        DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                       `I:C->C`; `x:C->bool`; `(r:B->C) t`; `--n:int`]
                      CURVE_ORD_ZPOW) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `curve_ord fb x (ring_mul fb ((r:B->C) f) (r z)) =
                    curve_ord fb x (r f) - n`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                       `I:C->C`; `x:C->bool`; `(r:B->C) f`; `(r:B->C) z`]
                      CURVE_ORD_MUL) THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhs(concl th) = `(r:B->C) z`))
          THEN
      ASM_SIMP_TAC[IN_SUBRING_MUL; FIELD_MUL_EQ_0] THEN
      SUBGOAL_THEN `!P'. P' IN dom
                         ==> curve_ord l P' (ring_mul l f z) =
                             curve_ord l P' f + --n * curve_ord l P' (y:B)`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `curve_place (k,l) (h:A->B) P'` ASSUME_TAC THENL
         [FIRST_ASSUM(MP_TAC o SPEC `P':B->bool` o CONJUNCT1 o
            GEN_REWRITE_RULE I [curve_annulus]) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `curve_ord l P' (z:B) = --n * curve_ord l P' y`
        ASSUME_TAC THENL
         [EXPAND_TAC "z" THEN MATCH_MP_TAC CURVE_ORD_ZPOW THEN
          MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P':B->bool`; `f:B`;
                       `z:B`] CURVE_ORD_MUL) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL [INT_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `P':B->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[INT_MUL_RZERO; INT_ADD_RID]) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field k /\ field (l:B ring) /\ (v:A->bool) subring_of k`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[field_extension; valuation_subring]) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[ISUM_CLAUSES; SUM_CLAUSES; NOT_IN_EMPTY] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
            REGULAR_PROLONGATION_NONZERO) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`;
        `fb:C ring`; `w:B->bool`; `r:B->C`; `x:C->bool`; `fb':D ring`;
        `w':B->bool`; `r':B->D`; `x':D->bool`; `f:B`; `c:A`]
            curve_annulus_attached_both_ord_zero) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN CONJ_TAC THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `R:B->bool` THEN X_GEN_TAC `Y':(B->bool)->bool` THEN
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [INSERT_SUBSET]) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
          REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:B->bool` (CONJUNCT1(funpow 4 CONJUNCT2 (GEN_REWRITE_RULE I
      [curve_annulus] (ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t,q)`)))))
          THEN
    MP_TAC(CONJUNCT1(CONJUNCT2 (GEN_REWRITE_RULE I
    [curve_annulus] (ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t,q)`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th))) THEN
    SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R t IN ring_carrier k`
    ASSUME_TAC THENL [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `dom:(B->bool)->bool`; `t:B`; `q:A`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `x:C->bool`; `R:B->bool`; `f:B`]
          curve_annulus_divide_param_sub_zpow) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
      `curve_eval (k,l) (h:A->B) R t`; `t:B`; `c:A`; `f:B`;
      `--(curve_ord l (R:B->bool) f)`] unit_group_zpow_scale_param_sub) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb':D ring`; `s':A->D`;
      `w':B->bool`; `r':B->D`; `x':D->bool`; `R:B->bool`;
      `ring_mul l (ring_inv l ((h:A->B) c)) f`;
      `--(curve_ord l (R:B->bool) f)`] curve_annulus_two_end_mul_zpow_unit) THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `c:A`;
      `curve_eval (k,l) (h:A->B) R t`; `curve_ord l (R:B->bool) f`]
      absolute_value_log_mul_zpow_neg) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ABBREV_TAC `g = ring_mul l f (group_zpow (unit_group l)
       (ring_sub l t ((h:A->B) (curve_eval (k,l) h R t)))
       (--(curve_ord l R f)))` THEN
    ABBREV_TAC `c1 = ring_mul k c (group_zpow (unit_group k)
       (ring_neg k (curve_eval (k,l) (h:A->B) R t)) (--(curve_ord l R f)))` THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!P. P IN dom /\ ~(P IN Y') ==> curve_ord l P (g:B) = &0`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      ASM_CASES_TAC `P:B->bool = R` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`g:B`; `c1:A`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!P. P IN Y' ==> curve_ord l P (g:B) = curve_ord l P f`
    ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[ISUM_CLAUSES; SUM_CLAUSES] THEN
    SUBGOAL_THEN
     `isum Y' (\P. curve_ord l P (f:B)) = isum Y' (\P. curve_ord l P g) /\
      sum Y' (\P. real_of_int(curve_ord l P f) *
                  log(mu(curve_eval (k,l) (h:A->B) P t))) =
      sum Y' (\P. real_of_int(curve_ord l P g) *
                  log(mu(curve_eval (k,l) h P t)))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL [MATCH_MP_TAC ISUM_EQ; MATCH_MP_TAC SUM_EQ] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [INT_ARITH_TAC; REAL_ARITH_TAC]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:C->bool`;
    `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`; `x':D->bool`]
    curve_annulus_attached_sum_ord_log_abv_induct) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC fl2 THEN EXISTS_TAC `t:B` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;

let CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV = prove
 (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
    cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
    f c.
     field_extension (k,l) h /\ valuation_subring k v /\
     curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
     (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     curve_annulus (k,l) h v (dom,t,q) /\
     curve_annulus (k,l) h v (dom,t',q) /\
     ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
     component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
     curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                            (cdom,nodes,pm) x /\
     component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
     curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                            (cdom',nodes',pm') x' /\
     (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
              ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
     f IN w /\ ~(r f = ring_0 fb) /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\
     ring_mul l (ring_inv l (h c)) f IN w' /\
     ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb')
     ==> FINITE {P | P IN dom /\ ~(curve_ord l P f = &0)} /\
         isum {P | P IN dom /\ ~(curve_ord l P f = &0)}
              (\P. curve_ord l P f) =
         curve_ord fb x (r f) +
         curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f)) /\
         sum {P | P IN dom /\ ~(curve_ord l P f = &0)}
             (\P. real_of_int(curve_ord l P f) *
                  log(mu(curve_eval (k,l) h P t))) =
         log(mu c) +
         real_of_int(curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f))) *
         log(mu q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [curve_annulus_attached]
    (ASSUME `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q) (fb,s) (w,r)
               (cdom,nodes,pm) (x:C->bool)`)) THEN
  STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [curve_annulus_attached]
    (ASSUME `curve_annulus_attached (k,l) (h:A->B) v (dom,t',q) (fb',s')
               (w',r') (cdom',nodes',pm') (x':D->bool)`)) THEN
  MP_TAC(GEN_REWRITE_RULE I [component_chart]
    (ASSUME `component_chart (k,l) (h:A->B) v (fb,s) (w,r)
               (cdom,nodes,(pm:(B->bool)->(C->bool)))`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(MP (SPEC `x:C->bool` (CONJUNCT1(funpow 3 CONJUNCT2 th)))
                  (ASSUME `(x:C->bool) IN nodes`))) THEN
  MP_TAC(GEN_REWRITE_RULE I [component_chart]
    (ASSUME `component_chart (k,l) (h:A->B) v (fb',s') (w',r')
               (cdom',nodes',(pm':(B->bool)->(D->bool)))`)) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(MP (SPEC `x':D->bool` (CONJUNCT1(funpow 3 CONJUNCT2 th)))
                  (ASSUME `(x':D->bool) IN nodes'`))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
        REGULAR_PROLONGATION_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {P:B->bool | P IN dom /\ ~(curve_ord l P (f:B) = &0)}`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `f:B` (GEN_REWRITE_RULE I [curve_has_principal_divisors]
      (ASSUME `curve_has_principal_divisors (k,l) (h:A->B)`))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT; SUBSET; IN_ELIM_THM; frag_support] THEN
    X_GEN_TAC `R:B->bool` THEN STRIP_TAC THEN
    MP_TAC(SPEC `R:B->bool` (CONJUNCT1(GEN_REWRITE_RULE I [curve_annulus]
      (ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t,(q:A))`)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(GEN_REWRITE_RULE I [curve_annulus]
    (ASSUME `curve_annulus (k,l) (h:A->B) v (dom,t',q)`)))) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
    `mu:A->real`; `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`;
    `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `x:C->bool`;
    `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`; `x':D->bool`]
    CURVE_ANNULUS_SUM_ORD_EQ_ORD_ADD_ORD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
    `{P:B->bool | P IN dom /\ ~(curve_ord l P (f:B) = &0)}`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`f:B`; `c:A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Units and circles of an annulus                                           *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_MAXIMAL_MUL = prove
 (`!k (v:A->bool) m p.
     valuation_subring k v /\ m IN v /\ ~(m = ring_0 k) /\
     ~(ring_inv k m IN v) /\ p IN v /\ ~(p = ring_0 k)
     ==> ring_mul k m p IN v /\ ~(ring_mul k m p = ring_0 k) /\
         ~(ring_inv k (ring_mul k m p) IN v)`,
  let fmz = prove
   (`!k x y:A. field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> ~(ring_mul k x y = ring_0 k)`,
    FIELD_TAC)
  and fim = prove
   (`!k x y:A. field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k)
               ==> ring_inv k x = ring_mul k y (ring_inv k (ring_mul k x y))`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ (v:A->bool) subring_of k`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `valuation_subring (k:A ring) (v:A->bool)` THEN
    SIMP_TAC[valuation_subring];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m:A) IN ring_carrier k /\ (p:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; fmz] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_inv k (m:A) IN v)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `m:A`; `p:A`] fim) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL]);;

let RING_PRODUCT_ZPOW_NONZERO = prove
 (`!k (f:C->A) (n:C->int) s.
     field k /\ FINITE s /\
     (!S. S IN s ==> f S IN ring_carrier k /\ ~(f S = ring_0 k))
     ==> ring_product k s (\S. group_zpow (unit_group k) (f S) (n S)) IN
         ring_carrier k /\
         ~(ring_product k s (\S. group_zpow (unit_group k) (f S) (n S)) =
           ring_0 k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_1; FIELD_NONTRIVIAL;
               FORALL_IN_INSERT] THEN
  ASM_SIMP_TAC[RING_MUL; UNIT_GROUP_ZPOW_FIELD; INTEGRAL_DOMAIN_MUL_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN]);;

let CURVE_ANNULUS_EVAL_SUB_CONST = prove
 (`!k l (h:A->B) v dom t q g a.
     field_extension (k,l) h /\ curve_annulus (k,l) h v (dom,t,q) /\
     g IN ring_carrier l /\ (!R. R IN dom ==> g IN R) /\ a IN ring_carrier k
     ==> ring_sub l g (h a) IN ring_carrier l /\
         !R. R IN dom
             ==> ring_sub l g (h a) IN R /\
                 curve_eval (k,l) h R (ring_sub l g (h a)) =
                 ring_sub k (curve_eval (k,l) h R g) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism (k,l) (h:A->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B) a IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RING_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `!P. P IN dom ==> curve_place (k,l) (h:A->B) P /\
                                 curve_place_degree (k,l) h P = 1`
  ASSUME_TAC THENL
   [UNDISCH_TAC `curve_annulus (k,l) (h:A->B) v (dom,t,q)` THEN
    REWRITE_TAC[curve_annulus] THEN SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `R:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(R:B->bool) subring_of l /\ (h:A->B) a IN R /\ (g:B) IN R`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[curve_place; valuation_subring]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_sub l (g:B) (h(a:A)) IN R` ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `curve_eval (k,l) (h:A->B) R g =
    ring_add k (curve_eval (k,l) h R (ring_sub l g (h a))) a`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
                   `ring_sub l (g:B) (h(a:A))`; `(h:A->B) a`]
                  CURVE_EVAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_add l (ring_sub l (g:B) (h(a:A))) (h a) = g`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:B ring`; `g:B`; `(h:A->B) a`]
       (RING_RULE `!r x y:B. x IN ring_carrier r /\ y IN ring_carrier r
                             ==> ring_add r (ring_sub r x y) y = x`)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[CURVE_EVAL_CONST]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `curve_eval (k,l) (h:A->B) R (ring_sub l g (h a))`; `a:A`]
    (RING_RULE `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
                          ==> ring_sub r (ring_add r x y) y = x`)) THEN
  ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* Same data as CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV with c IN v and f of  *)
(* order >= 0 on dom: a + a' >= 0; mu(f) <= 1 at every place of dom, and < 1 *)
(* when mu c < 1 or a + a' > 0; when mu c = 1 and a = a' = 0, f has order 0  *)
(* and mu(f) = 1 at every place of dom.                                      *)
let CURVE_ANNULUS_ATTACHED_ORD_ADD_NONNEG_ABV_LE_ONE =
  let an354_lt1 = prove
   (`!k (v:A->bool) (mu:A->real) m.
       field k /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       m IN ring_carrier k /\ ~(m = ring_0 k) /\ m IN v /\
       ~(ring_inv k m IN v)
       ==> &0 < mu m /\ mu m < &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `m:A`] ABSOLUTE_VALUE_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(mu:A->real) m <= &1 /\ ~(mu (ring_inv k m) <= &1) /\ &0 < mu m`
    MP_TAC THENL
     [ASM_MESON_TAC[RING_INV; ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(mu:A->real) m = &1` THEN
    ASM_REWRITE_TAC[REAL_INV_1; REAL_LE_REFL] THEN
    UNDISCH_TAC `~((mu:A->real) m = &1)` THEN REAL_ARITH_TAC) in
  let an354_nozero = prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
      cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
      g.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
       g IN w /\ ~(r g = ring_0 fb) /\ curve_ord fb x (r g) = &0 /\
       g IN w' /\ ~(r' g = ring_0 fb') /\
       (!Q. Q IN dom ==> &0 <= curve_ord l Q g)
       ==> !R. R IN dom ==> curve_ord l R g = &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
      regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [component_chart]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `g:B`]
      REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul l (ring_inv l ((h:A->B) (ring_1 k))) g = g`
    ASSUME_TAC THENL
     [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
      ASM_SIMP_TAC[RING_INV_1; RING_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(INST [`g:B`,`f:B`; `ring_1 k:A`,`c:A`]
      (SPEC_ALL CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV)) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN
      MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC
     `Z = {P | P IN (dom:(B->bool)->bool) /\ ~(curve_ord (l:B ring) P (g:B) =
       &0)}` THEN
    ABBREV_TAC `a' = curve_ord (fb':D ring) x' ((r':B->D) (g:B))` THEN
    STRIP_TAC THEN X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(R:B->bool) IN Z` ASSUME_TAC THENL
     [EXPAND_TAC "Z" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (mu:A->real) q` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN
      ASM_SMT_TAC[valuation_subring; subring_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN (dom:(B->bool)->bool)
          ==> log((mu:A->real) q) <
              log(mu(curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B)))`
    ASSUME_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN (v:A->bool) /\
        ~(curve_eval (k,l) h P t = ring_0 k) /\
        ?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
            q = ring_mul k (curve_eval (k,l) h P t) m`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
        REWRITE_TAC[curve_annulus] THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[RING_MUL_RZERO; valuation_subring; subring_of; SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN ring_carrier k /\
        (m:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `~((m:A) = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((q:A) = ring_0 k)` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `m:A`] an354_lt1)
        THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `&0 < (mu:A->real)(curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
      UNDISCH_TAC `(q:A) = ring_mul k (curve_eval (k,l) (h:A->B) P (t:B)) m`
        THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
      ASM_SIMP_TAC[LOG_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `y < &0 ==> x + y < x:real`) THEN
      MP_TAC(SPECL [`(mu:A->real) m`; `&1:real`] LOG_MONO_LT) THEN
      ASM_REWRITE_TAC[LOG_1; REAL_LT_01];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `real_of_int(isum (Z:(B->bool)->bool) (\P. curve_ord (l:B ring) P (g:B))) *
      log((mu:A->real) q) <
      sum Z (\P. real_of_int(curve_ord l P g) *
          log(mu(curve_eval (k:A ring,l) (h:A->B) P (t:B))))`
    MP_TAC THENL
     [REWRITE_TAC[int_isum] THEN BETA_TAC THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
      MATCH_MP_TAC SUM_LT_ALL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM int_of_num_th; GSYM int_lt] THEN
      MATCH_MP_TAC(INT_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x:int`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_ADD_LID] THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL; LOG_1] THEN REAL_ARITH_TAC)
      in
  let an354_res = prove
   (`!k l (h:A->B) v (fb:C ring) s w (r:B->C) b f.
       field_extension (k,l) h /\ regular_prolongation (k,l) h v (fb,s) (w,r) /\
       b IN ring_carrier k /\ b IN v /\ f IN w
       ==> ring_sub l (ring_mul l (h b) f) (ring_1 l) IN w /\
           r (ring_sub l (ring_mul l (h b) f) (ring_1 l)) =
           ring_sub fb (ring_mul fb (s b) (r f)) (ring_1 fb)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
      THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) b IN w` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l ((h:A->B) b) f IN w /\ ring_neg l (ring_1 l) IN w`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_MUL; IN_SUBRING_NEG; IN_SUBRING_1]; ALL_TAC] THEN
    REWRITE_TAC[ring_sub] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_ADD o
      check (fun th -> rand(concl th) = `r:B->C`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_NEG o
      check (fun th -> rand(concl th) = `r:B->C`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
      check (fun th -> rand(concl th) = `r:B->C`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_1 o
      check (fun th -> rand(concl th) = `r:B->C`)) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[SUBRING_GENERATED] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_1]) in
  let an354_s0 = prove
   (`!k l (h:A->B) v (fb:C ring) s w (r:B->C) z.
       field_extension (k,l) h /\ regular_prolongation (k,l) h v (fb,s) (w,r) /\
       z IN ring_carrier k /\ z IN v /\ ~(ring_inv k z IN v)
       ==> s z = ring_0 fb`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
     [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
    UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
    REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME `(z:A) IN v`)) THEN
    SUBGOAL_THEN `(h:A->B) z IN w` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]
      THEN
    ASM_SIMP_TAC[] THEN DISJ2_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`] FIELD_HOMOMORPHISM_INV)
      THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(z:A) IN ring_carrier k`))]) THEN
    ASM_MESON_TAC[RING_INV]) in
  let an354_fid2 = prove
   (`!l a b f:B. field l /\ a IN ring_carrier l /\ b IN ring_carrier l /\
       f IN ring_carrier l /\ ~(b = ring_0 l)
       ==> ring_mul l (ring_mul l a b) (ring_mul l (ring_inv l b) f) =
           ring_mul l a f`,
    FIELD_TAC) in
  let an354_le1 = prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
      cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
      f c.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
       f IN w /\ ~(r f = ring_0 fb) /\
       c IN ring_carrier k /\ ~(c = ring_0 k) /\ c IN v /\
       ring_mul l (ring_inv l (h c)) f IN w' /\
       ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\
       (!Q. Q IN dom ==> &0 <= curve_ord l Q f)
       ==> !R. R IN dom ==> mu(curve_eval (k,l) h R f) <= &1`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
      regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [component_chart]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
      REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!P. P IN dom ==> curve_place (k,l) (h:A->B) P /\
                                 curve_place_degree (k,l) h P = 1`
    ASSUME_TAC THENL
     [UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ &0 < (mu:A->real) c /\ mu c <= &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    ABBREV_TAC `e = curve_eval (k:A ring,l:B ring) (h:A->B) R (f:B)` THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(e:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `&1 < (mu:A->real) e` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `b = ring_inv k (e:A)` THEN
    SUBGOAL_THEN `(b:A) IN ring_carrier k /\ ~(b = ring_0 k) /\
                  ring_inv k b = e /\ (mu:A->real) b = inv(mu e)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0;
       ABSOLUTE_VALUE_INV] THEN
      ASM_SMT_TAC[RING_INV_INV; FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A->real) b < &1 /\ &0 < mu b` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LT_INV THEN UNDISCH_TAC `&1 < (mu:A->real) e` THEN
        REAL_ARITH_TAC];
      ALL_TAC] THEN
    ABBREV_TAC `bc = ring_mul k (b:A) c` THEN
    SUBGOAL_THEN `(bc:A) IN ring_carrier k /\ ~(bc = ring_0 k) /\
                  (mu:A->real) bc = mu b * mu c`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "bc" THEN ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0;
       ABSOLUTE_VALUE_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN ring_carrier k /\ ~(z = ring_0 k) /\ (mu:A->real) z < &1
            ==> z IN v /\ ~(ring_inv k z IN v)`
    ASSUME_TAC THENL
     [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < (mu:A->real) z` ASSUME_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_INV; REAL_LT_IMP_LE] THEN
      REWRITE_TAC[REAL_NOT_LE] THEN MATCH_MP_TAC REAL_INV_1_LT THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `((b:A) IN v /\ ~(ring_inv k b IN v)) /\
                  ((bc:A) IN v /\ ~(ring_inv k bc IN v))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(mu:A->real) b * &1` THEN
      ASM_REWRITE_TAC[REAL_MUL_RID] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) * (&1 - y) ==> x * y <= x`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_SUB_LE] THEN
        UNDISCH_TAC `&1 < (mu:A->real) e` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ABBREV_TAC `g = ring_sub l (ring_mul l ((h:A->B) b) f) (ring_1 l)` THEN
    SUBGOAL_THEN `(h:A->B) b IN ring_carrier l /\ h c IN ring_carrier l /\
                  h bc IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((c:A) = ring_0 k)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l ((h:A->B) b) f =
                  ring_mul l (h bc) (ring_mul l (ring_inv l (h c)) f)`
    ASSUME_TAC THENL
     [EXPAND_TAC "bc" THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
        check (fun th -> rand(concl th) = `h:A->B`)) THEN
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC an354_fid2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `b:A`; `f:B`] an354_res)
                     THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D ring`;
                   `s':A->D`; `w':B->bool`; `r':B->D`; `bc:A`;
                   `ring_mul l (ring_inv l ((h:A->B) c)) f`] an354_res) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `b:A`] an354_s0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D ring`;
                   `s':A->D`; `w':B->bool`; `r':B->D`; `bc:A`] an354_s0) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(r:B->C) f IN ring_carrier fb /\
                  (r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f) IN
                  ring_carrier fb'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`;
        UNDISCH_TAC
         `regular_prolongation (k,l) (h:A->B) v (fb':D ring,s') (w',r')`] THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN w' /\ (r':B->D) g = ring_neg fb' (ring_1 fb') /\
                  (r:B->C) g = ring_neg fb (ring_1 fb)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN ONCE_ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(r:B->C) g = ring_sub fb (ring_mul fb ((s:A->C) b) (r f))
        (ring_1 fb)` THEN
      EXPAND_TAC "g" THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_LZERO; RING_1]
        THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `g = ring_sub l (ring_mul l ((h:A->B) bc)
                      (ring_mul l (ring_inv l (h c)) f)) (ring_1 l)`
      SUBST1_TAC THENL
       [EXPAND_TAC "g" THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_LZERO; RING_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I x`
    ASSUME_TAC THENL
     [MP_TAC(GEN_REWRITE_RULE I [component_chart]
        (ASSUME `component_chart (k,l) (h:A->B) v (fb,s) (w,r)
                   (cdom,nodes,(pm:(B->bool)->(C->bool)))`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q) (fb,s)
                     (w,r) (cdom,nodes,pm) (x:C->bool)` THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_annulus_attached]);
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 fb = ring_0 (fb:C ring)) /\
                  ~(ring_1 fb' = ring_0 (fb':D ring))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [UNDISCH_TAC `~((r:B->C) f = ring_0 fb)` THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`fb:C ring`; `(r:B->C) f`] RING_MUL_LID) THEN
        MP_TAC(ISPECL [`fb:C ring`; `(r:B->C) f`] RING_MUL_LZERO);
        UNDISCH_TAC `~((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f) =
                       ring_0 fb')` THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`fb':D ring`;
          `(r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)`] RING_MUL_LID)
            THEN
        MP_TAC(ISPECL [`fb':D ring`;
          `(r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)`] RING_MUL_LZERO)]
      THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) b = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((b:A) = ring_0 k)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!Q. Q IN dom ==> ring_mul l ((h:A->B) b) f IN Q /\
                                   curve_eval (k,l) h Q (ring_mul l (h b) f) =
                                   ring_mul k b (curve_eval (k,l) h Q f)`
    ASSUME_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q /\
                    curve_place_degree (k,l) h Q = 1 /\
                    &0 <= curve_ord l Q f` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) b IN Q /\ (f:B) IN Q` STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `(h:A->B) b`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `f:B`]
          CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `b:A`]
          CURVE_ORD_CONST) THEN
        ASM_SIMP_TAC[INT_LE_REFL];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `ring_mul l ((h:A->B) b) f`]
          CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `(h:A->B) b`; `f:B`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `b:A`]
          CURVE_ORD_CONST) THEN
        ASM_SIMP_TAC[RING_MUL; INT_ADD_LID];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `(h:A->B) b`; `f:B`] CURVE_EVAL_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `b:A`]
          CURVE_EVAL_CONST) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `dom:(B->bool)->bool`; `t:B`; `q:A`; `ring_mul l ((h:A->B) b) f`;
      `ring_1 k:A`] CURVE_ANNULUS_EVAL_SUB_CONST) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `g:B`]
      REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!Q. Q IN dom ==> &0 <= curve_ord l Q (g:B)` ASSUME_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_ord fb x (ring_neg fb (ring_1 fb:C)) = &0` ASSUME_TAC
    THENL
     [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                     `I:C->C`; `x:C->bool`; `ring_1 fb:C`] CURVE_ORD_NEG) THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
                     `I:C->C`; `x:C->bool`] CURVE_ORD_1) THEN
      ASM_SIMP_TAC[RING_1];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `(r:B->C) g = ring_sub fb (ring_mul fb ((s:A->C) b) (r f))
                                   (ring_1 fb)`
      then ALL_TAC else failwith "keep") THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
      `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
      `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
      `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
      `g:B`] an354_nozero) THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0; RING_1] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g:B`]
      CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~((g:B) = ring_0 l)` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_MUL_LZERO; RING_SUB_LZERO; RING_NEG_EQ_0; RING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (b:A) e = ring_1 k` SUBST1_TAC THENL
     [EXPAND_TAC "b" THEN ASM_SIMP_TAC[FIELD_MUL_LINV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN INT_ARITH_TAC) in
  let an355_sx = prove
   (`!k l (h:A->B) v (fb:C ring) s w (r:B->C) x z.
       field_extension (k,l) h /\ valuation_subring k v /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       curve_place (subfield_generated fb (IMAGE s v),fb) I x /\ z IN v
       ==> s z IN ring_carrier fb /\ s z IN x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(z:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C) z IN ring_carrier fb` ASSUME_TAC THENL
     [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`
       THEN
      REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o C MATCH_MP (ASSUME `(z:A) IN v`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I x`
      THEN
    REWRITE_TAC[curve_place] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2)
      THEN
    REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`fb:C ring`; `IMAGE (s:A->C) v`]
      SUBFIELD_GENERATED_SUBSET_CARRIER) THEN
    REWRITE_TAC[SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE]) in
  let an355_logt = prove
   (`!k l (h:A->B) v (mu:A->real) dom t q.
       field_extension (k,l) h /\ valuation_subring k v /\ absolute_value k mu
         /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k)
       ==> &0 < mu q /\
           !P. P IN dom
               ==> log(mu q) < log(mu(curve_eval (k,l) h P t)) /\
                   log(mu(curve_eval (k,l) h P t)) < &0`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    SUBGOAL_THEN `&0 < (mu:A->real) q` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN
      ASM_SMT_TAC[valuation_subring; subring_of; SUBSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN (v:A->bool) /\
      ~(curve_eval (k,l) h P t = ring_0 k) /\
      ~(ring_inv k (curve_eval (k,l) h P t) IN v) /\
      ?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
          q = ring_mul k (curve_eval (k,l) h P t) m`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                    (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN ASM_SMT_TAC[];
      ASM_SMT_TAC[RING_MUL_RZERO; valuation_subring; subring_of; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN ring_carrier k /\
      (m:A) IN ring_carrier k`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~((m:A) = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((q:A) = ring_0 k)` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `m:A`] an354_lt1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&0 < (mu:A->real)(curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`;
                   `curve_eval (k,l) (h:A->B) P (t:B)`] an354_lt1) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [UNDISCH_TAC `(q:A) = ring_mul k (curve_eval (k,l) (h:A->B) P (t:B)) m`
       THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
      ASM_SIMP_TAC[LOG_MUL] THEN
      MATCH_MP_TAC(REAL_ARITH `y < &0 ==> x + y < x:real`) THEN
      MP_TAC(SPECL [`(mu:A->real) m`; `&1:real`] LOG_MONO_LT) THEN
      ASM_REWRITE_TAC[LOG_1; REAL_LT_01];
      MP_TAC(SPECL [`(mu:A->real)(curve_eval (k,l) (h:A->B) P (t:B))`;
        `&1:real`]
        LOG_MONO_LT) THEN
      ASM_REWRITE_TAC[LOG_1; REAL_LT_01]]) in
  let an355_sums = prove
   (`!Z (n:X->int) (u:X->real) lq.
       FINITE Z /\ (!P. P IN Z ==> &0 < n P) /\
       (!P. P IN Z ==> lq < u P /\ u P < &0)
       ==> real_of_int(isum Z n) * lq <= sum Z (\P. real_of_int(n P) * u P) /\
           sum Z (\P. real_of_int(n P) * u P) <= &0 /\
           (~(Z = {})
            ==> real_of_int(isum Z n) * lq < sum Z (\P. real_of_int(n P) * u P)
              /\
                sum Z (\P. real_of_int(n P) * u P) < &0) /\
           (Z = {} ==> isum Z n = &0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!P:X. P IN Z ==> &0 < real_of_int(n P)` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM int_of_num_th; GSYM int_lt] THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[int_isum] THEN REWRITE_TAC[GSYM SUM_RMUL] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      GEN_REWRITE_TAC RAND_CONV [GSYM(ISPEC `Z:X->bool` SUM_0)] THEN
      MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) * --y ==> x * y <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `&0 <= --(y:real) <=> y <= &0`];
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LT_ALL THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC
         THEN
        BETA_TAC THEN MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[];
        GEN_REWRITE_TAC RAND_CONV [GSYM(ISPEC `Z:X->bool` SUM_0)] THEN
        MATCH_MP_TAC SUM_LT_ALL THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `&0 < (x:real) * --y ==> x * y < &0`) THEN
        MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < --(y:real) <=> y < &0`]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ISUM_CLAUSES]]) in
  let an355_apos = prove
   (`!(a:int) (a':int) (i:int) (E:bool) (S:real) (lc:real) (lq:real).
       lq < &0 /\ lc <= &0 /\ (lc < &0 \/ &0 < a + a') /\ i = a + a' /\
       S = lc + real_of_int a' * lq /\
       (E ==> i = &0 /\ S = &0) /\ (~E ==> real_of_int i * lq < S)
       ==> &0 < a`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `real_of_int (a:int) * (lq:real) < &0` MP_TAC THENL
     [ASM_CASES_TAC `E:bool` THENL
       [UNDISCH_TAC `E ==> (i:int) = &0 /\ (S:real) = &0` THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `real_of_int (a:int) + real_of_int a' = &0` ASSUME_TAC
          THENL
         [REWRITE_TAC[GSYM int_add_th; GSYM int_of_num_th; GSYM int_eq] THEN
          ASM_MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(lc:real) < &0` ASSUME_TAC THENL
         [FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (is_disj o concl)) THEN
          REWRITE_TAC[] THEN
          UNDISCH_TAC `(i:int) = a + a'` THEN ASM_REWRITE_TAC[] THEN
          DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[INT_LT_REFL];
          ALL_TAC] THEN
        SUBGOAL_THEN `real_of_int (a:int) * (lq:real) + real_of_int a' * lq =
          &0`
        MP_TAC THENL
         [UNDISCH_TAC `real_of_int (a:int) + real_of_int a' = &0` THEN
          CONV_TAC REAL_RING;
          ALL_TAC] THEN
        ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `~E ==> real_of_int (i:int) * (lq:real) < S` THEN
        ASM_REWRITE_TAC[int_add_th; REAL_ADD_RDISTRIB] THEN
        UNDISCH_TAC `(lc:real) <= &0` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= --real_of_int (a:int) * --(lq:real)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      UNDISCH_TAC `(lq:real) < &0` THEN
      UNDISCH_TAC `(a:int) <= &0` THEN
      REWRITE_TAC[int_le; int_of_num_th] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_NEG_MUL2] THEN
    UNDISCH_TAC `real_of_int (a:int) * (lq:real) < &0` THEN REAL_ARITH_TAC) in
  let an355_rg = prove
   (`!(K:C ring) (fb:C ring) x u.
       curve_place (K,fb) I x /\ u IN ring_carrier fb /\
       ~(ring_1 fb = ring_0 fb) /\
       (u = ring_0 fb \/ &0 < curve_ord fb x u)
       ==> ~(ring_sub fb u (ring_1 fb) = ring_0 fb) /\
           curve_ord fb x (ring_sub fb u (ring_1 fb)) = &0`,
    REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `curve_ord fb x (ring_neg fb (ring_1 fb:C)) = &0 /\
                  curve_ord fb x (ring_1 fb:C) = &0 /\
                  ~(ring_neg fb (ring_1 fb) = ring_0 fb) /\
                  ring_neg fb (ring_1 fb) IN ring_carrier fb`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`K:C ring`; `fb:C ring`; `I:C->C`; `x:C->bool`;
                     `ring_1 fb:C`] CURVE_ORD_NEG) THEN
      MP_TAC(ISPECL [`K:C ring`; `fb:C ring`; `I:C->C`; `x:C->bool`]
        CURVE_ORD_1) THEN
      ASM_SIMP_TAC[RING_1; RING_NEG; RING_NEG_EQ_0];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1] THEN DISCH_TAC THEN
      UNDISCH_TAC `(u:C) = ring_0 fb \/ &0 < curve_ord fb x u` THEN
      ASM_REWRITE_TAC[INT_LT_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub fb u (ring_1 fb) =
                  ring_add fb (ring_neg fb (ring_1 fb)) (u:C)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
      ASM_SIMP_TAC[RING_NEG; RING_1];
      ALL_TAC] THEN
    ASM_CASES_TAC `u:C = ring_0 fb` THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord fb x (u:C)` ASSUME_TAC THENL
     [UNDISCH_TAC `(u:C) = ring_0 fb \/ &0 < curve_ord fb x u` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:C ring`; `fb:C ring`; `I:C->C`; `x:C->bool`;
                   `ring_neg fb (ring_1 fb):C`; `u:C`] CURVE_ORD_ADD_STRICT)
                     THEN
    ASM_REWRITE_TAC[]) in
  let an355_core = prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
      cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
      f b g R.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
       f IN w /\ ~(r f = ring_0 fb) /\ (!Q. Q IN dom ==> &0 <= curve_ord l Q f)
         /\
       b IN ring_carrier k /\ ~(b = ring_0 k) /\
       ring_sub l (ring_mul l (h b) f) (ring_1 l) = g /\
       g IN w /\ ~(r g = ring_0 fb) /\ curve_ord fb x (r g) = &0 /\
       g IN w' /\ ~(r' g = ring_0 fb') /\
       R IN dom /\ ring_mul k b (curve_eval (k,l) h R f) = ring_1 k
       ==> F`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
      regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [component_chart]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
      REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `g:B`]
      REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!P. P IN dom ==> curve_place (k,l) (h:A->B) P /\
                                 curve_place_degree (k,l) h P = 1`
    ASSUME_TAC THENL
     [UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) b IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) b = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((b:A) = ring_0 k)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!Q. Q IN dom ==> ring_mul l ((h:A->B) b) f IN Q /\
                                   curve_eval (k,l) h Q (ring_mul l (h b) f) =
                                   ring_mul k b (curve_eval (k,l) h Q f)`
    ASSUME_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q /\
                    curve_place_degree (k,l) h Q = 1 /\
                    &0 <= curve_ord l Q f` STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) b IN Q /\ (f:B) IN Q` STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `(h:A->B) b`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `f:B`]
          CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `b:A`]
          CURVE_ORD_CONST) THEN
        ASM_SIMP_TAC[INT_LE_REFL];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `ring_mul l ((h:A->B) b) f`]
          CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `(h:A->B) b`; `f:B`] CURVE_ORD_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `b:A`]
          CURVE_ORD_CONST) THEN
        ASM_SIMP_TAC[RING_MUL; INT_ADD_LID];
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                       `(h:A->B) b`; `f:B`] CURVE_EVAL_MUL) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `b:A`]
          CURVE_EVAL_CONST) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
      `dom:(B->bool)->bool`; `t:B`; `q:A`; `ring_mul l ((h:A->B) b) f`;
      `ring_1 k:A`] CURVE_ANNULUS_EVAL_SUB_CONST) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1 th]) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!Q. Q IN dom ==> &0 <= curve_ord l Q (g:B)` ASSUME_TAC THENL
     [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
        CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
      `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
      `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
      `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
      `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
      `g:B`] an354_nozero) THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `g:B`]
      CURVE_EVAL_EQ_0) THEN
    ASM_SIMP_TAC[] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1] THEN INT_ARITH_TAC) in
  let an355_lt1s = prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
      cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
      f c.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
       f IN w /\ ~(r f = ring_0 fb) /\
       c IN ring_carrier k /\ ~(c = ring_0 k) /\ c IN v /\
       ring_mul l (ring_inv l (h c)) f IN w' /\
       ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\
       (!Q. Q IN dom ==> &0 <= curve_ord l Q f)
       ==> (mu c < &1 \/
            &0 < curve_ord fb x (r f) +
                 curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f)))
           ==> !R. R IN dom ==> mu(curve_eval (k,l) h R f) < &1`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN X_GEN_TAC `R:B->bool` THEN
    DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    SUBGOAL_THEN
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
      regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [component_chart]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
      REGULAR_PROLONGATION_NONZERO) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!P. P IN dom ==> curve_place (k,l) (h:A->B) P /\
                                 curve_place_degree (k,l) h P = 1`
    ASSUME_TAC THENL
     [UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
      REWRITE_TAC[curve_annulus] THEN SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(c:A) IN ring_carrier k /\ &0 < (mu:A->real) c /\ mu c <= &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
    ABBREV_TAC `e = curve_eval (k:A ring,l:B ring) (h:A->B) R (f:B)` THEN
    SUBGOAL_THEN `(e:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC]) THEN
  (MP_TAC(SPEC_ALL an354_le1) THEN ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC] THEN
    REWRITE_TAC[REAL_LT_LE] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `~(e:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(mu:A->real) e = &1` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC; ALL_TAC]) THEN
  (ABBREV_TAC `b = ring_inv k (e:A)`) THEN
  (SUBGOAL_THEN `(b:A) IN ring_carrier k /\ ~(b = ring_0 k) /\
                  ring_inv k b = e /\ (mu:A->real) b = inv(mu e)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN
      ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; ABSOLUTE_VALUE_INV] THEN
      ASM_SMT_TAC[RING_INV_INV; FIELD_UNIT];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `(mu:A->real) b = &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_INV_1]; ALL_TAC]) THEN
  (ABBREV_TAC `bc = ring_mul k (b:A) c`) THEN
  (SUBGOAL_THEN `(bc:A) IN ring_carrier k /\ ~(bc = ring_0 k) /\
                  (mu:A->real) bc = mu c`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "bc" THEN
      ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0; ABSOLUTE_VALUE_MUL; REAL_MUL_LID]
        THEN
      REWRITE_TAC[REAL_INV_1; REAL_MUL_LID];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `(b:A) IN v /\ (bc:A) IN v` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_REFL] THEN REWRITE_TAC[REAL_INV_1; REAL_LE_REFL];
      ALL_TAC]) THEN
  (ABBREV_TAC `g = ring_sub l (ring_mul l ((h:A->B) b) f) (ring_1 l)`) THEN
  (SUBGOAL_THEN `(h:A->B) b IN ring_carrier l /\ h c IN ring_carrier l /\
                  h bc IN ring_carrier l`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_EXTENSION_IMP_SUBSET) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((c:A) = ring_0 k)` THEN REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
      REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0] THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]);
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l ((h:A->B) b) f =
                  ring_mul l (h bc) (ring_mul l (ring_inv l (h c)) f)`
    ASSUME_TAC THENL
     [EXPAND_TAC "bc" THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_MUL o
        check (fun th -> rand(concl th) = `h:A->B`)) THEN
      ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC an354_fid2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `b:A`; `f:B`] an354_res)
                     THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D ring`;
                   `s':A->D`; `w':B->bool`; `r':B->D`; `bc:A`;
                   `ring_mul l (ring_inv l ((h:A->B) c)) f`] an354_res) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC)) THEN
  (SUBGOAL_THEN `(r:B->C) f IN ring_carrier fb /\
                  (r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f) IN
                  ring_carrier fb'`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`;
        UNDISCH_TAC
         `regular_prolongation (k,l) (h:A->B) v (fb':D ring,s') (w',r')`] THEN
      REWRITE_TAC[regular_prolongation] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `(g:B) IN w' /\
                  (r':B->D) g =
                  ring_sub fb' (ring_mul fb' ((s':A->D) bc)
                    (r' (ring_mul l (ring_inv l ((h:A->B) c)) f))) (ring_1 fb')`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `g = ring_sub l (ring_mul l ((h:A->B) bc)
                      (ring_mul l (ring_inv l (h c)) f)) (ring_1 l)`
      SUBST1_TAC THENL
       [EXPAND_TAC "g" THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC]) THEN
  (MP_TAC(SPEC_ALL CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `Z = {P | P IN (dom:(B->bool)->bool) /\
                         ~(curve_ord (l:B ring) P (f:B) = &0)}` THEN
    STRIP_TAC) THEN
  (MP_TAC(BETA_RULE(ISPECL [`Z:(B->bool)->bool`;
      `\P. curve_ord (l:B ring) P (f:B)`;
      `\P. log((mu:A->real)(curve_eval (k,l) (h:A->B) P (t:B)))`;
      `log((mu:A->real) q)`] an355_sums)) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
       `mu:A->real`;
                     `dom:(B->bool)->bool`; `t:B`; `q:A`] an355_logt) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THENL
       [MATCH_MP_TAC(INT_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x:int`) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    STRIP_TAC) THEN
  (SUBGOAL_THEN `&0 < curve_ord fb x ((r:B->C) f)` ASSUME_TAC THENL
    [MATCH_MP_TAC(ISPECL
      [`curve_ord fb x ((r:B->C) f)`;
       `curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))`;
       `isum Z (\P. curve_ord (l:B ring) P (f:B))`; `Z:(B->bool)->bool = {}`;
       `sum Z (\P. real_of_int(curve_ord (l:B ring) P (f:B)) *
                   log((mu:A->real)(curve_eval (k,l) (h:A->B) P (t:B))))`;
       `log((mu:A->real) c)`; `log((mu:A->real) q)`] an355_apos) THEN
     REPEAT CONJ_TAC THENL
      [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `mu:A->real`;
                      `dom:(B->bool)->bool`; `t:B`; `q:A`] an355_logt) THEN
       ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `R:B->bool` o CONJUNCT2)
         THEN
       ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
       MP_TAC(SPECL [`(mu:A->real) c`; `&1:real`] LOG_MONO_LE) THEN
       ASM_REWRITE_TAC[LOG_1; REAL_LT_01];
       MP_TAC(SPECL [`(mu:A->real) c`; `&1:real`] LOG_MONO_LT) THEN
       ASM_REWRITE_TAC[LOG_1; REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
       ASM_REWRITE_TAC[];
       ASM_REWRITE_TAC[];
       ASM_REWRITE_TAC[];
       DISCH_TAC THEN ASM_REWRITE_TAC[SUM_CLAUSES; ISUM_CLAUSES] THEN
       FIRST_X_ASSUM(SUBST_ALL_TAC o
       check (fun th -> concl th = `Z:(B->bool)->bool = {}`)) THEN
     RULE_ASSUM_TAC(REWRITE_RULE[SUM_CLAUSES; ISUM_CLAUSES]) THEN
     ASM_REWRITE_TAC[];
       ASM_SIMP_TAC[]];
     ALL_TAC]) THEN
  (SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I x`
    ASSUME_TAC THENL
     [MP_TAC(GEN_REWRITE_RULE I [component_chart]
        (ASSUME `component_chart (k,l) (h:A->B) v (fb,s) (w,r)
                   (cdom,nodes,(pm:(B->bool)->(C->bool)))`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q) (fb,s)
                     (w,r) (cdom,nodes,pm) (x:C->bool)` THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_annulus_attached]);
      ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 fb = ring_0 (fb:C ring)) /\
                  ~(ring_1 fb' = ring_0 (fb':D ring))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [UNDISCH_TAC `~((r:B->C) f = ring_0 fb)` THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`fb:C ring`; `(r:B->C) f`] RING_MUL_LID) THEN
        MP_TAC(ISPECL [`fb:C ring`; `(r:B->C) f`] RING_MUL_LZERO);
        UNDISCH_TAC `~((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f) =
                       ring_0 fb')` THEN REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`fb':D ring`;
          `(r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)`] RING_MUL_LID)
            THEN
        MP_TAC(ISPECL [`fb':D ring`;
          `(r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)`] RING_MUL_LZERO)]
      THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`; `x:C->bool`; `b:A`]
       an355_sx) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((r:B->C) g = ring_0 fb) /\ curve_ord fb x (r g) = &0`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`;
        `fb:C ring`; `x:C->bool`; `ring_mul fb ((s:A->C) b) ((r:B->C) f)`]
          an355_rg) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      ASM_CASES_TAC `(s:A->C) b = ring_0 fb` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN DISJ2_TAC THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `x:C->bool`; `(s:A->C) b`; `(r:B->C) f`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
        `I:C->C`; `x:C->bool`; `(s:A->C) b`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `&0 < curve_ord fb x ((r:B->C) f)` THEN INT_ARITH_TAC;
      ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D ring`;
                   `s':A->D`; `w':B->bool`; `r':B->D`; `x':D->bool`; `bc:A`]
       an355_sx) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((r':B->D) g = ring_0 fb')` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_1] THEN
      DISCH_TAC THEN
  (SUBGOAL_THEN
     `curve_place (subfield_generated fb' (IMAGE (s':A->D) v),fb') I x'`
    ASSUME_TAC THENL
     [MP_TAC(GEN_REWRITE_RULE I [component_chart]
        (ASSUME `component_chart (k,l) (h:A->B) v (fb',s') (w',r')
                   (cdom',nodes',(pm':(B->bool)->(D->bool)))`)) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t',q) (fb',s')
                     (w',r') (cdom',nodes',pm') (x':D->bool)` THEN
      DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [curve_annulus_attached]);
      ALL_TAC] THEN
    UNDISCH_TAC `curve_place (subfield_generated fb' (IMAGE (s':A->D) v),fb') I
      x'
                 ==> (s':A->D) bc IN ring_carrier fb' /\ s' bc IN x'` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul fb' ((s':A->D) bc)
        ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)) = ring_1 fb'`
    ASSUME_TAC THENL
     [UNDISCH_TAC `ring_sub fb' (ring_mul fb' ((s':A->D) bc)
        ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))) (ring_1 fb') =
        ring_0 fb'` THEN
      ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_1];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `~((s':A->D) bc = ring_0 fb')` ASSUME_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `ring_mul fb' ((s':A->D) bc)
        ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)) = ring_1 fb'` THEN
      ASM_SIMP_TAC[RING_MUL_LZERO] THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `ring_inv k (bc:A) IN v` ASSUME_TAC THENL
     [ASM_CASES_TAC `ring_inv k (bc:A) IN v` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D
        ring`;
                     `s':A->D`; `w':B->bool`; `r':B->D`; `bc:A`] an354_s0) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `(mu:A->real) c = &1` ASSUME_TAC THENL
     [MP_TAC(ISPEC `ring_inv k (bc:A)`
        (ASSUME `!a. a IN ring_carrier k ==> (a IN v <=> (mu:A->real) a <=
          &1)`)) THEN
      ASM_SIMP_TAC[RING_INV] THEN
      MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `bc:A`] ABSOLUTE_VALUE_INV) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
      ASM_CASES_TAC `(mu:A->real) c < &1` THENL
       [MP_TAC(ISPEC `(mu:A->real) c` REAL_INV_1_LT) THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `inv((mu:A->real) c) <= &1` THEN REAL_ARITH_TAC;
        UNDISCH_TAC `(mu:A->real) c <= &1` THEN
        UNDISCH_TAC `~((mu:A->real) c < &1)` THEN REAL_ARITH_TAC];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `&0 < curve_ord fb x ((r:B->C) f) +
        curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))`
     ASSUME_TAC THENL
     [UNDISCH_TAC `(mu:A->real) c < &1 \/ &0 < curve_ord fb x ((r:B->C) f) +
        curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))`
          THEN
      ASM_REWRITE_TAC[REAL_LT_REFL];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `curve_ord fb' x'
        ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)) <= &0`
     ASSUME_TAC THENL
     [MP_TAC(ISPECL [`subfield_generated fb' (IMAGE (s':A->D) v)`; `fb':D ring`;
        `I:D->D`; `x':D->bool`; `(s':A->D) bc`;
        `(r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)`] CURVE_ORD_MUL)
          THEN
      MP_TAC(ISPECL [`subfield_generated fb' (IMAGE (s':A->D) v)`; `fb':D ring`;
        `I:D->D`; `x':D->bool`] CURVE_ORD_1) THEN
      MP_TAC(ISPECL [`subfield_generated fb' (IMAGE (s':A->D) v)`; `fb':D ring`;
        `I:D->D`; `x':D->bool`; `(s':A->D) bc`] CURVE_PLACE_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC]) THEN
  (SUBGOAL_THEN `~(Z:(B->bool)->bool = {})` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(MP (ASSUME `Z:(B->bool)->bool = {} ==>
                         isum Z (\P. curve_ord l P (f:B)) = &0`)
                (ASSUME `Z:(B->bool)->bool = {}`)) THEN
      REWRITE_TAC[ASSUME `isum Z (\P. curve_ord l P (f:B)) =
        curve_ord fb x ((r:B->C) f) +
        curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))`]
          THEN
      UNDISCH_TAC `&0 < curve_ord fb x ((r:B->C) f) +
        curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))`
          THEN
      INT_ARITH_TAC;
      ALL_TAC]) THEN
  (SUBGOAL_THEN `log((mu:A->real) q) < &0` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
       `mu:A->real`;
                     `dom:(B->bool)->bool`; `t:B`; `q:A`] an355_logt) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `R:B->bool` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= real_of_int (curve_ord fb' x'
        ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))) * log((mu:A->real)
          q)`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_NEG_MUL2] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_NEG_GE0] THEN CONJ_TAC THENL
       [MP_TAC(ASSUME `curve_ord fb' x'
          ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)) <= &0`) THEN
        REWRITE_TAC[int_le; int_of_num_th];
        UNDISCH_TAC `log((mu:A->real) q) < &0` THEN REAL_ARITH_TAC];
      ALL_TAC]) THEN
  (FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `~(Z:(B->bool)->bool = {})`)) THEN
    FIRST_ASSUM(fun th -> if is_eq(concl th) &&
        can (term_match [] `sum (Z:(B->bool)->bool) (u:(B->bool)->real)`)
            (lhs(concl th)) then REWRITE_TAC[th] else failwith "no") THEN
    REWRITE_TAC[ASSUME `(mu:A->real) c = &1`; LOG_1] THEN
    MP_TAC(ASSUME `&0 <= real_of_int (curve_ord fb' x'
        ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f))) * log((mu:A->real)
          q)`) THEN
    REAL_ARITH_TAC);
  (FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `(r:B->C) g`
                              then ALL_TAC else failwith "keep") THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `(r':B->D) g`
                              then ALL_TAC else failwith "keep") THEN
    SUBGOAL_THEN `?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
       ~((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t) =
         mu(curve_eval (k,l) h Q2 t))` ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (b:A) e = ring_1 k` ASSUME_TAC THENL
     [EXPAND_TAC "b" THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (MP_TAC(SPEC_ALL an355_core) THEN ASM_REWRITE_TAC[])])) in
  let an356_eq1 = prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
      cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
      f c.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
       f IN w /\ ~(r f = ring_0 fb) /\
       c IN ring_carrier k /\ ~(c = ring_0 k) /\ c IN v /\
       ring_mul l (ring_inv l (h c)) f IN w' /\
       ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\
       (!Q. Q IN dom ==> &0 <= curve_ord l Q f)
       ==> mu c = &1 /\ curve_ord fb x (r f) = &0 /\
           curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f)) = &0
           ==> !R. R IN dom
                   ==> curve_ord l R f = &0 /\ mu(curve_eval (k,l) h R f) = &1`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    MP_TAC(SPEC_ALL CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `Z = {P | P IN (dom:(B->bool)->bool) /\
                         ~(curve_ord (l:B ring) P (f:B) = &0)}` THEN
    STRIP_TAC) THEN
  (MP_TAC(BETA_RULE(ISPECL [`Z:(B->bool)->bool`;
      `\P. curve_ord (l:B ring) P (f:B)`;
      `\P. log((mu:A->real)(curve_eval (k,l) (h:A->B) P (t:B)))`;
      `log((mu:A->real) q)`] an355_sums)) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
       `mu:A->real`;
                     `dom:(B->bool)->bool`; `t:B`; `q:A`] an355_logt) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      EXPAND_TAC "Z" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THEN
      X_GEN_TAC `P:B->bool` THEN STRIP_TAC THENL
       [MATCH_MP_TAC(INT_ARITH `&0 <= x /\ ~(x = &0) ==> &0 < x:int`) THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    STRIP_TAC) THEN
  (SUBGOAL_THEN `Z:(B->bool)->bool = {}` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `~(Z:(B->bool)->bool = {})`)) THEN
      FIRST_ASSUM(fun th -> if is_eq(concl th) &&
        can (term_match [] `sum (Z:(B->bool)->bool) (u:(B->bool)->real)`)
            (lhs(concl th)) then REWRITE_TAC[th] else failwith "no") THEN
      REWRITE_TAC[ASSUME `(mu:A->real) c = &1`; LOG_1;
        ASSUME `curve_ord fb' x'
          ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) c)) f)) = &0`;
        int_of_num_th; REAL_MUL_LZERO; REAL_ADD_LID] THEN
      REAL_ARITH_TAC;
      ALL_TAC]) THEN
  (SUBGOAL_THEN `!P. P IN dom ==> curve_ord (l:B ring) P (f:B) = &0`
     ASSUME_TAC THENL
     [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      UNDISCH_TAC `Z:(B->bool)->bool = {}` THEN EXPAND_TAC "Z" THEN
      REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `P:B->bool`) THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R f IN v /\
                  ~(curve_eval (k,l) h R f = ring_0 k) /\
                  ring_inv k (curve_eval (k,l) h R f) IN v` STRIP_ASSUME_TAC
                    THENL
     [UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q) (fb,s)
                     (w,r) (cdom,nodes,pm) (x:C->bool)` THEN
      REWRITE_TAC[curve_annulus_attached] THEN
      DISCH_THEN(MP_TAC o SPEC `f:B` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[INT_NEG_0; GROUP_ZPOW_0; UNIT_GROUP] THEN
      SIMP_TAC[RING_MUL_RID; CURVE_EVAL_IN_CARRIER];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `(mu:A->real)(curve_eval (k,l) (h:A->B) R f) <= &1 /\
                   mu(ring_inv k (curve_eval (k,l) h R f)) <= &1`
     STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPEC `curve_eval (k,l) (h:A->B) R f`
        (ASSUME `!a. a IN ring_carrier k ==> (a IN v <=> (mu:A->real) a <=
          &1)`)) THEN
      MP_TAC(ISPEC `ring_inv k (curve_eval (k,l) (h:A->B) R f)`
        (ASSUME `!a. a IN ring_carrier k ==> (a IN v <=> (mu:A->real) a <=
          &1)`)) THEN
      ASM_SIMP_TAC[RING_INV; CURVE_EVAL_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `curve_eval (k,l) (h:A->B) R f`]
      ABSOLUTE_VALUE_INV) THEN
    MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `curve_eval (k,l) (h:A->B) R f`]
      ABSOLUTE_VALUE_POS_LT) THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    DISCH_TAC THEN DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_CASES_TAC `(mu:A->real)(curve_eval (k,l) (h:A->B) R f) < &1` THENL
     [MP_TAC(ISPEC `(mu:A->real)(curve_eval (k,l) (h:A->B) R f)` REAL_INV_1_LT)
       THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `inv((mu:A->real)(curve_eval (k,l) (h:A->B) R f)) <= &1` THEN
      REAL_ARITH_TAC;
      UNDISCH_TAC `(mu:A->real)(curve_eval (k,l) (h:A->B) R f) <= &1` THEN
      UNDISCH_TAC `~((mu:A->real)(curve_eval (k,l) (h:A->B) R f) < &1)` THEN
      REAL_ARITH_TAC])) in
  prove
 (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
    cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
    f c.
     field_extension (k,l) h /\ valuation_subring k v /\
     curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
     (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
     curve_annulus (k,l) h v (dom,t,q) /\
     curve_annulus (k,l) h v (dom,t',q) /\
     ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
     component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
     curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                            (cdom,nodes,pm) x /\
     component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
     curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                            (cdom',nodes',pm') x' /\
     (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
              ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
     f IN w /\ ~(r f = ring_0 fb) /\
     c IN ring_carrier k /\ ~(c = ring_0 k) /\ c IN v /\
     ring_mul l (ring_inv l (h c)) f IN w' /\
     ~(r' (ring_mul l (ring_inv l (h c)) f) = ring_0 fb') /\
     (!Q. Q IN dom ==> &0 <= curve_ord l Q f)
     ==> &0 <= curve_ord fb x (r f) +
               curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f)) /\
         (!R. R IN dom
              ==> mu(curve_eval (k,l) h R f) <= &1 /\
                  ((mu c < &1 \/
                    &0 < curve_ord fb x (r f) +
                         curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c))
                           f)))
                   ==> mu(curve_eval (k,l) h R f) < &1)) /\
         (mu c = &1 /\ curve_ord fb x (r f) = &0 /\
          curve_ord fb' x' (r' (ring_mul l (ring_inv l (h c)) f)) = &0
          ==> !R. R IN dom
                  ==> curve_ord l R f = &0 /\ mu(curve_eval (k,l) h R f) = &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      let th' = check (fun th -> is_eq(concl th) &&
                  fst(strip_comb(lhs(concl th))) =
                  `isum:((B->bool)->bool)->((B->bool)->int)->int`) th in
      GEN_REWRITE_TAC RAND_CONV [SYM th']) THEN
    MATCH_MP_TAC ISUM_POS_LE THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPEC_ALL an354_le1) THEN ANTS_TAC THENL
     [(ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[]);
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MP_TAC(SPEC_ALL an355_lt1s) THEN ANTS_TAC THENL
     [(ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[]);
        ALL_TAC] THEN
      DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPEC_ALL an356_eq1) THEN ANTS_TAC THENL
     [(ASM_REWRITE_TAC[] THEN
      MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[]);
        ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Residues of evaluations at the points of an attached annulus              *)
(* ------------------------------------------------------------------------- *)

let CURVE_ANNULUS_BASIC_FACTS =
  prove
   (`!k l (h:A->B) v dom t q.
       curve_annulus (k,l) h v (dom,t,q)
       ==> t IN ring_carrier l /\ q IN v /\
           (!P. P IN dom
                ==> curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
                    t IN P)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[curve_annulus] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]);;

let FIELD_MUL_INV_MUL_INV =
  prove
   (`!k l (h:A->B) v (mu:A->real) (fb:C ring) s w (r:B->C) g.
       field_extension (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\
       g IN w /\ ~(g = ring_0 l)
       ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\ &1 <= mu c /\
               ring_mul l (h c) g IN w /\
               ~(r (ring_mul l (h c) g) = ring_0 fb)`,
    let fid = prove
     (`!l x y:B. field l /\ x IN ring_carrier l /\ y IN ring_carrier l /\
                 ~(x = ring_0 l) /\ ~(y = ring_0 l)
                 ==> ring_mul l y (ring_inv l (ring_mul l x y)) =
                     ring_inv l x`,
      FIELD_TAC) in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism (k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?c:A. c IN ring_carrier k /\ ring_mul l ((h:A->B) c) g IN w /\
            ~((r:B->C) (ring_mul l (h c) g) = ring_0 fb)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
                   `ring_mul l ((h:A->B) c) g`] REGULAR_PROLONGATION_NONZERO)
                       THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(h:A->B) c IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `~((h:A->B) c = ring_0 l)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MUL_LZERO]; ALL_TAC] THEN
    SUBGOAL_THEN `~((c:A) = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_inv l (ring_mul l ((h:A->B) c) g) IN w` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) (ring_inv k c) = ring_inv l (h c)` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) (ring_inv k c) IN w` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_inv l ((h:A->B) c) = ring_mul l g (ring_inv l (ring_mul l (h c)
           g))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[fid]; ALL_TAC] THEN
      ASM_SMT_TAC[subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv k (c:A) IN v` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `inv((mu:A->real) c) <= &1 /\ &0 < mu c` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ABSOLUTE_VALUE_INV; ABSOLUTE_VALUE_POS_LT; RING_INV];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPEC `(mu:A->real) c` REAL_INV_1_LT) THEN ASM_REAL_ARITH_TAC);;

let CURVE_ANNULUS_ATTACHED_ABV_EVAL_LE_MAX =
    let l_reala =
    (prove
     (`!(m1:real) (m2:real) (mb:real) (e:real) (x:real) (y:real).
         &1 <= m1 /\ &1 <= m2 /\ &0 < mb /\ &0 <= e /\
         x = m1 * e /\ y = m1 * mb * inv m2 /\ x <= &1 /\
         (y < &1 ==> x < &1)
         ==> e <= max (&1) mb /\ (~(mb = &1) ==> e < max (&1) mb)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= ((m1:real) - &1) * e` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(e:real) <= &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
          ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
      ASM_CASES_TAC `&1 < (mb:real)` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(e:real) < &1` (fun th -> MP_TAC th THEN REAL_ARITH_TAC)
          THEN
      ASM_CASES_TAC `(m1:real) = &1` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN `&0 <= (mb:real) * (&1 - inv m2)` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN
          MP_TAC(SPEC `m2:real` REAL_INV_LE_1) THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      ASM_CASES_TAC `(e:real) = &0` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&0 < ((m1:real) - &1) * e` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]))
           in
    let l_realb =
    (prove
     (`!(m2:real) (mb:real) (e:real) (x:real).
         &1 <= m2 /\ &0 < mb /\ &0 <= e /\ x = m2 * inv mb * e /\ x < &1
         ==> e <= max (&1) mb /\ (~(mb = &1) ==> e < max (&1) mb)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 <= ((m2:real) - &1) * (inv mb * e)` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_INV;
              REAL_LT_IMP_LE]];
        ALL_TAC] THEN
      SUBGOAL_THEN `inv(mb:real) * e < &1` ASSUME_TAC THENL
       [UNDISCH_TAC `(x:real) < &1` THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 <= ((m2:real) - &1) * (inv mb * e)` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `(e:real) < mb` (fun th -> MP_TAC th THEN REAL_ARITH_TAC)
          THEN
      SUBGOAL_THEN `(e:real) = mb * (inv mb * e)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < (mb:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      GEN_REWRITE_TAC (RAND_CONV) [GSYM REAL_MUL_RID] THEN
      ASM_SIMP_TAC[REAL_LT_LMUL_EQ])) in
    let l_wide =
    (prove
     (`!k l (h:A->B) v (mu:A->real) dom t t' q.
         field_extension (k,l) h /\ valuation_subring k v /\
         absolute_value k mu /\
         curve_annulus (k,l) h v (dom,t,q) /\
         curve_annulus (k,l) h v (dom,t',q) /\
         ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
         (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                  ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t)))
         ==> ?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                     ~(mu(curve_eval (k,l) h Q1 t') =
                       mu(curve_eval (k,l) h Q2 t'))`,
      let rl = prove
       (`!a b c m:real. &0 < m /\ c * a = m /\ c * b = m ==> a = b`,
        REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(c:real = &0)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `(c:real) * a = m` THEN
          ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
          ASM_MESON_TAC[REAL_EQ_MUL_LCANCEL]]) in
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[]
          THEN
      SUBGOAL_THEN `(q:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[CURVE_ANNULUS_BASIC_FACTS; valuation_subring; subring_of;
           SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!P. P IN dom
            ==> (mu:A->real)(curve_eval (k,l) (h:A->B) P t') *
                mu(curve_eval (k,l) h P t) = mu q`
      (LABEL_TAC "key") THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         `curve_place (k,l) (h:A->B) P /\ curve_place_degree (k,l) h P = 1 /\
          (t:B) IN P /\ (t':B) IN P`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[CURVE_ANNULUS_BASIC_FACTS];
            ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                       `t':B`; `t:B`] CURVE_EVAL_MUL) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P (h q) = q` SUBST1_TAC THENL
         [MATCH_MP_TAC CURVE_EVAL_CONST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC ABSOLUTE_VALUE_MUL THEN
        ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < (mu:A->real) q` ASSUME_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC
       `~((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t) =
          mu(curve_eval (k,l) h Q2 t))` THEN
      REWRITE_TAC[] THEN
      USE_THEN "key" (MP_TAC o SPEC `Q1:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) &&
           lhs(concl th) = `(mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t')`
        then REWRITE_TAC[th] else NO_TAC) THEN
      DISCH_TAC THEN
      USE_THEN "key" (MP_TAC o SPEC `Q2:B->bool`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC rl THEN
      MAP_EVERY EXISTS_TAC
       [`(mu:A->real)(curve_eval (k,l) (h:A->B) Q2 t')`; `(mu:A->real) q`] THEN
      ASM_REWRITE_TAC[])) in
  prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
      cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
      g b.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
       g IN w /\ ~(g = ring_0 l) /\
       (!Q. Q IN dom ==> &0 <= curve_ord l Q g) /\
       b IN ring_carrier k /\ ~(b = ring_0 k) /\
       ring_mul l (ring_inv l (h b)) g IN w'
       ==> !R. R IN dom
               ==> mu(curve_eval (k,l) h R g) <= max (&1) (mu b) /\
                   (~(mu b = &1)
                    ==> mu(curve_eval (k,l) h R g) < max (&1) (mu b))`,
    let hnz = prove
     (`!k l (h:A->B) x.
         field_extension (k,l) h /\ x IN ring_carrier k /\ ~(x = ring_0 k)
         ==> h x IN ring_carrier l /\ ~(h x = ring_0 l)`,
      (* Library/fieldtheory.ml *)
      ACCEPT_TAC FIELD_EXTENSION_IMAGE_NONZERO) in
    let fnz = prove
     (`!k x y:A. field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
                 ~(x = ring_0 k) /\ ~(y = ring_0 k)
                 ==> ~(ring_mul k x y = ring_0 k) /\
                     ~(ring_inv k x = ring_0 k)`,
      FIELD_TAC) in
    let fk1 = prove
     (`!l x y z g:B.
         field l /\ x IN ring_carrier l /\ y IN ring_carrier l /\
         z IN ring_carrier l /\ g IN ring_carrier l /\
         ~(x = ring_0 l) /\ ~(y = ring_0 l) /\ ~(z = ring_0 l)
         ==> ring_mul l (ring_inv l (ring_mul l (ring_mul l x y) (ring_inv l
             z)))
                        (ring_mul l x g) =
             ring_mul l z (ring_mul l (ring_inv l y) g) /\
             ring_mul l (ring_inv l (ring_inv l
                           (ring_mul l (ring_mul l x y) (ring_inv l z))))
                        (ring_mul l z (ring_mul l (ring_inv l y) g)) =
             ring_mul l x g`,
      FIELD_TAC) in
    let ordc = prove
     (`!k l (h:A->B) Q c y.
         field_extension (k,l) h /\ curve_place (k,l) h Q /\
         c IN ring_carrier k /\ ~(c = ring_0 k) /\
         y IN ring_carrier l /\ ~(y = ring_0 l)
         ==> curve_ord l Q (ring_mul l (h c) y) = curve_ord l Q y /\
             ring_mul l (h c) y IN ring_carrier l /\
             ~(ring_mul l (h c) y = ring_0 l) /\ h c IN Q`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`] hnz) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `c:A`]
                    CURVE_ORD_CONST) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                     `(h:A->B) c`; `y:B`] CURVE_ORD_MUL) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                     `(h:A->B) c`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      ASM_SIMP_TAC[INT_ADD_LID; INT_LE_REFL; RING_MUL] THEN
      ASM_SMT_TAC[fnz; field_extension]) in
    let memo = prove
     (`!k l (h:A->B) Q y.
         curve_place (k,l) h Q /\ y IN ring_carrier l /\ &0 <= curve_ord l Q y
         ==> y IN Q`,
      MESON_TAC[CURVE_PLACE_IN_IFF_ORD_NONNEG]) in
    let anntac = MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
        `dom:(B->bool)->bool`; `t:B`; `q:A`] CURVE_ANNULUS_BASIC_FACTS) THEN
      ASM_SIMP_TAC[] in
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism (k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
      regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                       (cdom,nodes,pm)`;
        UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb':D ring,s') (w',r')
                       (cdom',nodes',pm')`] THEN
      REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    SUBGOAL_THEN `(g:B) IN ring_carrier l` ASSUME_TAC THENL
     [SUBGOAL_THEN `(w:B->bool) subring_of l` MP_TAC THENL
       [UNDISCH_TAC
          `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)` THEN
        REWRITE_TAC[regular_prolongation; valuation_subring] THEN
        DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT1);
        ALL_TAC] THEN
      REWRITE_TAC[subring_of; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv l ((h:A->B) b) = h (ring_inv k b)`
     (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th) THENL
     [CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `b:A`] hnz) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv k (b:A) IN ring_carrier k /\ ~(ring_inv k b = ring_0 k)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_INV; fnz]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `ring_inv k (b:A)`] hnz)
        THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l:B ring`; `(h:A->B) (ring_inv k b)`; `g:B`] fnz) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                   `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `g:B`]
                  FIELD_MUL_INV_MUL_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c1:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                   `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`;
                   `ring_mul l ((h:A->B) (ring_inv k b)) g`]
                       FIELD_MUL_INV_MUL_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c2:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c1:A`] hnz) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c2:A`] hnz) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c2:A`; `c2:A`] fnz) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `c1:A`; `b:A`] fnz) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul k (ring_mul k c1 b) (ring_inv k (c2:A)) IN ring_carrier k /\
      ~(ring_mul k (ring_mul k c1 b) (ring_inv k c2) = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[fnz; RING_MUL; RING_INV]; ALL_TAC] THEN
    ABBREV_TAC `cc = ring_mul k (ring_mul k c1 b) (ring_inv k (c2:A))` THEN
    SUBGOAL_THEN
     `(h:A->B) cc =
      ring_mul l (ring_mul l (h c1) (h b)) (ring_inv l (h c2))`
    (fun th -> MP_TAC(ISPECL [`l:B ring`; `(h:A->B) c1`; `(h:A->B) b`;
                              `(h:A->B) c2`; `g:B`] fk1) THEN
               ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM th] THEN STRIP_TAC)
    THENL
     [EXPAND_TAC "cc" THEN
      SUBGOAL_THEN `ring_inv l ((h:A->B) c2) = h (ring_inv k c2)` SUBST1_TAC
          THENL
       [CONV_TAC SYM_CONV THEN
        FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
        ASM_SIMP_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
        `ring_mul k (ring_mul k c1 b) (ring_inv k (c2:A)) = cc`)) THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_MUL) THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(h:A->B) (ring_inv k cc) = ring_inv l (h cc)` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!Q. Q IN dom
          ==> curve_ord l Q (ring_mul l ((h:A->B) c1) g) = curve_ord l Q g /\
            curve_ord l Q (ring_mul l (h c2) (ring_mul l (h (ring_inv k b)) g))
                =
              curve_ord l Q g`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q` ASSUME_TAC THENL
       [anntac; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `c1:A`;
                     `g:B`] ordc) THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                     `ring_inv k (b:A)`; `g:B`] ordc) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `c2:A`;
                     `ring_mul l ((h:A->B) (ring_inv k b)) g`] ordc) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!R. R IN dom
          ==> (mu:A->real)(curve_eval (k,l) h R (ring_mul l ((h:A->B) c1) g)) =
              mu c1 * mu(curve_eval (k,l) h R g) /\
              mu(curve_eval (k,l) h R
                   (ring_mul l (h c2) (ring_mul l (h (ring_inv k b)) g))) =
              mu c2 * inv(mu b) * mu(curve_eval (k,l) h R g)`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `curve_place (k,l) (h:A->B) R /\ curve_place_degree (k,l) h R = 1`
      STRIP_ASSUME_TAC THENL [anntac; ALL_TAC] THEN
      SUBGOAL_THEN
       `(g:B) IN R /\ (h:A->B) c1 IN R /\ h c2 IN R /\ h (ring_inv k b) IN R /\
        ring_mul l (h (ring_inv k b)) g IN R`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `c1:A`;
                       `g:B`] ordc) THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
                       `ring_inv k (b:A)`; `g:B`] ordc) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`; `c2:A`;
                       `ring_mul l ((h:A->B) (ring_inv k b)) g`] ordc) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THEN MATCH_MP_TAC memo THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV;
          CURVE_EVAL_IN_CARRIER;
                   RING_MUL; RING_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A->real) cc = mu c1 * mu b * inv(mu c2)` ASSUME_TAC THENL
     [EXPAND_TAC "cc" THEN
      FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
        `ring_mul k (ring_mul k c1 b) (ring_inv k (c2:A)) = cc`)) THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; RING_MUL;
                   RING_INV] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (mu:A->real) b` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (mu:A->real)(curve_eval (k,l) (h:A->B) R g)` ASSUME_TAC
    THENL [MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC `k:A ring` THEN
           ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    ASM_CASES_TAC `(mu:A->real) cc <= &1` THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
        `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`;
        `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
        `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
        `pm:(B->bool)->(C->bool)`; `x:C->bool`;
        `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`;
        `cdom':(B->bool)->bool`; `nodes':(D->bool)->bool`;
        `pm':(B->bool)->(D->bool)`; `x':D->bool`;
        `ring_mul l ((h:A->B) c1) g`; `cc:A`]
       CURVE_ANNULUS_ATTACHED_ORD_ADD_NONNEG_ABV_LE_ONE) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
            ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `R:B->bool` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL
       [`(mu:A->real) c1`; `(mu:A->real) c2`; `(mu:A->real) b`;
        `(mu:A->real)(curve_eval (k,l) (h:A->B) R g)`;
        `(mu:A->real)(curve_eval (k,l) h R (ring_mul l ((h:A->B) c1) g))`;
        `(mu:A->real) cc`] l_reala) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        TRY(ASM_SIMP_TAC[] THEN NO_TAC);
        SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `cc:A`; `cc:A`] fnz) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_inv k (cc:A) IN ring_carrier k /\ ~(ring_inv k cc = ring_0 k) /\
      (mu:A->real)(ring_inv k cc) < &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV; ABSOLUTE_VALUE_INV] THEN
      MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul l (t:B) t' = h (q:A)` ASSUME_TAC THENL
     [FIRST_ASSUM(SUBST1_TAC o SYM o check
        (fun th -> concl th = `ring_mul l (t':B) t = (h:A->B) q`)) THEN
      MATCH_MP_TAC RING_MUL_SYM THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `dom:(B->bool)->bool`; `t':B`; `q:A`]
                         CURVE_ANNULUS_BASIC_FACTS) THEN
      anntac;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                   `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`] l_wide) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
      `dom:(B->bool)->bool`; `t':B`; `t:B`; `q:A`;
      `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`;
      `cdom':(B->bool)->bool`; `nodes':(D->bool)->bool`;
      `pm':(B->bool)->(D->bool)`; `x':D->bool`;
      `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
      `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
      `pm:(B->bool)->(C->bool)`; `x:C->bool`;
      `ring_mul l ((h:A->B) c2) (ring_mul l (h (ring_inv k b)) g)`;
      `ring_inv k (cc:A)`]
     CURVE_ANNULUS_ATTACHED_ORD_ADD_NONNEG_ABV_LE_ONE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `R:B->bool` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL
     [`(mu:A->real) c2`; `(mu:A->real) b`;
      `(mu:A->real)(curve_eval (k,l) (h:A->B) R g)`;
      `(mu:A->real)(curve_eval (k,l) h R
         (ring_mul l ((h:A->B) c2) (ring_mul l (h (ring_inv k b)) g)))`]
     l_realb) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        TRY(ASM_SIMP_TAC[] THEN NO_TAC);
        SIMP_TAC[]]);;

let FIELD_MUL_INV_NONZERO =
  prove
     (`!k x y:A. field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
                 ~(x = ring_0 k) /\ ~(y = ring_0 k)
                 ==> ~(ring_mul k x y = ring_0 k) /\
                     ~(ring_inv k x = ring_0 k)`,
      FIELD_TAC);;

let REGULAR_PROLONGATION_RESIDUE_FACTS =
  prove
   (`!k l (h:A->B) v (fb:C ring) (s:A->C) w (r:B->C).
       field_extension (k,l) h /\ valuation_subring k v /\
       regular_prolongation (k,l) h v (fb,s) (w,r)
       ==> (!a. a IN v ==> a IN ring_carrier k /\ s a IN ring_carrier fb) /\
           s(ring_1 k) = ring_1 fb /\
           (!a b. a IN v /\ b IN v
                  ==> s(ring_sub k a b) = ring_sub fb (s a) (s b) /\
                      s(ring_add k a b) = ring_add fb (s a) (s b) /\
                      s(ring_mul k a b) = ring_mul fb (s a) (s b)) /\
           (!a. a IN v
                ==> (s a = ring_0 fb <=>
                     a = ring_0 k \/ ~(ring_inv k a IN v)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_HOMOMORPHISM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
        THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l /\ (v:A->bool) subring_of k`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!x:B. x IN w ==> (r:B->C) x IN ring_carrier fb) /\
      r(ring_1 l) = ring_1 fb /\
      (!x y. x IN w /\ y IN w
             ==> r(ring_add l x y) = ring_add fb (r x) (r y) /\
                 r(ring_mul l x y) = ring_mul fb (r x) (r y)) /\
      (!x. x IN w ==> r(ring_neg l x) = ring_neg fb (r x))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_homomorphism(subring_generated l w,fb) (r:B->C)` THEN
      ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
                   CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN v ==> (h:A->B) a IN w /\ s a = (r:B->C)(h a)`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    UNDISCH_THEN `!a:A. a IN v ==> (r:B->C)((h:A->B) a) = s a` (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!a b:A. a IN v /\ b IN v
              ==> ring_sub k a b IN v /\ ring_add k a b IN v /\
                  ring_mul k a b IN v`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
      ASM_SMT_TAC[subring_of];
      ALL_TAC] THEN
    SUBGOAL_THEN `!y:B. y IN w ==> ring_neg l y IN w` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      SUBGOAL_THEN `ring_1 k IN (v:A->bool)` ASSUME_TAC THENL
       [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_1
        (ASSUME `ring_homomorphism(k,l) (h:A->B)`)] THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_SIMP_TAC[ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_SUB;
                   ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_ADD;
                   ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
                     RING_HOMOMORPHISM_MUL] THEN
      REWRITE_TAC[ring_sub] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(h:A->B) a IN w /\ (s:A->C) a = (r:B->C)(h a)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(r:B->C)((h:A->B) a) = ring_0 fb <=>
        h a = ring_0 l \/ ~(ring_inv l (h a) IN w)`
      SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      ASM_CASES_TAC `a:A = ring_0 k` THENL
       [ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~((h:A->B) a = ring_0 l)` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_monomorphism (k,l) (h:A->B)` THEN
        REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
        DISCH_TAC THEN UNDISCH_TAC `~(a:A = ring_0 k)` THEN
        REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[RING_0; MATCH_MP RING_HOMOMORPHISM_0
          (ASSUME `ring_homomorphism(k,l) (h:A->B)`)];
        ALL_TAC] THEN
      SUBGOAL_THEN `(h:A->B) (ring_inv k a) = ring_inv l (h a)` ASSUME_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
        ASM_SIMP_TAC[FIELD_UNIT];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN `ring_inv k (a:A) IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_INV]; ALL_TAC] THEN
      ASM_SIMP_TAC[]]);;

let REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER =
  prove
   (`!k l (h:A->B) v (fb:C ring) (s:A->C) w (r:B->C).
       field_extension (k,l) h /\ valuation_subring k v /\ field fb /\
       regular_prolongation (k,l) h v (fb,s) (w,r)
       ==> ring_carrier(subfield_generated fb (IMAGE s v)) = IMAGE s v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`]
                       REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_0 k IN (v:A->bool) /\ ring_1 k IN v /\
                  (!a. a IN v ==> ring_neg k a IN v)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of]; ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->C)(ring_0 k) = ring_0 fb` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CARRIER_SUBFIELD_GENERATED_SUBFIELD THEN
    MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[subring_of; SUBSET; FORALL_IN_IMAGE; FORALL_IN_IMAGE_2;
                IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `ring_neg k a:A` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `ring_neg k (a:A) = ring_sub k (ring_0 k) a` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_SUB_LZERO]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RING_SUB_LZERO];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      EXISTS_TAC `ring_add k a b:A` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[valuation_subring; subring_of];
      MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
      EXISTS_TAC `ring_mul k a b:A` THEN ASM_SIMP_TAC[] THEN
      ASM_SMT_TAC[valuation_subring; subring_of];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      ASM_CASES_TAC `(s:A->C) a = ring_0 fb` THENL
       [EXISTS_TAC `ring_0 k:A` THEN ASM_REWRITE_TAC[RING_INV_0]; ALL_TAC] THEN
      EXISTS_TAC `ring_inv k a:A` THEN
      SUBGOAL_THEN `~(a:A = ring_0 k) /\ ring_inv k a IN v` STRIP_ASSUME_TAC
      THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `field (k:A ring) /\ (a:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_mul fb ((s:A->C) a) (s(ring_inv k a)) =
        s(ring_mul k a (ring_inv k a))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_mul k (a:A) (ring_inv k a) = ring_1 k` SUBST1_TAC
      THENL [ASM_SIMP_TAC[FIELD_MUL_RINV]; ASM_REWRITE_TAC[]]]);;

let REGULAR_PROLONGATION_MUL_FACTS =
  prove
   (`!k l (h:A->B) v (fb:C ring) (s:A->C) w (r:B->C).
       valuation_subring k v /\ regular_prolongation (k,l) h v (fb,s) (w,r)
       ==> (!x y. x IN w /\ y IN w
                  ==> ring_mul l x y IN w /\
                      r(ring_mul l x y) = ring_mul fb (r x) (r y)) /\
           (!x. x IN w ==> r x IN ring_carrier fb) /\
           (!a. a IN v ==> h a IN w /\ r(h a) = s a)`,
    REPEAT GEN_TAC THEN REWRITE_TAC[regular_prolongation] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    SUBGOAL_THEN `!a:A. a IN v ==> a IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC `ring_homomorphism(subring_generated l w,fb) (r:B->C)` THEN
    ASM_SIMP_TAC[ring_homomorphism; CARRIER_SUBRING_GENERATED_SUBRING;
                 CONJUNCT2 SUBRING_GENERATED; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_SMT_TAC[subring_of]);;

let REGULAR_PROLONGATION_SUB =
  prove
   (`!k l (h:A->B) v (fb:C ring) (s:A->C) w (r:B->C) x y.
       regular_prolongation (k,l) h v (fb,s) (w,r) /\ x IN w /\ y IN w
       ==> ring_sub l x y IN w /\ r(ring_sub l x y) = ring_sub fb (r x) (r y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [regular_prolongation])
        THEN
    SUBGOAL_THEN `(w:B->bool) subring_of l` ASSUME_TAC THENL
     [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l (w:B->bool)`; `fb:C ring`; `r:B->C`]
                  RING_HOMOMORPHISM_SUB) THEN
    ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
    REWRITE_TAC[ring_sub; CONJUNCT2 SUBRING_GENERATED] THEN ASM_SIMP_TAC[]);;

let CURVE_ANNULUS_ATTACHED_EVAL_UNIT =
  prove
   (`!k l (h:A->B) v dom t q (fb:C ring) (s:A->C) w (r:B->C) cdom nodes pm x g.
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       g IN w /\ ~(r g = ring_0 fb) /\
       (!P. P IN dom ==> curve_ord l P g = &0) /\ curve_ord fb x (r g) = &0
       ==> !R. R IN dom
               ==> curve_eval (k,l) h R g IN v /\
                   ~(curve_eval (k,l) h R g = ring_0 k) /\
                   ring_inv k (curve_eval (k,l) h R g) IN v`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q)
                   (fb:C ring,s) (w,r) (cdom,nodes,pm) x` THEN
    REWRITE_TAC[curve_annulus_attached] THEN
    DISCH_THEN(MP_TAC o SPEC `g:B` o funpow 3 CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN
    ASM_REWRITE_TAC[INT_NEG_0; LET_DEF; LET_END_DEF; GROUP_ZPOW_0; UNIT_GROUP]
        THEN
    SIMP_TAC[RING_MUL_RID; CURVE_EVAL_IN_CARRIER]);;

let CURVE_ANNULUS_ATTACHED_RESIDUE_EVAL_EQ =
    let l_logt =
    (  let l_lt1 =
      (prove
       (`!k (v:A->bool) (mu:A->real) m.
           field k /\ absolute_value k mu /\
           (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
           m IN ring_carrier k /\ ~(m = ring_0 k) /\ m IN v /\
           ~(ring_inv k m IN v)
           ==> &0 < mu m /\ mu m < &1`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `mu:A->real`; `m:A`] ABSOLUTE_VALUE_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `(mu:A->real) m <= &1 /\ ~(mu (ring_inv k m) <= &1) /\ &0 < mu m`
        MP_TAC THENL
         [ASM_MESON_TAC[RING_INV; ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `(mu:A->real) m = &1` THEN
        ASM_REWRITE_TAC[REAL_INV_1; REAL_LE_REFL] THEN
        UNDISCH_TAC `~((mu:A->real) m = &1)` THEN REAL_ARITH_TAC)) in
    prove
     (`!k l (h:A->B) v (mu:A->real) dom t q.
         field_extension (k,l) h /\ valuation_subring k v /\ absolute_value k mu
             /\
         (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
         curve_annulus (k,l) h v (dom,t,q) /\ ~(q = ring_0 k)
         ==> &0 < mu q /\
             !P. P IN dom
                 ==> log(mu q) < log(mu(curve_eval (k,l) h P t)) /\
                     log(mu(curve_eval (k,l) h P t)) < &0`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
      SUBGOAL_THEN `&0 < (mu:A->real) q` ASSUME_TAC THENL
       [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                        (dom:(B->bool)->bool,t:B,q:A)` THEN
        REWRITE_TAC[curve_annulus] THEN
        ASM_SMT_TAC[valuation_subring; subring_of; SUBSET];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN (v:A->bool) /\
        ~(curve_eval (k,l) h P t = ring_0 k) /\
        ~(ring_inv k (curve_eval (k,l) h P t) IN v) /\
        ?m. m IN v /\ (m = ring_0 k \/ ~(ring_inv k m IN v)) /\
            q = ring_mul k (curve_eval (k,l) h P t) m`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `curve_annulus (k:A ring,l:B ring) (h:A->B) (v:A->bool)
                      (dom:(B->bool)->bool,t:B,q:A)` THEN
        REWRITE_TAC[curve_annulus] THEN ASM_SMT_TAC[];
        ASM_SMT_TAC[RING_MUL_RZERO; valuation_subring; subring_of; SUBSET];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B) IN ring_carrier k /\
        (m:A) IN ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN `~((m:A) = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `~((q:A) = ring_0 k)` THEN
        ASM_SIMP_TAC[RING_MUL_RZERO];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`; `m:A`] l_lt1) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `&0 < (mu:A->real)(curve_eval (k:A ring,l:B ring) (h:A->B) P (t:B))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[ABSOLUTE_VALUE_POS_LT]; ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `mu:A->real`;
                     `curve_eval (k,l) (h:A->B) P (t:B)`] l_lt1) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `(q:A) = ring_mul k (curve_eval (k,l) (h:A->B) P (t:B)) m`
           THEN
        DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN
        ASM_SIMP_TAC[LOG_MUL] THEN
        MATCH_MP_TAC(REAL_ARITH `y < &0 ==> x + y < x:real`) THEN
        MP_TAC(SPECL [`(mu:A->real) m`; `&1:real`] LOG_MONO_LT) THEN
        ASM_REWRITE_TAC[LOG_1; REAL_LT_01];
        MP_TAC(SPECL [`(mu:A->real)(curve_eval (k,l) (h:A->B) P (t:B))`;
            `&1:real`]
          LOG_MONO_LT) THEN
        ASM_REWRITE_TAC[LOG_1; REAL_LT_01]])) in
    let l_zf =
    (  let l_lt1f =
      (  let l_degsub =
        (prove
         (`!k' l' (h':C->D) w x a.
                field_extension (k',l') h' /\ curve_place (k',l') h' w /\
                curve_place_degree (k',l') h' w = 1 /\ x IN w /\ a IN
                    ring_carrier k'
                ==> (ring_sub l' x (h' a) IN
                     {z | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN w))}
                         <=>
                     curve_eval (k',l') h' w x = a)`,
          REPEAT STRIP_TAC THEN
          FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
          FIRST_ASSUM(ASSUME_TAC o MATCH_MP CURVE_PLACE_MAXIMAL_IDEAL_CANONICAL)
              THEN
          MP_TAC(ISPECL [`k':C ring`; `l':D ring`; `h':C->D`; `w:D->bool`;
                         `{z:D | z IN w /\ (z = ring_0 l' \/ ~(ring_inv l' z IN
                             w))}`;
                         `x:D`; `a:C`] CURVE_EVAL_EQ) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
          MATCH_MP_TAC(ISPECL [`l':D ring`; `w:D->bool`]
            VALUATION_SUBRING_IDEAL_SUB_SYM) THEN ASM_REWRITE_TAC[] THEN
          CONJ_TAC THENL
           [ASM SET_TAC[];
            MATCH_MP_TAC FIELD_EXTENSION_CARRIER THEN EXISTS_TAC `k':C ring`
                THEN
            ASM_REWRITE_TAC[]])) in
        let l_dega =
        (  let l_ordc =
          (prove
             (`!k l (h:A->B) Q c y.
                 field_extension (k,l) h /\ curve_place (k,l) h Q /\
                 c IN ring_carrier k /\ ~(c = ring_0 k) /\
                 y IN ring_carrier l /\ ~(y = ring_0 l)
                 ==> curve_ord l Q (ring_mul l (h c) y) = curve_ord l Q y /\
                     ring_mul l (h c) y IN ring_carrier l /\
                     ~(ring_mul l (h c) y = ring_0 l) /\ h c IN Q`,
              REPEAT GEN_TAC THEN STRIP_TAC THEN
              MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
                  FIELD_EXTENSION_IMAGE_NONZERO) THEN
              ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
              MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                  `c:A`]
                            CURVE_ORD_CONST) THEN
              MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                             `(h:A->B) c`; `y:B`] CURVE_ORD_MUL) THEN
              MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`;
                             `(h:A->B) c`] CURVE_PLACE_IN_IFF_ORD_NONNEG) THEN
              ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
              ASM_SIMP_TAC[INT_ADD_LID; INT_LE_REFL; RING_MUL] THEN
              ASM_SMT_TAC[FIELD_MUL_INV_NONZERO; field_extension])) in
          let l_rla =
          (prove
           (`!(c:real) (m:real). &1 < c /\ c * m < max (&1) c ==> m < &1`,
            REPEAT GEN_TAC THEN STRIP_TAC THEN
            SUBGOAL_THEN `max (&1) c = (c:real)`
            (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
                [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
            MP_TAC(SPECL [`m:real`; `&1:real`; `c:real`] REAL_LT_LMUL_EQ) THEN
            ASM_REAL_ARITH_TAC)) in
        let fk2 = prove
           (`!l x y g:B.
               field l /\ x IN ring_carrier l /\ y IN ring_carrier l /\
               g IN ring_carrier l /\ ~(x = ring_0 l) /\ ~(y = ring_0 l)
               ==> ring_mul l (ring_inv l (ring_mul l x y)) (ring_mul l x g) =
                   ring_mul l (ring_inv l y) g`,
            FIELD_TAC) in
          prove
         (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w
             (r:B->C)
            cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm'
                x'
            f kp.
             field_extension (k,l) h /\ valuation_subring k v /\
             curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
             (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
             curve_annulus (k,l) h v (dom,t,q) /\
             curve_annulus (k,l) h v (dom,t',q) /\
             ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
             component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
             curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                                    (cdom,nodes,pm) x /\
             component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
             curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                                    (cdom',nodes',pm') x' /\
             (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                      ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2
                          t))) /\
             f IN w /\ ~(f = ring_0 l) /\
             (!Q. Q IN dom ==> &0 <= curve_ord l Q f) /\
             kp IN ring_carrier k /\ mu kp = &1 /\
             ring_mul l (ring_inv l (h kp)) f IN w' /\
             r f = ring_0 fb
             ==> !R. R IN dom ==> mu(curve_eval (k,l) h R f) < &1`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism (k,l) (h:A->B)`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                    ~((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t) =
                      mu(curve_eval (k,l) h Q2 t))`
          ASSUME_TAC THENL
           [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
               ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
            regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
          STRIP_ASSUME_TAC THENL
           [CONJ_TAC THENL
             [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                             (cdom,nodes,pm)`;
              UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb':D ring,s')
                  (w',r')
                             (cdom',nodes',pm')`] THEN
            REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o
                CONJUNCT1);
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!y:B. (y IN w ==> y IN ring_carrier l) /\ (y IN w' ==> y IN
               ring_carrier l)`
          ASSUME_TAC THENL
           [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
              `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`)))
                  THEN
            MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
              `regular_prolongation (k,l) (h:A->B) v (fb':D ring,s') (w',r')`)))
                  THEN
            REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `~(kp:A = ring_0 k)` ASSUME_TAC THENL
           [DISCH_TAC THEN UNDISCH_TAC `(mu:A->real) kp = &1` THEN
            ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
            ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                         `dom:(B->bool)->bool`; `t:B`; `q:A`]
                             CURVE_ANNULUS_BASIC_FACTS) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
              `mu:A->real`;
                         `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `f:B`]
                 FIELD_MUL_INV_MUL_INV) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A`
              STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
              ring`;
                         `s:A->C`; `w:B->bool`; `r:B->C`]
                             REGULAR_PROLONGATION_MUL_FACTS) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN `&1 < (mu:A->real) c` ASSUME_TAC THENL
           [ASM_REWRITE_TAC[REAL_LT_LE] THEN DISCH_TAC THEN
            SUBGOAL_THEN `(c:A) IN v` ASSUME_TAC THENL
             [UNDISCH_TAC `&1 = (mu:A->real) c` THEN ASM_SIMP_TAC[] THEN
              REAL_ARITH_TAC;
              ALL_TAC] THEN
            SUBGOAL_THEN `(s:A->C) c IN ring_carrier fb` ASSUME_TAC THENL
             [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                             `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
                            REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
              ASM_SIMP_TAC[];
              ALL_TAC] THEN
            UNDISCH_TAC `~((r:B->C) (ring_mul l ((h:A->B) c) f) = ring_0 fb)`
                THEN
            ASM_SIMP_TAC[RING_MUL_RZERO];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `(f:B) IN ring_carrier l /\ (h:A->B) c IN ring_carrier l /\
            ~(h c = ring_0 l) /\ (h:A->B) kp IN ring_carrier l /\ ~(h kp =
                ring_0 l)`
          STRIP_ASSUME_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
               FIELD_EXTENSION_IMAGE_NONZERO) THEN
            MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kp:A`]
                FIELD_EXTENSION_IMAGE_NONZERO) THEN
            ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `~(ring_mul l ((h:A->B) c) f = ring_0 l) /\
            ring_mul k c kp IN ring_carrier k /\ ~(ring_mul k c kp = ring_0 k)`
          STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_INV_NONZERO; RING_MUL];
              ALL_TAC] THEN
          SUBGOAL_THEN
           `!Q. Q IN dom ==> &0 <= curve_ord l Q (ring_mul l ((h:A->B) c) f)`
          ASSUME_TAC THENL
           [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
            MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `Q:B->bool`; `c:A`;
                           `f:B`] l_ordc) THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_mul l (ring_inv l ((h:A->B) (ring_mul k c kp)))
                      (ring_mul l (h c) f) =
            ring_mul l (ring_inv l (h kp)) f`
          ASSUME_TAC THENL
           [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
              (ASSUME `ring_homomorphism (k,l) (h:A->B)`)] THEN
            ASM_SIMP_TAC[fk2];
            ALL_TAC] THEN
          MP_TAC(ISPECL
            [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
              `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`;
                  `s:A->C`;
              `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`;
                  `nodes:(C->bool)->bool`;
              `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
              `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
              `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`;
                  `x':D->bool`;
              `ring_mul l ((h:A->B) c) f`; `ring_mul k c (kp:A)`]
            CURVE_ANNULUS_ATTACHED_ABV_EVAL_LE_MAX) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
            MP_TAC(SPEC `R:B->bool` th)) THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN
           `curve_place (k,l) (h:A->B) R /\ curve_place_degree (k,l) h R = 1 /\
            (h:A->B) c IN R /\ (f:B) IN R`
          STRIP_ASSUME_TAC THENL
           [ASM_SIMP_TAC[] THEN
            CONJ_TAC THENL
             [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `R:B->bool`;
                 `c:A`;
                             `f:B`] l_ordc) THEN ASM_SIMP_TAC[];
              ALL_TAC] THEN
            MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
            MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          ASM_SIMP_TAC[CURVE_EVAL_MUL; CURVE_EVAL_CONST] THEN
          ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; CURVE_EVAL_IN_CARRIER; REAL_MUL_RID]
              THEN
          SUBGOAL_THEN `~((mu:A->real) c = &1)` ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MP_TAC(SPECL [`(mu:A->real) c`;
                        `(mu:A->real)(curve_eval (k,l) (h:A->B) R f)`] l_rla)
                            THEN
          ASM_REWRITE_TAC[] THEN MESON_TAC[])) in
        let l_degb =
        (let fk3 = prove
           (`!l y z g:B.
               field l /\ y IN ring_carrier l /\ z IN ring_carrier l /\
               g IN ring_carrier l /\ ~(y = ring_0 l) /\ ~(z = ring_0 l)
               ==> ring_mul l (ring_inv l (ring_mul l y (ring_inv l z))) g =
                   ring_mul l z (ring_mul l (ring_inv l y) g)`,
            FIELD_TAC) in
          let rlb = prove
           (`!(c:real) (m:real). &1 < c /\ m < max (&1) (inv c) ==> m < &1`,
            REPEAT STRIP_TAC THEN
            MP_TAC(SPECL [`&1:real`; `c:real`] REAL_LT_INV2) THEN
            REWRITE_TAC[REAL_INV_1] THEN ASM_REAL_ARITH_TAC) in
          prove
         (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w
             (r:B->C)
            cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm'
                x'
            f kp.
             field_extension (k,l) h /\ valuation_subring k v /\
             curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
             (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
             curve_annulus (k,l) h v (dom,t,q) /\
             curve_annulus (k,l) h v (dom,t',q) /\
             ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
             component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
             curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                                    (cdom,nodes,pm) x /\
             component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
             curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                                    (cdom',nodes',pm') x' /\
             (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                      ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2
                          t))) /\
             f IN w /\ ~(f = ring_0 l) /\
             (!Q. Q IN dom ==> &0 <= curve_ord l Q f) /\
             kp IN ring_carrier k /\ mu kp = &1 /\
             ring_mul l (ring_inv l (h kp)) f IN w' /\
             r' (ring_mul l (ring_inv l (h kp)) f) = ring_0 fb'
             ==> !R. R IN dom ==> mu(curve_eval (k,l) h R f) < &1`,
          REPEAT GEN_TAC THEN STRIP_TAC THEN
          SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism (k,l) (h:A->B)`
          STRIP_ASSUME_TAC THENL
           [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                    ~((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t) =
                      mu(curve_eval (k,l) h Q2 t))`
          ASSUME_TAC THENL
           [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
               ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
            regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
          STRIP_ASSUME_TAC THENL
           [CONJ_TAC THENL
             [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                             (cdom,nodes,pm)`;
              UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb':D ring,s')
                  (w',r')
                             (cdom',nodes',pm')`] THEN
            REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o
                CONJUNCT1);
            ALL_TAC] THEN
          SUBGOAL_THEN
           `!y:B. (y IN w ==> y IN ring_carrier l) /\ (y IN w' ==> y IN
               ring_carrier l)`
          ASSUME_TAC THENL
           [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
              `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`)))
                  THEN
            MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
              `regular_prolongation (k,l) (h:A->B) v (fb':D ring,s') (w',r')`)))
                  THEN
            REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `~(kp:A = ring_0 k)` ASSUME_TAC THENL
           [DISCH_TAC THEN UNDISCH_TAC `(mu:A->real) kp = &1` THEN
            ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
            ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                         `dom:(B->bool)->bool`; `t:B`; `q:A`]
                             CURVE_ANNULUS_BASIC_FACTS) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          ABBREV_TAC `f' = ring_mul l (ring_inv l ((h:A->B) kp)) f` THEN
          SUBGOAL_THEN
           `(f:B) IN ring_carrier l /\ (h:A->B) kp IN ring_carrier l /\
            ~(h kp = ring_0 l) /\ ring_inv l (h kp) IN ring_carrier l /\
            ~(ring_inv l (h kp) = ring_0 l)`
          STRIP_ASSUME_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kp:A`]
               FIELD_EXTENSION_IMAGE_NONZERO) THEN
            ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_INV] THEN
            MP_TAC(ISPECL [`l:B ring`; `(h:A->B) kp`; `(h:A->B) kp`]
                FIELD_MUL_INV_NONZERO) THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `(f':B) IN ring_carrier l /\ ~(f' = ring_0 l)`
              STRIP_ASSUME_TAC
          THENL
           [EXPAND_TAC "f'" THEN ASM_SIMP_TAC[RING_MUL; FIELD_MUL_INV_NONZERO];
               ALL_TAC] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
              `mu:A->real`;
                         `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`;
                             `f':B`]
                 FIELD_MUL_INV_MUL_INV) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:A`
              STRIP_ASSUME_TAC) THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D
              ring`;
                         `s':A->D`; `w':B->bool`; `r':B->D`]
                             REGULAR_PROLONGATION_MUL_FACTS) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          SUBGOAL_THEN `&1 < (mu:A->real) c` ASSUME_TAC THENL
           [ASM_REWRITE_TAC[REAL_LT_LE] THEN DISCH_TAC THEN
            SUBGOAL_THEN `(c:A) IN v` ASSUME_TAC THENL
             [UNDISCH_TAC `&1 = (mu:A->real) c` THEN ASM_SIMP_TAC[] THEN
              REAL_ARITH_TAC;
              ALL_TAC] THEN
            SUBGOAL_THEN `(s':A->D) c IN ring_carrier fb'` ASSUME_TAC THENL
             [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                             `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`]
                            REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
              ASM_SIMP_TAC[];
              ALL_TAC] THEN
            UNDISCH_TAC `~((r':B->D) (ring_mul l ((h:A->B) c) f') = ring_0 fb')`
                THEN
            ASM_SIMP_TAC[RING_MUL_RZERO];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `(h:A->B) c IN ring_carrier l /\ ~(h c = ring_0 l) /\
            ring_inv k c IN ring_carrier k /\ ~(ring_inv k c = ring_0 k) /\
            ring_mul k kp (ring_inv k c) IN ring_carrier k /\
            ~(ring_mul k kp (ring_inv k c) = ring_0 k)`
          STRIP_ASSUME_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `c:A`]
               FIELD_EXTENSION_IMAGE_NONZERO) THEN
            ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[RING_INV;
                RING_MUL] THEN
            MP_TAC(ISPECL [`k:A ring`; `c:A`; `c:A`] FIELD_MUL_INV_NONZERO) THEN
            ASM_SIMP_TAC[] THEN DISCH_TAC THEN
            MP_TAC(ISPECL [`k:A ring`; `kp:A`; `ring_inv k c:A`]
                FIELD_MUL_INV_NONZERO) THEN
            ASM_SIMP_TAC[RING_INV];
            ALL_TAC] THEN
          SUBGOAL_THEN
           `ring_mul l (ring_inv l ((h:A->B) (ring_mul k kp (ring_inv k c)))) f
               =
            ring_mul l (h c) f'`
          ASSUME_TAC THENL
           [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
              (ASSUME `ring_homomorphism (k,l) (h:A->B)`); RING_INV] THEN
            SUBGOAL_THEN `(h:A->B) (ring_inv k c) = ring_inv l (h c)` SUBST1_TAC
                THENL
             [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
              ASM_SIMP_TAC[FIELD_UNIT];
              ALL_TAC] THEN
            EXPAND_TAC "f'" THEN ASM_SIMP_TAC[fk3];
            ALL_TAC] THEN
          MP_TAC(ISPECL
            [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
              `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`;
                  `s:A->C`;
              `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`;
                  `nodes:(C->bool)->bool`;
              `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
              `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
              `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`;
                  `x':D->bool`;
              `f:B`; `ring_mul k kp (ring_inv k (c:A))`]
            CURVE_ANNULUS_ATTACHED_ABV_EVAL_LE_MAX) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(fun th -> X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
            MP_TAC(SPEC `R:B->bool` th)) THEN
          ASM_REWRITE_TAC[] THEN
          ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV; REAL_MUL_LID]
              THEN
          SUBGOAL_THEN `inv((mu:A->real) c) < &1` ASSUME_TAC THENL
           [MP_TAC(SPECL [`&1:real`; `(mu:A->real) c`] REAL_LT_INV2) THEN
            REWRITE_TAC[REAL_INV_1] THEN ASM_REAL_ARITH_TAC;
            ALL_TAC] THEN
          SUBGOAL_THEN `~(inv((mu:A->real) c) = &1)` ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MP_TAC(SPECL [`(mu:A->real) c`;
                        `(mu:A->real)(curve_eval (k,l) (h:A->B) R f)`] rlb) THEN
          ASM_REWRITE_TAC[] THEN MESON_TAC[])) in
      prove
       (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
          cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm'
              x'
          g kp lv.
           field_extension (k,l) h /\ valuation_subring k v /\
           curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
           (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
           curve_annulus (k,l) h v (dom,t,q) /\
           curve_annulus (k,l) h v (dom,t',q) /\
           ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
           component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
           curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                                  (cdom,nodes,pm) x /\
           component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
           curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                                  (cdom',nodes',pm') x' /\
           (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                    ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2
                        t))) /\
           curve_place_degree (subfield_generated fb (IMAGE s v),fb) I x = 1 /\
           (!Q. Q IN dom ==> curve_ord l Q g = &0) /\
           g IN w /\ ~(r g = ring_0 fb) /\ curve_ord fb x (r g) = &0 /\
           kp IN ring_carrier k /\ mu kp = &1 /\
           ring_mul l (ring_inv l (h kp)) g IN w' /\
           ~(r' (ring_mul l (ring_inv l (h kp)) g) = ring_0 fb') /\
           curve_ord fb' x' (r' (ring_mul l (ring_inv l (h kp)) g)) = &0 /\
           lv IN v /\
           s lv = curve_eval (subfield_generated fb (IMAGE s v),fb) I x (r g)
           ==> !R. R IN dom
                   ==> mu(curve_eval (k,l) h R (ring_sub l g (h lv))) < &1`,
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism (k,l) (h:A->B)`
        STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                  ~((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t) =
                    mu(curve_eval (k,l) h Q2 t))`
        ASSUME_TAC THENL
         [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
             ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
          regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                           (cdom,nodes,pm)`;
            UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb':D ring,s')
                (w',r')
                           (cdom',nodes',pm')`] THEN
          REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
          ALL_TAC] THEN
        SUBGOAL_THEN
         `!y:B. (y IN w ==> y IN ring_carrier l) /\ (y IN w' ==> y IN
             ring_carrier l)`
        ASSUME_TAC THENL
         [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
            `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`))) THEN
          MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
            `regular_prolongation (k,l) (h:A->B) v (fb':D ring,s') (w',r')`)))
                THEN
          REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `~(kp:A = ring_0 k)` ASSUME_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC `(mu:A->real) kp = &1` THEN
          ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                       `dom:(B->bool)->bool`; `t:B`; `q:A`]
                           CURVE_ANNULUS_BASIC_FACTS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
            ring`;
                       `s:A->C`; `w:B->bool`; `r:B->C`]
                           REGULAR_PROLONGATION_MUL_FACTS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D
            ring`;
                       `s':A->D`; `w':B->bool`; `r':B->D`]
                           REGULAR_PROLONGATION_MUL_FACTS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(lv:A) IN ring_carrier k` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
             ring`;
                       `s:A->C`; `w:B->bool`; `r:B->C`]
                           REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
                           ASM_SIMP_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `(mu:A->real) lv <= &1` ASSUME_TAC THENL
         [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_inv k (kp:A) IN ring_carrier k` ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
        SUBGOAL_THEN `ring_mul k (ring_inv k kp) (lv:A) IN v /\ (kp:A) IN v`
            STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC[RING_MUL; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV;
             REAL_INV_1;
                       REAL_MUL_LID; REAL_LE_REFL];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(h:A->B) lv IN w /\ (h:A->B) (ring_mul k (ring_inv k kp) (lv:A)) IN w'
             /\
          (g:B) IN ring_carrier l /\ (h:A->B) lv IN ring_carrier l /\
          (h:A->B) kp IN ring_carrier l /\ ~(h kp = ring_0 l)`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `kp:A`]
             FIELD_EXTENSION_IMAGE_NONZERO) THEN
          ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_sub l g ((h:A->B) lv) IN w` ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
             ring`;
                         `s:A->C`; `w:B->bool`; `r:B->C`; `g:B`; `(h:A->B) lv`]
                        REGULAR_PROLONGATION_SUB) THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `ring_mul l (ring_inv l ((h:A->B) kp)) (ring_sub l g (h lv)) =
          ring_sub l (ring_mul l (ring_inv l ((h:A->B) kp)) g) (h(ring_mul k
              (ring_inv k kp) (lv:A)))`
        ASSUME_TAC THENL
         [SUBGOAL_THEN
           `(h:A->B) (ring_mul k (ring_inv k kp) (lv:A)) = ring_mul l (ring_inv
               l (h kp)) (h lv)`
          SUBST1_TAC THENL
           [ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
              (ASSUME `ring_homomorphism (k,l) (h:A->B)`)] THEN
            AP_THM_TAC THEN AP_TERM_TAC THEN
            FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_INV) THEN
            ASM_SIMP_TAC[FIELD_UNIT];
            ALL_TAC] THEN
          MATCH_MP_TAC RING_SUB_LDISTRIB THEN ASM_SIMP_TAC[RING_INV];
          ALL_TAC] THEN
        SUBGOAL_THEN `ring_mul l (ring_inv l ((h:A->B) kp)) (ring_sub l g (h
            lv)) IN w'` ASSUME_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                         `fb':D ring`; `s':A->D`; `w':B->bool`; `r':B->D`;
                         `ring_mul l (ring_inv l ((h:A->B) kp)) g`; `(h:A->B)
                             (ring_mul k (ring_inv k kp) (lv:A))`]
                        REGULAR_PROLONGATION_SUB) THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `!Q. Q IN dom ==> &0 <= curve_ord l Q (ring_sub l g
            ((h:A->B) lv))`
        ASSUME_TAC THENL
         [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
          SUBGOAL_THEN `curve_place (k,l) (h:A->B) Q` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          MATCH_MP_TAC CURVE_PLACE_ORD_NONNEG THEN
          MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[]
              THEN
          MATCH_MP_TAC IN_SUBRING_SUB THEN
          REPEAT CONJ_TAC THENL
           [ASM_SMT_TAC[curve_place; valuation_subring];
            MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
            MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
            ASM_SIMP_TAC[INT_LE_REFL];
            ASM_SMT_TAC[curve_place]];
          ALL_TAC] THEN
        UNDISCH_THEN `(s:A->C) lv = curve_eval (subfield_generated fb (IMAGE
            (s:A->C) v),fb) I x (r(g:B))`
         (ASSUME_TAC o SYM) THEN
        SUBGOAL_THEN `(x:C->bool) IN nodes /\ (x':D->bool) IN nodes'`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q)
              (fb:C ring,s) (w,r) (cdom,nodes,pm) (x:C->bool)`;
            UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t',q)
              (fb':D ring,s') (w',r') (cdom',nodes',pm') (x':D->bool)`] THEN
          REWRITE_TAC[curve_annulus_attached] THEN DISCH_THEN(ACCEPT_TAC o
              CONJUNCT1);
          ALL_TAC] THEN
        SUBGOAL_THEN
         `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
             (x:C->bool) /\ curve_place (subfield_generated fb' (IMAGE (s':A->D)
             v),fb') I (x':D->bool)`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                           (cdom,nodes,pm)`;
            UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb':D ring,s')
                (w',r')
                           (cdom',nodes',pm')`] THEN
          REWRITE_TAC[component_chart] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `field (fb:C ring) /\ field (fb':D ring)` STRIP_ASSUME_TAC
            THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC `curve_place (subfield_generated fb (IMAGE (s:A->C)
               v),fb) I (x:C->bool)`;
            UNDISCH_TAC `curve_place (subfield_generated fb' (IMAGE (s':A->D)
                v),fb') I (x':D->bool)`] THEN
          REWRITE_TAC[curve_place; valuation_subring] THEN SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb) I /\
             field_extension (subfield_generated fb' (IMAGE (s':A->D) v),fb') I`
        STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(s:A->C) lv IN ring_carrier (subfield_generated fb (IMAGE (s:A->C) v))
             /\ (s':A->D) (ring_mul k (ring_inv k kp) (lv:A)) IN ring_carrier
             (subfield_generated fb' (IMAGE (s':A->D) v))`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
             ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
             REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN MP_TAC(ISPECL
             [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D ring`;
             `s':A->D`; `w':B->bool`; `r':B->D`]
             REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN
          ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
          REWRITE_TAC[IN_IMAGE] THEN CONJ_TAC THENL
           [EXISTS_TAC `lv:A`; EXISTS_TAC `ring_mul k (ring_inv k kp) (lv:A)`]
               THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN `(s:A->C) lv IN ring_carrier fb /\ (r:B->C) g IN
            ring_carrier fb`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
             ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
             REGULAR_PROLONGATION_RESIDUE_FACTS) THEN ASM_SIMP_TAC[]; ALL_TAC]
             THEN
        SUBGOAL_THEN `~((r:B->C) (ring_sub l g ((h:A->B) lv)) = ring_0 fb) ==>
            &1 <= curve_ord fb x (r(ring_sub l g ((h:A->B) lv)))`
        ASSUME_TAC THENL
         [SUBGOAL_THEN `(r:B->C) (ring_sub l g ((h:A->B) lv)) = ring_sub fb
             ((r:B->C) g) (s(lv:A))` SUBST1_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
               ring`; `s:A->C`; `w:B->bool`; `r:B->C`; `g:B`; `(h:A->B) lv`]
               REGULAR_PROLONGATION_SUB) THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          DISCH_TAC THEN
          SUBGOAL_THEN `(r:B->C) g IN x` ASSUME_TAC THENL
           [MATCH_MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`;
               `fb:C ring`; `I:C->C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
            ASM_REWRITE_TAC[INT_LE_REFL];
            ALL_TAC] THEN
          SUBGOAL_THEN `ring_sub fb ((r:B->C) g) (s(lv:A)) IN {z | z IN x /\ (z
              = ring_0 fb \/ ~(ring_inv fb z IN x))}` ASSUME_TAC THENL
           [MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C
               ring`; `I:C->C`; `x:C->bool`; `(r:B->C) g`;
                           `(s:A->C) lv`] l_degsub) THEN
            ASM_REWRITE_TAC[I_THM];
            ALL_TAC] THEN
          SUBGOAL_THEN `ring_sub fb ((r:B->C) g) (s(lv:A)) IN x` ASSUME_TAC
              THENL
           [UNDISCH_TAC `ring_sub fb ((r:B->C) g) (s(lv:A)) IN {z | z IN x /\ (z
               = ring_0 fb \/ ~(ring_inv fb z IN x))}` THEN
               REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
            ALL_TAC] THEN
          MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C
              ring`; `I:C->C`; `x:C->bool`; `ring_sub fb ((r:B->C) g)
              (s(lv:A))`]
                 CURVE_EVAL_EQ_0) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C
              ring`; `I:C->C`; `x:C->bool`; `ring_sub fb ((r:B->C) g)
              (s(lv:A))`;
                         `ring_0 (subfield_generated fb (IMAGE (s:A->C) v))`]
                             l_degsub) THEN
          ASM_REWRITE_TAC[I_THM; RING_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
          REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
          ASM_SIMP_TAC[RING_SUB_RZERO; RING_SUB];
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l
            ((h:A->B) kp)) (ring_sub l g (h lv))))` ASSUME_TAC THENL
         [MATCH_MP_TAC(ISPECL [`subfield_generated fb' (IMAGE (s':A->D) v)`;
             `fb':D ring`; `I:D->D`] CURVE_PLACE_ORD_NONNEG) THEN
          ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN
           `(r':B->D) (ring_sub l (ring_mul l (ring_inv l ((h:A->B) kp)) g)
               (h(ring_mul k (ring_inv k kp) (lv:A)))) = ring_sub fb' (r'
               (ring_mul l (ring_inv l ((h:A->B) kp)) g)) (s'(ring_mul k
               (ring_inv k kp) (lv:A)))`
          SUBST1_TAC THENL
           [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb':D
               ring`; `s':A->D`; `w':B->bool`; `r':B->D`; `ring_mul l (ring_inv
               l ((h:A->B) kp)) g`; `(h:A->B) (ring_mul k (ring_inv k kp)
               (lv:A))`] REGULAR_PROLONGATION_SUB) THEN
            ASM_SIMP_TAC[];
            ALL_TAC] THEN
          MATCH_MP_TAC IN_SUBRING_SUB THEN REPEAT CONJ_TAC THENL
           [UNDISCH_TAC `curve_place (subfield_generated fb' (IMAGE (s':A->D)
               v),fb') I (x':D->bool)` THEN
            REWRITE_TAC[curve_place; valuation_subring] THEN SIMP_TAC[];
            MATCH_MP_TAC(ISPECL [`subfield_generated fb' (IMAGE (s':A->D) v)`;
                `fb':D ring`; `I:D->D`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
            ASM_SIMP_TAC[INT_LE_REFL];
            UNDISCH_TAC `curve_place (subfield_generated fb' (IMAGE (s':A->D)
                v),fb') I (x':D->bool)` THEN
            REWRITE_TAC[curve_place; I_THM] THEN
            DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
                ASM_REWRITE_TAC[]];
          ALL_TAC] THEN
        UNDISCH_THEN `ring_mul l (ring_inv l ((h:A->B) kp)) (ring_sub l g (h
            lv)) = ring_sub l (ring_mul l (ring_inv l ((h:A->B) kp)) g)
            (h(ring_mul k (ring_inv k kp) (lv:A)))` (K ALL_TAC) THEN
        X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
        ASM_CASES_TAC `ring_sub l g ((h:A->B) lv) = ring_0 l` THENL
         [ASM_REWRITE_TAC[] THEN
          SUBGOAL_THEN `ring_0 l = (h:A->B)(ring_0 k)` SUBST1_TAC THENL
           [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN
            ASM_REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `curve_place (k,l) (h:A->B) R` ASSUME_TAC THENL
           [ASM_SIMP_TAC[]; ALL_TAC] THEN
          ASM_SIMP_TAC[CURVE_EVAL_CONST; RING_0; ABSOLUTE_VALUE_0] THEN
          REAL_ARITH_TAC;
          ALL_TAC] THEN
        ASM_CASES_TAC `(r:B->C) (ring_sub l g ((h:A->B) lv)) = ring_0 fb` THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
             `mu:A->real`;
           `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
           `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`;
               `nodes:(C->bool)->bool`;
           `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
           `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
           `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
           `ring_sub l g ((h:A->B) lv)`; `kp:A`] l_dega) THEN ASM_REWRITE_TAC[]
               THEN
          DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_CASES_TAC `(r':B->D) (ring_mul l (ring_inv l ((h:A->B) kp))
            (ring_sub l g (h lv))) = ring_0 fb'` THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
             `mu:A->real`;
           `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
           `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`;
               `nodes:(C->bool)->bool`;
           `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
           `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
           `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
           `ring_sub l g ((h:A->B) lv)`; `kp:A`] l_degb) THEN ASM_REWRITE_TAC[]
               THEN
          DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
            `mu:A->real`;
           `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
           `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`;
               `nodes:(C->bool)->bool`;
           `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
           `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
           `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
           `ring_sub l g ((h:A->B) lv)`; `kp:A`]
               CURVE_ANNULUS_ATTACHED_ORD_ADD_NONNEG_ABV_LE_ONE) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o C MP (ASSUME `(R:B->bool) IN dom`) o
                   SPEC `R:B->bool` o CONJUNCT1 o CONJUNCT2) THEN
        DISCH_THEN MATCH_MP_TAC THEN DISJ2_TAC THEN
        MP_TAC(MP (ASSUME `~((r:B->C) (ring_sub l g ((h:A->B) lv)) = ring_0 fb)
            ==> &1 <= curve_ord fb x (r(ring_sub l g ((h:A->B) lv)))`)
                  (ASSUME `~((r:B->C) (ring_sub l g ((h:A->B) lv)) = ring_0
                      fb)`)) THEN
        UNDISCH_TAC `&0 <= curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l
            ((h:A->B) kp)) (ring_sub l g (h lv))))` THEN
        INT_ARITH_TAC)) in
    prove
     (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
        cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
        g kp.
         field_extension (k,l) h /\ valuation_subring k v /\
         curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
         (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
         curve_annulus (k,l) h v (dom,t,q) /\
         curve_annulus (k,l) h v (dom,t',q) /\
         ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
         component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
         curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                                (cdom,nodes,pm) x /\
         component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
         curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                                (cdom',nodes',pm') x' /\
         (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                  ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t)))
                      /\
         curve_place_degree (subfield_generated fb (IMAGE s v),fb) I x = 1 /\
         (!Q. Q IN dom ==> curve_ord l Q g = &0) /\
         g IN w /\ ~(r g = ring_0 fb) /\ curve_ord fb x (r g) = &0 /\
         kp IN ring_carrier k /\ mu kp = &1 /\
         ring_mul l (ring_inv l (h kp)) g IN w' /\
         ~(r' (ring_mul l (ring_inv l (h kp)) g) = ring_0 fb') /\
         curve_ord fb' x' (r' (ring_mul l (ring_inv l (h kp)) g)) = &0
         ==> !R. R IN dom
                 ==> s(curve_eval (k,l) h R g) =
                     curve_eval (subfield_generated fb (IMAGE s v),fb) I x (r
                         g)`,
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism (k,l) (h:A->B)`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t) =
                  mu(curve_eval (k,l) h Q2 t))`
      ASSUME_TAC THENL
       [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN
           ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
        regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                         (cdom,nodes,pm)`;
          UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb':D ring,s') (w',r')
                         (cdom',nodes',pm')`] THEN
        REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `!y:B. (y IN w ==> y IN ring_carrier l) /\ (y IN w' ==> y IN ring_carrier
           l)`
      ASSUME_TAC THENL
       [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
          `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`))) THEN
        MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
          `regular_prolongation (k,l) (h:A->B) v (fb':D ring,s') (w',r')`)))
              THEN
        REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(kp:A = ring_0 k)` ASSUME_TAC THENL
       [DISCH_TAC THEN UNDISCH_TAC `(mu:A->real) kp = &1` THEN
        ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                     `dom:(B->bool)->bool`; `t:B`; `q:A`]
                         CURVE_ANNULUS_BASIC_FACTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
          `s:A->C`; `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_MUL_FACTS) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:C->bool) IN nodes` ASSUME_TAC THENL
       [UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q)
          (fb:C ring,s) (w,r) (cdom,nodes,pm) (x:C->bool)` THEN
        REWRITE_TAC[curve_annulus_attached] THEN DISCH_THEN(ACCEPT_TAC o
            CONJUNCT1);
        ALL_TAC] THEN
      SUBGOAL_THEN `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
          (x:C->bool)` ASSUME_TAC THENL
       [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                       (cdom,nodes,pm)` THEN
        REWRITE_TAC[component_chart] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `field (fb:C ring)` ASSUME_TAC THENL
       [UNDISCH_TAC `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
           (x:C->bool)` THEN
        REWRITE_TAC[curve_place; valuation_subring] THEN SIMP_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `?lv:A. lv IN v /\ s lv = curve_eval (subfield_generated fb
          (IMAGE (s:A->C) v),fb) I x ((r:B->C) g)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
           ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
           REGULAR_PROLONGATION_RESIDUE_FIELD_CARRIER) THEN ASM_REWRITE_TAC[]
           THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
            `I:C->C`; `x:C->bool`; `(r:B->C) g`]
               CURVE_EVAL_IN_CARRIER) THEN
        ASM_REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
        [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
         `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
         `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
         `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
         `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
         `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
         `g:B`; `kp:A`; `lv:A`] l_lt1f) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `curve_place (k,l) (h:A->B) R /\ curve_place_degree (k,l) h R = 1`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(lv:A) IN ring_carrier k /\ curve_eval (k,l) (h:A->B) R g IN
          v` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
             ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
             REGULAR_PROLONGATION_RESIDUE_FACTS) THEN ASM_SIMP_TAC[];
          MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
              `dom:(B->bool)->bool`; `t:B`;
                       `q:A`; `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
                       `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
                       `pm:(B->bool)->(C->bool)`; `x:C->bool`; `g:B`]
                           CURVE_ANNULUS_ATTACHED_EVAL_UNIT) THEN
                           ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN `(g:B) IN R /\ (h:A->B) (ring_neg k lv) IN R`
          STRIP_ASSUME_TAC
      THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
             CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
          ASM_SIMP_TAC[INT_LE_REFL];
          UNDISCH_TAC `curve_place (k,l) (h:A->B) R` THEN
              REWRITE_TAC[curve_place] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
          ASM_SIMP_TAC[RING_NEG]];
        ALL_TAC] THEN
      SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R (ring_sub l g (h lv)) = ring_sub
          k (curve_eval (k,l) (h:A->B) R g) lv`
      SUBST1_TAC THENL
       [SUBGOAL_THEN `ring_sub l g ((h:A->B) lv) = ring_add l g (h(ring_neg k
           lv))`
        SUBST1_TAC THENL
         [REWRITE_TAC[ring_sub] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
          FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[CURVE_EVAL_ADD; CURVE_EVAL_CONST; RING_NEG; ring_sub];
        ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R g IN ring_carrier k` ASSUME_TAC
          THENL
       [REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub k (curve_eval (k,l) (h:A->B) R g) lv IN v`
          ASSUME_TAC THENL
       [ASM_SIMP_TAC[RING_SUB; REAL_LT_IMP_LE]; ALL_TAC] THEN
      SUBGOAL_THEN `(s:A->C) (ring_sub k (curve_eval (k,l) (h:A->B) R g) lv) =
          ring_0 fb` MP_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
           ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
           REGULAR_PROLONGATION_RESIDUE_FACTS) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `ring_sub k (curve_eval (k,l) (h:A->B) R g) lv`
            o last o CONJUNCTS) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_CASES_TAC `ring_sub k (curve_eval (k,l) (h:A->B) R g) lv = ring_0 k`
            THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[RING_INV; RING_SUB; ABSOLUTE_VALUE_INV; REAL_NOT_LE] THEN
        MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
        ASM_SIMP_TAC[RING_SUB];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
          `s:A->C`; `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS)
          THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`curve_eval (k,l) (h:A->B) R g`; `lv:A`] o
          CONJUNCT1 o funpow 2 CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
      SUBGOAL_THEN `(s:A->C) (curve_eval (k,l) (h:A->B) R g) IN ring_carrier fb
          /\ (s:A->C) lv IN ring_carrier fb`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C
           ring`; `s:A->C`; `w:B->bool`; `r:B->C`]
           REGULAR_PROLONGATION_RESIDUE_FACTS) THEN ASM_SIMP_TAC[]; ALL_TAC]
           THEN
      UNDISCH_TAC `(s:A->C) lv IN ring_carrier fb` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0])) in
  let sneg = prove
     (`!(f:X->real) s. FINITE s /\ ~(s = {}) /\ (!x. x IN s ==> f x < &0)
                       ==> sum s f < &0`,
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`f:X->real`; `\x:X. (&0:real)`; `s:X->bool`] SUM_LT_ALL)
          THEN
      ASM_REWRITE_TAC[SUM_0]) in
    let mneg = prove
     (`!a b:real. &0 < a /\ b < &0 ==> a * b < &0`,
      REPEAT STRIP_TAC THEN MP_TAC(SPECL [`a:real`; `--b:real`] REAL_LT_MUL)
          THEN
      ASM_REAL_ARITH_TAC) in
    let pos1 = prove
     (`!a b:real. b < &0 /\ a * b < &0 ==> &0 < a`,
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`--a:real`; `--b:real`] REAL_LE_MUL) THEN
          ASM_REAL_ARITH_TAC) in
    let rz = prove
     (`!a b:real. b < &0 /\ &0 = a * b ==> a = &0`,
      MESON_TAC[REAL_ENTIRE; REAL_LT_IMP_NE]) in
    prove
   (`!k l (h:A->B) v (mu:A->real) dom t t' q (fb:C ring) (s:A->C) w (r:B->C)
      cdom nodes pm x (fb':D ring) (s':A->D) w' (r':B->D) cdom' nodes' pm' x'
      g kp.
       field_extension (k,l) h /\ valuation_subring k v /\
       curve_has_principal_divisors (k,l) h /\ absolute_value k mu /\
       (!a. a IN ring_carrier k ==> (a IN v <=> mu a <= &1)) /\
       curve_annulus (k,l) h v (dom,t,q) /\
       curve_annulus (k,l) h v (dom,t',q) /\
       ~(q = ring_0 k) /\ ring_mul l t' t = h q /\
       component_chart (k,l) h v (fb,s) (w,r) (cdom,nodes,pm) /\
       curve_annulus_attached (k,l) h v (dom,t,q) (fb,s) (w,r)
                              (cdom,nodes,pm) x /\
       curve_place_degree (subfield_generated fb (IMAGE s v),fb) I x = 1 /\
       component_chart (k,l) h v (fb',s') (w',r') (cdom',nodes',pm') /\
       curve_annulus_attached (k,l) h v (dom,t',q) (fb',s') (w',r')
                              (cdom',nodes',pm') x' /\
       (?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
                ~(mu(curve_eval (k,l) h Q1 t) = mu(curve_eval (k,l) h Q2 t))) /\
       (!Q. Q IN dom ==> &0 <= curve_ord l Q g) /\
       g IN w /\ ~(r g = ring_0 fb) /\
       kp IN ring_carrier k /\ mu kp = &1 /\
       ring_mul l (ring_inv l (h kp)) g IN w' /\
       ~(r' (ring_mul l (ring_inv l (h kp)) g) = ring_0 fb')
       ==> !R. R IN dom
               ==> curve_eval (k,l) h R g IN v /\
                   s(curve_eval (k,l) h R g) =
                   curve_eval (subfield_generated fb (IMAGE s v),fb) I x (r g)
                       /\
                   (curve_ord fb x (r g) = &0
                    ==> ~(curve_eval (k,l) h R g = ring_0 k) /\
                        ring_inv k (curve_eval (k,l) h R g) IN v)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `field k /\ field l /\ ring_homomorphism (k,l) (h:A->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[field_extension; FIELD_EXTENSION_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?Q1 Q2. Q1 IN dom /\ Q2 IN dom /\
              ~((mu:A->real)(curve_eval (k,l) (h:A->B) Q1 t) =
                mu(curve_eval (k,l) h Q2 t))`
    ASSUME_TAC THENL
     [MAP_EVERY EXISTS_TAC [`Q1:B->bool`; `Q2:B->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r) /\
      regular_prolongation (k,l) h v (fb':D ring,s') (w',r')`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                       (cdom,nodes,pm)`;
        UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb':D ring,s') (w',r')
                       (cdom',nodes',pm')`] THEN
      REWRITE_TAC[component_chart] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y:B. (y IN w ==> y IN ring_carrier l) /\ (y IN w' ==> y IN ring_carrier
         l)`
    ASSUME_TAC THENL
     [MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
        `regular_prolongation (k,l) (h:A->B) v (fb:C ring,s) (w,r)`))) THEN
      MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [regular_prolongation] (ASSUME
        `regular_prolongation (k,l) (h:A->B) v (fb':D ring,s') (w',r')`))) THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(kp:A = ring_0 k)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `(mu:A->real) kp = &1` THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`;
                   `dom:(B->bool)->bool`; `t:B`; `q:A`]
                       CURVE_ANNULUS_BASIC_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(kp:A) IN v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_REFL]; ALL_TAC] THEN
    MP_TAC(ISPECL
      [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
       `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
       `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
       `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
       `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
       `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
       `g:B`; `kp:A`] CURVE_ANNULUS_ATTACHED_ORD_ADD_NONNEG_ABV_LE_ONE) THEN
    ASM_REWRITE_TAC[REAL_LT_REFL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
                   `dom:(B->bool)->bool`; `t:B`; `q:A`] l_logt) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `log((mu:A->real) q) < &0` ASSUME_TAC THENL
     [MP_TAC(SPEC `Q1:B->bool` (ASSUME
       `!P. P IN dom ==> log((mu:A->real) q) < log(mu(curve_eval (k,l) (h:A->B)
           P t)) /\
                         log(mu(curve_eval (k,l) h P t)) < &0`)) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
      ALL_TAC] THEN
    X_GEN_TAC `R:B->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:C->bool) IN nodes` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_annulus_attached (k,l) (h:A->B) v (dom,t,q)
        (fb:C ring,s) (w,r) (cdom,nodes,pm) (x:C->bool)` THEN
      REWRITE_TAC[curve_annulus_attached] THEN DISCH_THEN(ACCEPT_TAC o
          CONJUNCT1);
      ALL_TAC] THEN
    SUBGOAL_THEN `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
        (x:C->bool)` ASSUME_TAC THENL
     [UNDISCH_TAC `component_chart (k,l) (h:A->B) v (fb:C ring,s) (w,r)
                     (cdom,nodes,pm)` THEN
      REWRITE_TAC[component_chart] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o funpow 3 CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field (fb:C ring)` ASSUME_TAC THENL
     [UNDISCH_TAC `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
         (x:C->bool)` THEN
      REWRITE_TAC[curve_place; valuation_subring] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `field_extension (subfield_generated fb (IMAGE (s:A->C) v),fb)
        I` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C) g IN ring_carrier fb` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
         `s:A->C`; `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_MUL_FACTS) THEN
         ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `curve_eval (k,l) (h:A->B) R g IN v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `{P | P IN dom /\ ~(curve_ord l P (g:B) = &0)} = {}` THENL
     [MP_TAC(ISPECL
        [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
       `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
       `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
       `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
       `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
       `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
       `g:B`; `kp:A`] CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
        [ASSUME `{P | P IN dom /\ ~(curve_ord l P (g:B) = &0)} = {}`; ASSUME
            `(mu:A->real) kp = &1`; LOG_1; REAL_ADD_LID;
         SUM_CLAUSES; ISUM_CLAUSES]) THEN
      SUBGOAL_THEN `curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l
          ((h:A->B) kp)) g)) = &0` ASSUME_TAC THENL
       [ONCE_REWRITE_TAC[int_eq] THEN REWRITE_TAC[int_of_num_th] THEN
        MATCH_MP_TAC rz THEN EXISTS_TAC `log((mu:A->real) q)` THEN
            ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `curve_ord fb x ((r:B->C) g) = &0` ASSUME_TAC THENL
       [UNDISCH_TAC `&0 = curve_ord fb x ((r:B->C) g) + curve_ord fb' x'
           ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) kp)) g))` THEN
           ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_THEN `&0 = curve_ord fb x ((r:B->C) g) + curve_ord fb' x'
          ((r':B->D) (ring_mul l (ring_inv l ((h:A->B) kp)) g))` (K ALL_TAC)
          THEN
      UNDISCH_THEN `&0 = real_of_int(curve_ord fb' x' ((r':B->D) (ring_mul l
          (ring_inv l ((h:A->B) kp)) g))) * log((mu:A->real) q)` (K ALL_TAC)
          THEN
      SUBGOAL_THEN `!Q. Q IN dom ==> curve_ord l Q (g:B) = &0` ASSUME_TAC THENL
       [X_GEN_TAC `Q:B->bool` THEN DISCH_TAC THEN
        UNDISCH_TAC `{P | P IN dom /\ ~(curve_ord l P (g:B) = &0)} = {}` THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        DISCH_THEN(MP_TAC o SPEC `Q:B->bool`) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
          [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
       `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
       `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
       `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
       `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
       `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
       `g:B`; `kp:A`] l_zf) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN
        ASM_REWRITE_TAC[];
        DISCH_TAC THEN MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
            `v:A->bool`; `dom:(B->bool)->bool`; `t:B`;
                     `q:A`; `fb:C ring`; `s:A->C`; `w:B->bool`; `r:B->C`;
                     `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
                     `pm:(B->bool)->(C->bool)`; `x:C->bool`; `g:B`]
                         CURVE_ANNULUS_ATTACHED_EVAL_UNIT) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `R:B->bool`) THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
      [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `mu:A->real`;
       `dom:(B->bool)->bool`; `t:B`; `t':B`; `q:A`; `fb:C ring`; `s:A->C`;
       `w:B->bool`; `r:B->C`; `cdom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
       `pm:(B->bool)->(C->bool)`; `x:C->bool`; `fb':D ring`; `s':A->D`;
       `w':B->bool`; `r':B->D`; `cdom':(B->bool)->bool`;
       `nodes':(D->bool)->bool`; `pm':(B->bool)->(D->bool)`; `x':D->bool`;
       `g:B`; `kp:A`] CURVE_ANNULUS_ATTACHED_SUM_ORD_LOG_ABV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE
      [ASSUME `(mu:A->real) kp = &1`; LOG_1; REAL_ADD_LID]) THEN
    SUBGOAL_THEN
     `!P. P IN {P | P IN dom /\ ~(curve_ord l P (g:B) = &0)}
          ==> &0 < real_of_int(curve_ord l P (g:B)) /\
              log((mu:A->real) q) < log(mu(curve_eval (k,l) (h:A->B) P t)) /\
              log(mu(curve_eval (k,l) h P t)) < &0`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `P:B->bool` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      REWRITE_TAC[GSYM int_of_num_th; GSYM int_lt] THEN
      SUBGOAL_THEN `&0 <= curve_ord l P (g:B)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(curve_ord l P (g:B) = &0)` THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `real_of_int(curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv
        l ((h:A->B) kp)) g))) * log((mu:A->real) q) < &0` ASSUME_TAC THENL
     [UNDISCH_TAC `sum {P | P IN dom /\ ~(curve_ord l P (g:B) = &0)}
       (\P. real_of_int (curve_ord l P (g:B)) *
            log ((mu:A->real) (curve_eval (k,l) (h:A->B) P t))) =
      real_of_int (curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l ((h:A->B)
          kp)) g))) * log((mu:A->real) q)` THEN DISCH_THEN(SUBST1_TAC o SYM)
          THEN
      MATCH_MP_TAC sneg THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC mneg THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l
        ((h:A->B) kp)) g))` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[int_lt] THEN REWRITE_TAC[int_of_num_th] THEN
      MATCH_MP_TAC pos1 THEN EXISTS_TAC `log((mu:A->real) q)` THEN
          ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord fb x ((r:B->C) g)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `sum {P | P IN dom /\ ~(curve_ord l P (g:B) = &0)} (\P. real_of_int
           (curve_ord l P (g:B)) * log((mu:A->real) q)) <
        real_of_int (curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l
            ((h:A->B) kp)) g))) * log((mu:A->real) q)`
      MP_TAC THENL
       [UNDISCH_TAC `sum {P | P IN dom /\ ~(curve_ord l P (g:B) = &0)}
       (\P. real_of_int (curve_ord l P (g:B)) *
            log ((mu:A->real) (curve_eval (k,l) (h:A->B) P t))) =
      real_of_int (curve_ord fb' x' ((r':B->D) (ring_mul l (ring_inv l ((h:A->B)
          kp)) g))) * log((mu:A->real) q)` THEN DISCH_THEN(SUBST1_TAC o SYM)
          THEN
        MATCH_MP_TAC SUM_LT_ALL THEN ASM_REWRITE_TAC[] THEN
        X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN BETA_TAC THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SUM_RMUL; GSYM int_isum] THEN ASM_REWRITE_TAC[int_add_th] THEN
      ONCE_REWRITE_TAC[int_lt] THEN REWRITE_TAC[int_of_num_th] THEN
      DISCH_TAC THEN MATCH_MP_TAC pos1 THEN EXISTS_TAC `log((mu:A->real) q)`
          THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < curve_ord fb x ((r:B->C) g) + curve_ord fb' x' ((r':B->D)
        (ring_mul l (ring_inv l ((h:A->B) kp)) g))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[INT_LT_ADD]; ALL_TAC] THEN
    SUBGOAL_THEN `(mu:A->real)(curve_eval (k,l) (h:A->B) R g) < &1` ASSUME_TAC
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      DISCH_TAC THEN UNDISCH_TAC `&0 < curve_ord fb x ((r:B->C) g)` THEN
          ASM_REWRITE_TAC[INT_LT_REFL]] THEN
    SUBGOAL_THEN `curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I x
        ((r:B->C) g) = ring_0 fb` SUBST1_TAC
    THENL
     [SUBGOAL_THEN `(r:B->C) g IN x` ASSUME_TAC THENL
       [MATCH_MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C
           ring`; `I:C->C`] CURVE_PLACE_MEM_OF_ORD_NONNEG) THEN
        ASM_SIMP_TAC[INT_LT_IMP_LE];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`;
          `I:C->C`; `x:C->bool`; `(r:B->C) g`]
             CURVE_EVAL_EQ_0) THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED)] THEN
      DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC `&0 < curve_ord fb x ((r:B->C) g)`
          THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
        `s:A->C`; `w:B->bool`; `r:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS)
        THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `curve_eval (k,l) (h:A->B) R g` o last o CONJUNCTS)
        THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_CASES_TAC `curve_eval (k,l) (h:A->B) R g = ring_0 k` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_INV; CURVE_EVAL_IN_CARRIER; ABSOLUTE_VALUE_INV;
        REAL_NOT_LE] THEN
    MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER]);;

let REGULAR_PROLONGATION_INV =
  let fl3 = prove
     (`!l y:B. field l /\ y IN ring_carrier l /\ ~(y = ring_0 l)
               ==> ring_mul l y (ring_inv l y) = ring_1 l`,
      FIELD_TAC)
    and fl4 = prove
     (`!f a b:C. field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
                 ring_mul f a b = ring_1 f
                 ==> b = ring_inv f a`,
      FIELD_TAC) in
    prove
   (`!k l (h:A->B) v (fb:C ring) (s:A->C) w (r:B->C) y.
       field_extension (k,l) h /\ valuation_subring k v /\
       regular_prolongation (k,l) h v (fb,s) (w,r) /\ field fb /\
       y IN w /\ ~(r y = ring_0 fb)
       ==> ring_inv l y IN w /\ r(ring_inv l y) = ring_inv fb (r y)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`;
                   `s:A->C`; `w:B->bool`; `r:B->C`]
                       REGULAR_PROLONGATION_MUL_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(MP_TAC o SPEC `y:B` o el 4 o CONJUNCTS o
                GEN_REWRITE_RULE I [regular_prolongation]) THEN
    ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
         [regular_prolongation]) THEN
      REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(r:B->C)(ring_1 l) = ring_1 fb` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [regular_prolongation]) THEN
      SIMP_TAC[ring_homomorphism; CONJUNCT2 SUBRING_GENERATED];
      ALL_TAC] THEN
    MATCH_MP_TAC fl4 THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ring_mul fb ((r:B->C) y) (r(ring_inv l y)) =
                  r(ring_mul l y (ring_inv l y))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[];
      SUBGOAL_THEN `ring_mul l y (ring_inv l y) = ring_1 (l:B ring)` SUBST1_TAC
      THENL [ASM_SIMP_TAC[fl3]; ASM_REWRITE_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* Orders of residues on a component chart                                   *)
(* ------------------------------------------------------------------------- *)

(* The divisor of a nonzero integral function, cut down to the component     *)
(* chart, pushes forward to the divisor of its residue off the nodes.        *)
let COMPONENT_CHART_ORD_RESIDUE_FIBRE_SUM = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm g q.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        g IN w /\ ~(r g = ring_0 fb) /\
        curve_place (subfield_generated fb (IMAGE s v),fb) I q /\
        ~(q IN nodes)
        ==> FINITE {P | P IN dom /\ pm P = q /\ ~(curve_ord l P g = &0)} /\
            isum {P | P IN dom /\ pm P = q /\ ~(curve_ord l P g = &0)}
                 (\P. curve_ord l P g) =
            curve_ord fb q (r g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [component_chart]) THEN
  SUBGOAL_THEN `(g:B) IN ring_carrier l /\ ~(g = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [regular_prolongation]) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[valuation_subring; subring_of; SUBSET]; ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B` o
    GEN_REWRITE_RULE I [curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `e:(B->bool)frag =
    mk_frag (\P. if P IN dom then dest_frag (d:(B->bool)frag) P else &0)` THEN
  SUBGOAL_THEN
   `!P. dest_frag (e:(B->bool)frag) P =
        if P IN dom then curve_ord l P (g:B) else &0`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `dest_frag (e:(B->bool)frag) =
      (\P. if P IN dom then dest_frag (d:(B->bool)frag) P else &0)`
    SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[GSYM(CONJUNCT2 frag_tybij)] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `frag_support (d:(B->bool)frag)` THEN
      REWRITE_TAC[FINITE_FRAG_SUPPORT; frag_support; SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
      GEN_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:(B->bool)frag`) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q:C->bool`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{P | P IN frag_support (e:(B->bool)frag) /\ pm P = (q:C->bool)} =
    {P | P IN dom /\ pm P = q /\ ~(curve_ord l P (g:B) = &0)}`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; frag_support; IN_ELIM_THM] THEN
    X_GEN_TAC `P:B->bool` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `frag_support (e:(B->bool)frag)` THEN
    REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
    ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; frag_support];
    MATCH_MP_TAC ISUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM]]);;

let COMPONENT_CHART_ORD_EQ_ONE_OF_FIBRE = prove
 (`!k l (h:A->B) v (fb:C ring) s w r dom nodes pm f P.
        component_chart (k,l) h v (fb,s) (w,r) (dom,nodes,pm) /\
        curve_has_principal_divisors (k,l) h /\
        f IN w /\ ~(r f = ring_0 fb) /\ P IN dom /\
        curve_ord fb (pm P) (r f) = &1 /\
        (!P'. P' IN dom /\ pm P' = pm P ==> f IN P') /\
        &0 < curve_ord l P f
        ==> curve_ord l P f = &1 /\
            !P'. P' IN dom /\ pm P' = pm P /\ ~(P' = P)
                 ==> curve_ord l P' f = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [component_chart]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w:B->bool`; `r:B->C`; `dom:(B->bool)->bool`; `nodes:(C->bool)->bool`;
    `pm:(B->bool)->(C->bool)`; `f:B`; `(pm:(B->bool)->(C->bool)) P`]
   COMPONENT_CHART_ORD_RESIDUE_FIBRE_SUM) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `S = {P' | P' IN dom /\ (pm:(B->bool)->(C->bool)) P' = pm P /\
              ~(curve_ord l P' (f:B) = &0)}` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!P'. P' IN S ==> &0 <= curve_ord l P' (f:B)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[CURVE_PLACE_ORD_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:B->bool) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\P'. curve_ord l P' (f:B)`; `S:(B->bool)->bool`;
                 `P:B->bool`] ISUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= isum (S DELETE P) (\P'. curve_ord l P' (f:B))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ISUM_POS_LE THEN ASM_SIMP_TAC[IN_DELETE]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l P (f:B) = &1 /\
                isum (S DELETE P) (\P'. curve_ord l P' (f:B)) = &0`
  STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\P'. curve_ord l P' (f:B)`; `S DELETE (P:B->bool)`]
    ISUM_POS_EQ_0) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE; INT_SUB_REFL]; ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `Q:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `curve_ord l Q (f:B) = &0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Q:B->bool`) THEN EXPAND_TAC "S" THEN
  ASM_REWRITE_TAC[IN_DELETE; IN_ELIM_THM]);;
