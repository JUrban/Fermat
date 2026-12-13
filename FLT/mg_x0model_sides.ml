(* ========================================================================= *)
(* The model of X_0(N q) at a prime q not dividing N: the two sides at the   *)
(* cusps. A place of the function field of level N q that is on the zero     *)
(* side is not on the infinity side.                                         *)
(*                                                                           *)
(* W is a place of modular_function_field_bar k0 hq (N * q) over an          *)
(* algebraically closed field k0 algebraic over the rationals, v a valuation *)
(* subring of k0 over q with a homomorphism red into a field k of            *)
(* characteristic q. W is on the infinity side when j - a has no zero at W   *)
(* for a in v and j(q^q) / j^q has at W a value in v that red maps to 1; on  *)
(* the zero side when the same holds for j(q^q) and j / j(q^q)^q.            *)
(*                                                                           *)
(* X0NQ_NOT_INFTY_SIDE_OF_ZERO_SIDE. Proof: W has degree 1, so functions     *)
(* regular at W have values in k0. Write t = j(q^q) / j^q and                *)
(* t' = j / j(q^q)^q, so that t j^q = j(q^q) and t' j(q^q)^q = j. On the     *)
(* infinity side j is not constant and has no value in v at W, and t has a   *)
(* value that red maps to 1; then t' is regular at W and red maps its value  *)
(* to 0 (CURVE_PLACE_SMALL_VALUE: 1/j has a value in the maximal ideal of v, *)
(* t' = (1/t)^q (1/j)^(q q - 1), and red vanishes exactly on the maximal     *)
(* ideal of v: X0NQ_RED_ZERO_IFF_NONUNIT, from the theorem of                *)
(* FLT/valuation_dim.ml on homomorphisms of a valuation ring of an           *)
(* algebraic extension of the rationals into a field of prime                *)
(* characteristic). On the zero side red maps the value of t' to 1.          *)
(*                                                                           *)
(* The file pins the numeral priorities after its needs lines and restores   *)
(* the interface and the type invention flag at its end.                     *)
(* ========================================================================= *)

let mg_x0model_sides_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_defs.ml";;
prioritize_int();;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
type_invention_error := false;;
needs "FLT/valuation_dim.ml";;
type_invention_error := true;;

let mg_x0model_sides_saved_interface = !the_interface;;
prioritize_int();; prioritize_real();; prioritize_complex();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* A field that is algebraic over the rationals has characteristic 0         *)
(* and is algebraic over its prime subfield.                                 *)
(* ------------------------------------------------------------------------- *)

let ALGEBRAIC_EXTENSION_RATIONAL_CHAR_0 =
  let alg = prove
   (`!(k:A ring) (h:real->A) x.
        algebraic_extension(rational_field,k) h /\ x IN ring_carrier k
        ==> algebraic_over(subfield_generated k {},k) I x`,
    REWRITE_TAC[algebraic_extension; field_extension] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:A`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ALGEBRAIC_OVER_RANGE] THEN
    ASM_SIMP_TAC[GSYM ALGEBRAIC_OVER_SUBFIELD_SUBRING_GENERATED;
                 FIELD_EXTENSION_REFL] THEN
    MP_TAC(ISPECL [`rational_field`; `k:A ring`; `h:real->A`]
      PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD] THEN
    SUBGOAL_THEN
     `subfield_generated rational_field {} =
      rational_field`
    SUBST1_TAC THENL
     [ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
      REWRITE_TAC[PRIME_SUBFIELD_SUBFIELD_GENERATED];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED]) in
  prove
   (`!(k:B ring) (h:real->B).
        algebraic_extension(rational_field,k) h
        ==> ring_char k = 0 /\
            algebraic_extension(subfield_generated k {},k) I`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_extension])
    THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[algebraic_extension; FIELD_EXTENSION_SUBFIELD_GENERATED]
    THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`rational_field`; `k:B ring`; `h:real->B`]
        RING_CHAR_EQ_0_FIELD_HOMOMORPHISM) THEN
      ASM_SIMP_TAC[FIELD_RATIONAL_FIELD; FIELD_IMP_NONTRIVIAL_RING] THEN
      ONCE_REWRITE_TAC[RATIONAL_FIELD_PRIME_SUBFIELD_EQ] THEN
      REWRITE_TAC[RING_CHAR_SUBFIELD_GENERATED; REAL_RING_CHAR];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC alg THEN
      EXISTS_TAC `h:real->B` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Cross powers in a field, homomorphisms on a subring, values at a place    *)
(* of degree 1 and a valuation subring of the constants.                     *)
(* ------------------------------------------------------------------------- *)

(* In a field, a y^n = x and b x^n = y with n n = m + 1 give                 *)
(* a = (1/b)^n (1/x)^m.                                                      *)
let RING_CROSS_CANCEL_LEMMA = RING_RULE
 `!r (x:A) a bn xm.
      x IN ring_carrier r /\ a IN ring_carrier r /\
      bn IN ring_carrier r /\ xm IN ring_carrier r /\
      ring_mul r a (ring_mul r bn (ring_mul r x xm)) = x
      ==> ring_mul r x (ring_mul r a (ring_mul r bn xm)) =
          ring_mul r x (ring_1 r)`;;

let FIELD_CROSS_POWERS = prove
 (`!l (x:B) y a b n m.
        field l /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        a IN ring_carrier l /\ b IN ring_carrier l /\
        ~(x = ring_0 l) /\
        ring_mul l a (ring_pow l y n) = x /\
        ring_mul l b (ring_pow l x n) = y /\
        n * n = SUC m
        ==> a = ring_mul l (ring_pow l (ring_inv l b) n)
                           (ring_pow l (ring_inv l x) m)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_pow l (y:B) n =
    ring_mul l (ring_pow l b n) (ring_mul l x (ring_pow l x m))`
  ASSUME_TAC THENL
   [UNDISCH_THEN `ring_mul l (b:B) (ring_pow l x n) = y`
     (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_POW; RING_POW_POW] THEN
    REWRITE_TAC[ring_pow];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul l (a:B) (ring_mul l (ring_pow l b n) (ring_pow l x m)) =
    ring_1 l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `x:B`] THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_1] THEN
    MATCH_MP_TAC RING_CROSS_CANCEL_LEMMA THEN
    ASM_SIMP_TAC[RING_POW] THEN
    UNDISCH_TAC `ring_mul l (a:B) (ring_pow l y n) = x` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:B ring`; `a:B`;
    `ring_mul l (ring_pow l (b:B) n) (ring_pow l x m)`]
   RING_LINV_UNIQUE) THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_INV_MUL; RING_INV_POW; RING_POW]);;

(* The laws of a homomorphism defined on a subring, in the operations of the *)
(* ambient ring.                                                             *)
let SUBRING_HOMOMORPHISM_LAWS = prove
 (`!(k:A ring) v (kk:C ring) (red:A->C).
        v subring_of k /\ ring_homomorphism(subring_generated k v,kk) red
        ==> red(ring_0 k) = ring_0 kk /\ red(ring_1 k) = ring_1 kk /\
            (!x. x IN v ==> red x IN ring_carrier kk) /\
            (!x y. x IN v /\ y IN v
                   ==> red(ring_mul k x y) = ring_mul kk (red x) (red y)) /\
            (!x n. x IN v
                   ==> red(ring_pow k x n) = ring_pow kk (red x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; SUBRING_GENERATED;
                  RING_POW_SUBRING_GENERATED] THEN
  STRIP_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

(* A function with a nonzero value t0 at a rational place is a unit there,   *)
(* and its inverse has the value 1/t0.                                       *)
let CURVE_PLACE_UNIT_VALUE = prove
 (`!k l (h:A->B) P b t0.
        field_extension (k,l) h /\ curve_place (k,l) h P /\
        curve_place_degree (k,l) h P = 1 /\
        b IN P /\ t0 IN ring_carrier k /\ ~(t0 = ring_0 k) /\
        (b = h t0 \/ &0 < curve_ord l P (ring_sub l b (h t0)))
        ==> curve_eval (k,l) h P b = t0 /\ ~(b = ring_0 l) /\
            curve_ord l P b = &0 /\ ring_inv l b IN P /\
            curve_eval (k,l) h P (ring_inv l b) = ring_inv k t0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(b:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P b = t0` ASSUME_TAC THENL
   [ASM_CASES_TAC `b = (h:A->B) t0` THENL
     [ASM_SIMP_TAC[CURVE_EVAL_CONST];
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `b:B`;
                     `t0:A`] CURVE_EVAL_EQ_CONST) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(b:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`;
                   `ring_0 k:A`] CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[RING_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l (P:B->bool) b = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `b:B`]
      CURVE_EVAL_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `b:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `b:B`]
      CURVE_PLACE_UNIT_ORD) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `b:B`]
      CURVE_EVAL_INV) THEN
    ASM_SIMP_TAC[]]);;

(* Let v be a valuation subring of k and x a function that is not constant   *)
(* and has at the rational place P no value in v: ord_P (x - c) <= 0 for     *)
(* every c in v.                                                             *)
(* Then 1/x is regular at P and its value lies in the maximal ideal of v.    *)
let CURVE_PLACE_INFINITE_INV_VALUE = prove
 (`!k l (h:A->B) v P x.
        field_extension (k,l) h /\ valuation_subring k v /\
        curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
        x IN ring_carrier l /\
        (!c. c IN ring_carrier k ==> ~(x = h c)) /\
        (!c. c IN v ==> curve_ord l P (ring_sub l x (h c)) <= &0)
        ==> ~(x = ring_0 l) /\ ring_inv l x IN P /\
            curve_eval (k,l) h P (ring_inv l x) IN v /\
            (curve_eval (k,l) h P (ring_inv l x) = ring_0 k \/
             ~(ring_inv k (curve_eval (k,l) h P (ring_inv l x)) IN v))`,
  let le_tm = `(<=):int->int->bool` in
  let HYP_LE c = FIRST_ASSUM(MP_TAC o SPEC c o check (fun th ->
    can (find_term ((=) le_tm)) (concl th))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(h:A->B)(ring_0 k) = ring_0 l` ASSUME_TAC THENL
   [ASM_SMT_TAC[field_extension; ring_monomorphism; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:B = ring_0 l)` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_0]; ALL_TAC] THEN
  SUBGOAL_THEN `curve_ord l (P:B->bool) x <= &0` ASSUME_TAC THENL
   [HYP_LE `ring_0 k:A` THEN
    SUBGOAL_THEN
     `ring_0 k IN (v:A->bool) /\ ring_sub l (x:B) (h(ring_0 k:A)) = x`
     (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[IN_SUBRING_0; RING_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv l (x:B) IN ring_carrier l /\ ~(ring_inv l x = ring_0 l) /\
    ring_mul l x (ring_inv l x) = ring_1 l /\
    curve_ord l (P:B->bool) (ring_inv l x) = --(curve_ord l P x)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_RINV] THEN
    MATCH_MP_TAC CURVE_ORD_INV THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`ring_inv l (x:B)`,`u:B`) THEN X_GEN_TAC `u:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:B) IN P` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = curve_eval (k,l) (h:A->B) P u` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN REWRITE_TAC[CURVE_EVAL_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `c:A = ring_0 k` THENL
   [ASM_SMT_TAC[IN_SUBRING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(~q ==> p) /\ ~q ==> p /\ ~q`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `curve_ord l (P:B->bool) x = &0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`]
      CURVE_EVAL_EQ_0) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `u:B`]
      CURVE_PLACE_ORD_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN P` ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_MEM_OF_ORD_NONNEG THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `l:B ring`; `h:A->B`] THEN
    ASM_REWRITE_TAC[INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `curve_eval (k,l) (h:A->B) P x = ring_inv k c` ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN
    ASM_REWRITE_TAC[CURVE_EVAL_IN_CARRIER] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`;
                   `u:B`] CURVE_EVAL_MUL) THEN
    ASM_SIMP_TAC[CURVE_EVAL_1] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `x:B`;
                 `ring_inv k c:A`] CURVE_EVAL_EQ_CONST) THEN
  ASM_SIMP_TAC[RING_INV] THEN HYP_LE `ring_inv k c:A` THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; INT_ARITH_TAC]);;

(* Two functions x, y with a y^n = x and b x^n = y, n n = m + 1, m not 0. At *)
(* a rational place P where x has no value in the valuation subring v and b  *)
(* has a value that reduces to 1, the function a is regular and its value    *)
(* lies in the maximal ideal of v (the kernel of red).                       *)
let CURVE_PLACE_SMALL_VALUE = prove
 (`!k l (h:A->B) v (kk:C ring) (red:A->C) P x y a b n m.
        field_extension (k,l) h /\ valuation_subring k v /\ field kk /\
        ring_homomorphism(subring_generated k v,kk) red /\
        (!c. c IN v ==> (red c = ring_0 kk <=>
                         c = ring_0 k \/ ~(ring_inv k c IN v))) /\
        curve_place (k,l) h P /\ curve_place_degree (k,l) h P = 1 /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        a IN ring_carrier l /\ b IN ring_carrier l /\
        (!c. c IN ring_carrier k ==> ~(x = h c)) /\
        ring_mul l a (ring_pow l y n) = x /\
        ring_mul l b (ring_pow l x n) = y /\
        n * n = SUC m /\ ~(m = 0) /\
        (!c. c IN v ==> curve_ord l P (ring_sub l x (h c)) <= &0) /\
        (?t0. t0 IN v /\ red t0 = ring_1 kk /\ b IN P /\
              (b = h t0 \/ &0 < curve_ord l P (ring_sub l b (h t0))))
        ==> a IN P /\ curve_eval (k,l) h P a IN v /\
            red(curve_eval (k,l) h P a) = ring_0 kk`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `t0:A`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN `(v:A->bool) subring_of k` ASSUME_TAC THENL
   [ASM_SMT_TAC[valuation_subring]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `kk:C ring`; `red:A->C`]
    SUBRING_HOMOMORPHISM_LAWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(t0:A) IN ring_carrier k /\ ~(t0 = ring_0 k) /\ ring_inv k t0 IN v`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[SUBRING_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(ring_1 kk:C = ring_0 kk)` ASSUME_TAC THENL
     [ASM_SMT_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `t0:A` o check (fun th ->
      can (find_term ((=) `ring_inv (k:A ring)`)) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `b:B`; `t0:A`]
    CURVE_PLACE_UNIT_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `P:B->bool`;
                 `x:B`] CURVE_PLACE_INFINITE_INV_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `red(curve_eval (k,l) (h:A->B) P (ring_inv l x)):C = ring_0 kk`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `ring_inv (k:A ring)`)) (concl th))) THEN
  MP_TAC(ISPECL [`l:B ring`; `x:B`; `y:B`; `a:B`; `b:B`; `n:num`; `m:num`]
    FIELD_CROSS_POWERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_pow l (ring_inv l (b:B)) n IN P /\
    ring_pow l (ring_inv l (x:B)) m IN P`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_SUBRING_MUL; CURVE_EVAL_MUL; CURVE_EVAL_POW;
               IN_SUBRING_POW] THEN
  ASM_SIMP_TAC[IN_SUBRING_POW; RING_POW_ZERO; RING_MUL_RZERO; RING_POW]);;

(* ------------------------------------------------------------------------- *)
(* Quotients in a field; j and j(q^n) are not constants.                     *)
(* ------------------------------------------------------------------------- *)

(* Quotients in a field.                                                     *)
let RING_DIV_MUL_LEMMA = RING_RULE
 `!r (x:A) y iy.
      x IN ring_carrier r /\ y IN ring_carrier r /\ iy IN ring_carrier r /\
      ring_mul r iy y = ring_1 r
      ==> ring_mul r (ring_mul r x iy) y = x`;;

let FIELD_DIV_BASICS = prove
 (`!r (x:A) y.
        field r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
        ~(y = ring_0 r)
        ==> ring_div r x y IN ring_carrier r /\
            ring_mul r (ring_div r x y) y = x /\
            (~(x = ring_0 r) ==> ~(ring_div r x y = ring_0 r))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `ring_inv r (y:A) IN ring_carrier r /\ ~(ring_inv r y = ring_0 r) /\
    ring_mul r (ring_inv r y) y = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_LINV]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN
  MATCH_MP_TAC RING_DIV_MUL_LEMMA THEN ASM_REWRITE_TAC[]);;

(* j and j(q^n) over a field are not constants.                              *)
let MODULAR_JQ_NOT_CONST = prove
 (`!(k:A ring) n c.
        field k /\ ~(n = 0) /\ c IN ring_carrier k
        ==> ~(modular_jq k = laurent_const k c) /\
            ~(laurent_qexpand k n (modular_jq k) = laurent_const k c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_1 k:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_NONTRIVIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(&n:int) divides (&n * -- &1) /\ (&n * -- &1) div (&n:int) = -- &1 /\
    ~(&n * -- &1:int = &0)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
      ASM_REWRITE_TAC[INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
      ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jq (k:A ring) IN ring_carrier(laurent_field k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULAR_JQ]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPEC `k:A ring` MODULAR_JQ_COEFF_NEG1) THEN
    ASM_SIMP_TAC[LAURENT_CONST; INT_ARITH `~(-- &1:int = &0)`] THEN
    ASM_MESON_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `modular_jq (k:A ring)`]
      LAURENT_QEXPAND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `&n * -- &1:int` o CONJUNCT2) THEN
    ASM_SIMP_TAC[LAURENT_CONST; MODULAR_JQ_COEFF_NEG1] THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The kernel of the reduction on a valuation ring over q.                   *)
(* ------------------------------------------------------------------------- *)

(* For a valuation subring v over q of a field k0 that is algebraic over the *)
(* rationals, a homomorphism red of v into a field of characteristic q is    *)
(* zero exactly at the nonunits of v.                                        *)
let X0NQ_RED_ZERO_IFF_NONUNIT = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q v m (red:B->A).
        algebraic_extension(rational_field,k0) hq /\ prime q /\
        valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
        ring_homomorphism(subring_generated k0 v,k) red
        ==> !c. c IN v
                ==> (red c = ring_0 k <=>
                     c = ring_0 k0 \/ ~(ring_inv k0 c IN v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ALGEBRAIC_EXTENSION_RATIONAL_CHAR_0) THEN
  MP_TAC(ISPECL [`k0:B ring`; `k:A ring`; `v:B->bool`; `m:B->bool`;
                 `red:B->A`; `q:num`; `c:B`]
    ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_EQ_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `v:B->bool`; `m:B->bool`]
    VALUATION_SUBRING_MAXIMAL_IDEAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* Such a homomorphism is zero on the maximal ideal of v.                    *)
let X0NQ_RED_ZERO_ON_MAXIMAL_IDEAL = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) q v m (red:B->A) t0.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\
       valuation_lies_over k0 (v,m) q /\
   field k /\ ring_char k = q /\
   ring_homomorphism(subring_generated k0 v,k) red /\ t0 IN m
   ==> red t0 = ring_0 k`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP ALGEBRAIC_EXTENSION_RATIONAL_CHAR_0) THEN
  MATCH_MP_TAC ALGEBRAIC_VALUATION_SUBRING_HOMOMORPHISM_MAXIMAL THEN
  MAP_EVERY EXISTS_TAC [`k0:B ring`; `v:B->bool`; `m:B->bool`; `q:num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The functions j, j(q^q), t = j(q^q)/j^q and t' = j/j(q^q)^q of level N q. *)
(* ------------------------------------------------------------------------- *)

(* The field of level N q is an extension of k0; j, j(q^q), t and t' lie in  *)
(* it; j is not a constant; t j^q = j(q^q) and t' j(q^q)^q = j.              *)
let X0NQ_SIDE_FUNCTIONS = prove
 (`!(k0:B ring) (hq:real->B) N q.
        field k0 /\ ring_homomorphism(rational_field,k0) hq /\
        prime q /\ ~(N = 0)
        ==> field_extension
             (k0,modular_function_field_bar k0 hq (N * q))
             (laurent_const k0) /\
            modular_jbar k0 hq IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            modular_jnbar k0 hq q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            (!c. c IN ring_carrier k0
                 ==> ~(modular_jbar k0 hq = laurent_const k0 c)) /\
            prolong_tuple_t_infty k0 hq N q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            prolong_tuple_t_zero k0 hq N q IN
            ring_carrier(modular_function_field_bar k0 hq (N * q)) /\
            ring_mul (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_infty k0 hq N q)
              (ring_pow (modular_function_field_bar k0 hq (N * q))
                 (modular_jbar k0 hq) q) = modular_jnbar k0 hq q /\
            ring_mul (modular_function_field_bar k0 hq (N * q))
              (prolong_tuple_t_zero k0 hq N q)
              (ring_pow (modular_function_field_bar k0 hq (N * q))
                 (modular_jnbar k0 hq q) q) = modular_jbar k0 hq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASSUME_TAC FIELD_RATIONAL_FIELD THEN
  REWRITE_TAC[PROLONG_TUPLE_T_INFTY; PROLONG_TUPLE_T_ZERO] THEN
  ABBREV_TAC `FF = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  SUBGOAL_THEN `field_extension (k0:B ring,FF) (laurent_const k0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "FF" THEN REWRITE_TAC[modular_function_field_bar] THEN
    ASM_SIMP_TAC[X0_FUNCTION_FIELD_FULL_BASE_CHANGE; X0_FULL_FIELD_EXTENSION];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(FF:(((1->num)->B)#((1->num)->B)->bool)ring)`
  ASSUME_TAC THENL [ASM_SMT_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN `modular_jbar (k0:B ring) hq IN ring_carrier FF`
  ASSUME_TAC THENL
   [EXPAND_TAC "FF" THEN REWRITE_TAC[modular_function_field_bar] THEN
    MATCH_MP_TAC MODULAR_JBAR_IN_BASE_CHANGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_jnbar (k0:B ring) hq q IN ring_carrier FF`
  ASSUME_TAC THENL
   [EXPAND_TAC "FF" THEN
    REWRITE_TAC[modular_function_field_bar; MODULAR_JNBAR;
                laurent_base_change] THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN
    ASM_SIMP_TAC[LAURENT_COEFFMAP; LAURENT_QEXPAND; MODULAR_JQ; IN_UNION] THEN
    DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
    MATCH_MP_TAC X0_FULL_QEXPAND_MODULAR_JQ THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!c. c IN ring_carrier k0
         ==> ~(modular_jbar (k0:B ring) hq = laurent_const k0 c)) /\
    (!c. c IN ring_carrier k0
         ==> ~(modular_jnbar (k0:B ring) hq q = laurent_const k0 c))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `modular_jbar (k0:B ring) hq = modular_jq k0 /\
      modular_jnbar k0 hq q = laurent_qexpand k0 q (modular_jq k0)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ASM_SIMP_TAC[MODULAR_JBAR; MODULAR_JNBAR; MODULAR_JQ_COEFFMAP;
                   MODULAR_JQ_COEFFMAP_QEXPAND];
      ASM_MESON_TAC[MODULAR_JQ_NOT_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `laurent_const k0 (ring_0 k0:B) = ring_0 FF` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_EXTENSION_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(modular_jbar (k0:B ring) hq = ring_0 FF) /\
    ~(modular_jnbar (k0:B ring) hq q = ring_0 FF)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`FF:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `modular_jnbar (k0:B ring) hq q`;
    `ring_pow FF (modular_jbar (k0:B ring) hq) q`] FIELD_DIV_BASICS) THEN
  MP_TAC(ISPECL
   [`FF:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `modular_jbar (k0:B ring) hq`;
    `ring_pow FF (modular_jnbar (k0:B ring) hq q) q`] FIELD_DIV_BASICS) THEN
  ASM_SIMP_TAC[RING_POW; INTEGRAL_DOMAIN_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* A place on the zero side is not on the infinity side.                     *)
(* ------------------------------------------------------------------------- *)

let X0NQ_NOT_INFTY_SIDE_OF_ZERO_SIDE = prove
 (`!(k:A ring) (k0:B ring) (hq:real->B) N q v m (red:B->A)
    (sp:((((1->num)->B)#((1->num)->B)->bool)->bool)->
    ((((1->num)->A)#((1->num)->A)->bool)->bool))
    (sppic:(((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool)->
    (((((1->num)->A)#((1->num)->A)->bool)->bool)frag->bool)) W.
   field k0 /\ algebraically_closed_field k0 /\
       algebraic_extension(rational_field,k0) hq /\ prime q /\ ~(N = 0) /\
       valuation_lies_over k0 (v,m) q /\ field k /\ ring_char k = q /\
       ring_homomorphism(subring_generated k0 v,k) red /\
       hecke_alpha_bar_integral k0 hq N q /\ hecke_beta_bar_integral k0 hq
       N q /\ place_specialization k k0 hq N q v m red sp sppic /\
       curve_place (k0,modular_function_field_bar k0 hq (N * q))
       (laurent_const k0) W /\ prolong_tuple_is_zero_side k k0 hq N q v red
       W
   ==> ~(prolong_tuple_is_infty_side k k0 hq N q v red W)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[PROLONG_TUPLE_IS_ZERO_SIDE; PROLONG_TUPLE_IS_INFTY_SIDE;
              PROLONG_TUPLE_IS_CUSPIDAL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `tz:B`
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over]) THEN
  SUBGOAL_THEN `ring_homomorphism(rational_field,k0) (hq:real->B)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `algebraic_extension(rational_field,k0) (hq:real->B)` THEN
    REWRITE_TAC[algebraic_extension; field_extension; ring_monomorphism] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tz:B) IN ring_carrier k0` ASSUME_TAC THENL
   [UNDISCH_TAC `(tz:B) IN v` THEN
    UNDISCH_TAC `valuation_subring (k0:B ring) v` THEN
    REWRITE_TAC[valuation_subring; subring_of; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `k0:B ring`; `hq:real->B`; `q:num`; `v:B->bool`;
                 `m:B->bool`; `red:B->A`] X0NQ_RED_ZERO_IFF_NONUNIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?r. q * q = SUC r /\ ~(r = 0)` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `q * q - 1` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    MP_TAC(SPECL [`2`; `q:num`; `2`; `q:num`] LE_MULT2) THEN
    ASM_REWRITE_TAC[] THEN SPEC_TAC(`q * q`,`u:num`) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N:num`; `q:num`]
    X0NQ_SIDE_FUNCTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `FF = modular_function_field_bar (k0:B ring) hq (N * q)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_place_degree (k0:B ring,FF) (laurent_const k0) W = 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CURVE_PLACE_DEGREE_ALGCLOSED THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `N * q`]
      CURVE_OVER_MODULAR_FUNCTION_FIELD_BAR) THEN
    ASM_SIMP_TAC[MULT_EQ_0; PRIME_IMP_NZ] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CURVE_OVER_IMP) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `FF:(((1->num)->B)#((1->num)->B)->bool)ring`;
    `laurent_const (k0:B ring)`; `v:B->bool`; `k:A ring`; `red:B->A`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `modular_jbar (k0:B ring) hq`; `modular_jnbar (k0:B ring) hq q`;
    `prolong_tuple_t_zero (k0:B ring) hq N q`;
    `prolong_tuple_t_infty (k0:B ring) hq N q`; `q:num`; `r:num`]
    CURVE_PLACE_SMALL_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `curve_eval (k0:B ring,FF) (laurent_const k0) W
      (prolong_tuple_t_zero k0 hq N q) = tz`
  SUBST_ALL_TAC THENL
   [ASM_CASES_TAC
     `prolong_tuple_t_zero (k0:B ring) hq N q = laurent_const k0 tz` THENL
     [ASM_SIMP_TAC[CURVE_EVAL_CONST];
      MP_TAC(ISPECL
       [`k0:B ring`; `FF:(((1->num)->B)#((1->num)->B)->bool)ring`;
        `laurent_const (k0:B ring)`;
        `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
        `prolong_tuple_t_zero (k0:B ring) hq N q`; `tz:B`]
        CURVE_EVAL_EQ_CONST) THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `(red:B->A) tz = ring_0 k` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL]);;

the_interface := mg_x0model_sides_saved_interface;;
type_invention_error := mg_x0model_sides_saved_tie;;
