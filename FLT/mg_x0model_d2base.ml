(* ========================================================================= *)
(* Lemmas for the laws d1 and d2 of the place map of a fibre model of        *)
(* X_0(N q): general algebra, and facts on the function fields of X_0(N)     *)
(* that rest on no premise.                                                  *)
(*                                                                           *)
(* General lemmas: VALUATION_SUBRING_MEM_OF_MUL_COMPLEMENTS (x y and         *)
(* (1 - x) (1 - y) in a valuation ring force x and y into it);               *)
(* ADDITIVE_MAPS_EQ_ONE_OF_TWO (an additive map that agrees at every point   *)
(* with one of two additive maps agrees with one of them everywhere);        *)
(* FIELD_PRODUCT_SUB_POW_SIMPLE_ROOT (over an infinite field, if the         *)
(* product of the (g - t w)^(e w) over a finite set, with the e w adding up  *)
(* to q + 1, is (g - b)^q (g - a) for all g and a, b differ, then exactly    *)
(* one w has t w = a, and its e is 1).                                       *)
(*                                                                           *)
(* FIBRE_VALUES_LAWS puts these together for a family of value maps on an    *)
(* additive set: each member of the family agrees with one of the two        *)
(* reference maps, and when these differ somewhere exactly one member        *)
(* agrees with the first, with e = 1.                                        *)
(*                                                                           *)
(* On the function fields: X0NQ_EVAL_ALPHA_RESTRICT (the value at a place    *)
(* of level N q of a function of level N is its value at the restriction     *)
(* of the place along the inclusion), X0_FROB_PLACE_EVAL_COEFFMAP (the       *)
(* value at the Frobenius image of a place of the series with the q-th       *)
(* powers of the coefficients of x is the q-th power of the value of x).     *)
(* ========================================================================= *)

let mg_x0model_d2base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_x0model_strict_lib.ml";;
type_invention_error := false;;
needs "FLT/mg_x0model_kronecker.ml";;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := false;;
needs "FLT/heckefibregeompic0.ml";;
type_invention_error := true;;

let mg_x0model_d2base_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* If x y and                                                                *)
(* (1 - x) (1 - y) lie in a valuation ring of a field, so do x and y. (If x  *)
(* is outside, 1 / x and then y = (x y) / x are nonunits, so 1 - y is a      *)
(* unit and 1 - x = (1 - x) (1 - y) / (1 - y) is inside.)                    *)
(* ------------------------------------------------------------------------- *)

let VALUATION_SUBRING_MEM_OF_MUL_COMPLEMENTS =
  let lemma = prove
   (`!(kf:A ring) vr x y.
          valuation_subring kf vr /\
          x IN ring_carrier kf /\ y IN ring_carrier kf /\
          ring_mul kf x y IN vr /\
          ring_mul kf (ring_sub kf (ring_1 kf) x) (ring_sub kf (ring_1 kf) y)
          IN vr
          ==> x IN vr`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [valuation_subring]) THEN
    ASM_CASES_TAC `(x:A) IN vr` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `maximal_ideal (subring_generated kf vr)
        {z:A | z IN vr /\ (z = ring_0 kf \/ ~(ring_inv kf z IN vr))}`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[VALUATION_SUBRING_MAXIMAL_IDEAL]; ALL_TAC] THEN
    ABBREV_TAC
     `m = {z:A | z IN vr /\ (z = ring_0 kf \/ ~(ring_inv kf z IN vr))}` THEN
    ABBREV_TAC `r = subring_generated kf (vr:A->bool)` THEN
    SUBGOAL_THEN `ring_carrier r = (vr:A->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN MATCH_MP_TAC CARRIER_SUBRING_GENERATED_SUBRING THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_ideal r (m:A->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[maximal_ideal; proper_ideal]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:A. z IN m <=>
            z IN vr /\ (z = ring_0 kf \/ ~(ring_inv kf z IN vr))`
    (LABEL_TAC "M") THENL
     [EXPAND_TAC "m" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `!z:A. z IN vr ==> z IN ring_carrier kf` ASSUME_TAC THENL
     [ASM_SMT_TAC[subring_of; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `~(x:A = ring_0 kf)` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_SUBRING_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv kf (x:A) IN vr` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_inv kf (x:A) IN m` ASSUME_TAC THENL
     [USE_THEN "M" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISJ2_TAC] THEN
      SUBGOAL_THEN `ring_inv kf (ring_inv kf (x:A)) = x`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN m` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `y:A = ring_mul r (ring_mul kf x y) (ring_inv kf x)` SUBST1_TAC
      THENL
       [EXPAND_TAC "r" THEN REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
        MATCH_MP_TAC(RING_RULE
         `(x:A) IN ring_carrier kf /\ y IN ring_carrier kf /\
          xinv IN ring_carrier kf /\ ring_mul kf x xinv = ring_1 kf
          ==> y = ring_mul kf (ring_mul kf x y) xinv`) THEN
        ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(y:A) IN vr` ASSUME_TAC THENL
     [UNDISCH_TAC `(y:A) IN m` THEN
      USE_THEN "M" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `w:A = ring_sub kf (ring_1 kf) y` THEN
    SUBGOAL_THEN `(w:A) IN vr` ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC IN_SUBRING_SUB THEN
      ASM_SIMP_TAC[IN_SUBRING_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((w:A) IN m)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `ring_1 kf:A IN m` MP_TAC THENL
       [SUBGOAL_THEN `ring_1 kf:A = ring_add r w y` SUBST1_TAC THENL
         [EXPAND_TAC "r" THEN EXPAND_TAC "w" THEN
          REWRITE_TAC[CONJUNCT2 SUBRING_GENERATED] THEN
          MATCH_MP_TAC(RING_RULE
           `(y:A) IN ring_carrier kf
            ==> ring_1 kf = ring_add kf (ring_sub kf (ring_1 kf) y) y`) THEN
          FIRST_ASSUM ACCEPT_TAC;
          MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC[]];
        USE_THEN "M" (fun th -> REWRITE_TAC[th]) THEN
        ASM_SIMP_TAC[RING_INV_1; FIELD_NONTRIVIAL; IN_SUBRING_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:A = ring_0 kf) /\ ring_inv kf w IN vr`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~((w:A) IN m)` THEN
      USE_THEN "M" (fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub kf (ring_1 kf) (x:A) IN vr` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub kf (ring_1 kf) (x:A) =
        ring_mul kf (ring_mul kf (ring_sub kf (ring_1 kf) x) w)
                    (ring_inv kf w)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC(RING_RULE
         `(u:A) IN ring_carrier kf /\ w IN ring_carrier kf /\
          wi IN ring_carrier kf /\ ring_mul kf w wi = ring_1 kf
          ==> u = ring_mul kf (ring_mul kf u w) wi`) THEN
        ASM_SIMP_TAC[RING_SUB; RING_1; RING_INV; FIELD_MUL_RINV];
        MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `~((x:A) IN vr)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `x:A = ring_sub kf (ring_1 kf) (ring_sub kf (ring_1 kf) x)` SUBST1_TAC
    THENL
     [MATCH_MP_TAC(RING_RULE
       `(x:A) IN ring_carrier kf
        ==> x = ring_sub kf (ring_1 kf) (ring_sub kf (ring_1 kf) x)`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC IN_SUBRING_SUB THEN ASM_SIMP_TAC[IN_SUBRING_1]]) in
  prove
   (`!(kf:A ring) vr x y.
          valuation_subring kf vr /\
          x IN ring_carrier kf /\ y IN ring_carrier kf /\
          ring_mul kf x y IN vr /\
          ring_mul kf (ring_sub kf (ring_1 kf) x) (ring_sub kf (ring_1 kf) y)
          IN vr
          ==> x IN vr /\ y IN vr`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`kf:A ring`; `vr:A->bool`; `x:A`; `y:A`] lemma) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC(ISPECL [`kf:A ring`; `vr:A->bool`; `y:A`; `x:A`] lemma) THEN
      SUBGOAL_THEN
       `ring_mul kf (y:A) x = ring_mul kf x y /\
        ring_mul kf (ring_sub kf (ring_1 kf) y) (ring_sub kf (ring_1 kf) x) =
        ring_mul kf (ring_sub kf (ring_1 kf) x) (ring_sub kf (ring_1 kf) y)`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      CONJ_TAC THEN MATCH_MP_TAC RING_MUL_SYM THEN
      ASM_SIMP_TAC[RING_SUB; RING_1]]);;

(* ------------------------------------------------------------------------- *)
(* A map that is additive on a set closed under an addition, and agrees      *)
(* at every point with one of two additive maps, agrees with one of them     *)
(* at all points.                                                            *)
(* (A group is not the union of two proper subgroups.)                       *)
(* ------------------------------------------------------------------------- *)

let ADDITIVE_MAPS_EQ_ONE_OF_TWO = prove
 (`!(k:A ring) (s:B->bool) (add:B->B->B) f a b.
        (!x y. x IN s /\ y IN s
               ==> add x y IN s /\
                   f (add x y) = ring_add k (f x) (f y) /\
                   a (add x y) = ring_add k (a x) (a y) /\
                   b (add x y) = ring_add k (b x) (b y)) /\
        (!x. x IN s
             ==> f x IN ring_carrier k /\ a x IN ring_carrier k /\
                 b x IN ring_carrier k) /\
        (!x. x IN s ==> f x = a x \/ f x = b x)
        ==> (!x. x IN s ==> f x = a x) \/ (!x. x IN s ==> f x = b x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ADD")
   (CONJUNCTS_THEN2 (LABEL_TAC "CAR") (LABEL_TAC "OR"))) THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x1:B` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `x2:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(f:B->A) x1 = b x1 /\ f x2 = a x2` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((b:B->A) x1 = a x1) /\ ~((a:B->A) x2 = b x2)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:B->A) x1 IN ring_carrier k /\ (b:B->A) x1 IN ring_carrier k /\
    a x2 IN ring_carrier k /\ b x2 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  USE_THEN "ADD" (MP_TAC o SPECL [`x1:B`; `x2:B`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "OR" (MP_TAC o SPEC `(add:B->B->B) x1 x2`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_ADD_RCANCEL; RING_ADD_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* A value g that occurs among the t w, with positive exponent, is a root    *)
(* of the product of the (g - t w)^(e w): if that product is                 *)
(* (g - b)^q (g - a), then g is a or b.                                      *)
(* ------------------------------------------------------------------------- *)

let FIELD_PRODUCT_SUB_POW_ROOT = prove
 (`!(k:A ring) (s:K->bool) (e:K->num) (t:K->A) a b q g w.
        field k /\ FINITE s /\ w IN s /\ 1 <= e w /\ t w = g /\
        g IN ring_carrier k /\ a IN ring_carrier k /\ b IN ring_carrier k /\
        ring_product k s (\w. ring_pow k (ring_sub k g (t w)) (e w)) =
        ring_mul k (ring_pow k (ring_sub k g b) q) (ring_sub k g a)
        ==> g = a \/ g = b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `ring_product (k:A ring) s
      (\w:K. ring_pow k (ring_sub k g (t w)) (e w)) = ring_0 k`
  MP_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0] THEN EXISTS_TAC `w:K` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_ZERO] THEN
    SUBGOAL_THEN `~(e (w:K) = 0)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `1 <= e (w:K)` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; RING_POW; RING_SUB;
               INTEGRAL_DOMAIN_POW_EQ_0; RING_SUB_EQ_0] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* In an infinite field, for a <> b and m >= 1, some g other than a, b has   *)
(* (g - a)^m <> (g - b)^m: otherwise the injective map g |-> (g - a) /       *)
(* (g - b) would send all g other than a, b to m-th roots of unity.          *)
(* ------------------------------------------------------------------------- *)

let FIELD_SUB_POW_NE_EXISTS =
  let mob_inj = prove
   (`!f g g' a b:A.
        field f /\ g IN ring_carrier f /\ g' IN ring_carrier f /\
        a IN ring_carrier f /\ b IN ring_carrier f /\
        ~(a = b) /\ ~(g = b) /\ ~(g' = b) /\
        ring_mul f (ring_sub f g a) (ring_inv f (ring_sub f g b)) =
        ring_mul f (ring_sub f g' a) (ring_inv f (ring_sub f g' b))
        ==> g = g'`,
    FIELD_TAC) in
  prove
   (`!(k:A ring) a b m.
        field k /\ INFINITE(ring_carrier k) /\ 1 <= m /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b)
        ==> ?g. g IN ring_carrier k /\ ~(g = a) /\ ~(g = b) /\
                ~(ring_pow k (ring_sub k g a) m =
                  ring_pow k (ring_sub k g b) m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "H" o REWRITE_RULE[NOT_EXISTS_THM;
      TAUT `~(p /\ q /\ r /\ ~s) <=> p /\ q /\ r ==> s`]) THEN
    UNDISCH_TAC `INFINITE(ring_carrier(k:A ring))` THEN
    REWRITE_TAC[INFINITE] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(a:A) INSERT b INSERT (ring_carrier k DIFF {a,b})` THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    REWRITE_TAC[FINITE_INSERT] THEN
    ABBREV_TAC
     `mob = \g:A. ring_mul k (ring_sub k g a)
                              (ring_inv k (ring_sub k g b))` THEN
    MP_TAC(ISPECL [`mob:A->A`; `ring_carrier k DIFF {a:A,b}`]
      FINITE_IMAGE_INJ_EQ) THEN
    ANTS_TAC THENL
     [EXPAND_TAC "mob" THEN
      REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
      MAP_EVERY X_GEN_TAC [`g:A`; `g':A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC(ISPECL [`k:A ring`; `g:A`; `g':A`; `a:A`; `b:A`]
        mob_inj) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x:A | x IN ring_carrier k /\ ring_pow k x m = ring_1 k}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `m:num`] ROOTS_OF_UNITY_BOUND) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DIFF; IN_INSERT; NOT_IN_EMPTY;
                IN_ELIM_THM; DE_MORGAN_THM] THEN
    X_GEN_TAC `g:A` THEN STRIP_TAC THEN
    EXPAND_TAC "mob" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub k g a IN ring_carrier k /\
      ring_sub k g b IN ring_carrier k /\
      ~(ring_sub k (g:A) b = ring_0 k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_SUB; RING_SUB_EQ_0]; ALL_TAC] THEN
    USE_THEN "H" (MP_TAC o SPEC `g:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `ga:A = ring_sub k g a` THEN
    ABBREV_TAC `gb:A = ring_sub k g b` THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_POW; RING_INV; GSYM RING_INV_POW] THEN
    MATCH_MP_TAC FIELD_MUL_RINV THEN
    ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Over an infinite field let the product over a finite set s of the (g - t  *)
(* w)^(e w), all                                                             *)
(* e w positive with sum q + 1, be (g - b)^q (g - a) for every g, a <> b.    *)
(* Then exactly one w in s has t w = a, and its exponent is 1. (Each t w is  *)
(* a or b; with n1, n2 the sums of the e w over the two kinds the identity   *)
(* reads (g - a)^n1 (g - b)^n2 = (g - b)^q (g - a); n1 is not 0 by g = a,    *)
(* and n1 > 1 would give (g - a)^(n1 - 1) = (g - b)^(n1 - 1) for all other   *)
(* g.)                                                                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_PRODUCT_SUB_POW_SIMPLE_ROOT =
  let canc = prove
   (`!f x y u z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        u IN ring_carrier f /\ z IN ring_carrier f /\
        ~(u = ring_0 f) /\ ~(z = ring_0 f) /\
        ring_mul f (ring_mul f x u) z = ring_mul f (ring_mul f z y) u
        ==> x = y`,
    FIELD_TAC) in
  prove
   (`!(k:A ring) (s:K->bool) (e:K->num) (t:K->A) a b q.
        field k /\ INFINITE(ring_carrier k) /\ FINITE s /\
        (!w. w IN s ==> t w IN ring_carrier k /\ 1 <= e w) /\
        a IN ring_carrier k /\ b IN ring_carrier k /\ ~(a = b) /\
        nsum s e = q + 1 /\
        (!g. g IN ring_carrier k
             ==> ring_product k s
                   (\w. ring_pow k (ring_sub k g (t w)) (e w)) =
                 ring_mul k (ring_pow k (ring_sub k g b) q)
                            (ring_sub k g a))
        ==> ?w1. w1 IN s /\ t w1 = a /\ e w1 = 1 /\
                 !w. w IN s /\ t w = a ==> w = w1`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      STRIP_ASSUME_TAC th THEN
      LABEL_TAC "TE" (el 3 (CONJUNCTS th)) THEN
      LABEL_TAC "ID" (el 8 (CONJUNCTS th))) THEN
    SUBGOAL_THEN `!w:K. w IN s ==> t w = (a:A) \/ t w = b` (LABEL_TAC "AB")
    THENL
     [X_GEN_TAC `w:K` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `s:K->bool`; `e:K->num`; `t:K->A`; `a:A`; `b:A`;
        `q:num`; `(t:K->A) w`; `w:K`] FIELD_PRODUCT_SUB_POW_ROOT) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `FINITE {w:K | w IN s /\ t w = (a:A)} /\
      FINITE {w:K | w IN s /\ ~(t w = (a:A))} /\
      DISJOINT {w:K | w IN s /\ t w = (a:A)} {w | w IN s /\ ~(t w = a)} /\
      {w:K | w IN s /\ t w = (a:A)} UNION {w | w IN s /\ ~(t w = a)} = s`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_RESTRICT] THEN SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `s1 = {w:K | w IN s /\ t w = (a:A)}` THEN
    ABBREV_TAC `s2 = {w:K | w IN s /\ ~(t w = (a:A))}` THEN
    SUBGOAL_THEN
     `(!w:K. w IN s1 <=> w IN s /\ t w = (a:A)) /\
      (!w:K. w IN s2 <=> w IN s /\ ~(t w = (a:A)))`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["s1"; "s2"] THEN REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `nsum (s1:K->bool) e + nsum s2 e = q + 1` ASSUME_TAC THENL
     [ASM_SMT_TAC[NSUM_UNION]; ALL_TAC] THEN
    ABBREV_TAC `n1 = nsum (s1:K->bool) e` THEN
    ABBREV_TAC `n2 = nsum (s2:K->bool) e` THEN
    SUBGOAL_THEN
     `!g:A. g IN ring_carrier k
            ==> ring_mul k (ring_pow k (ring_sub k g a) n1)
                           (ring_pow k (ring_sub k g b) n2) =
                ring_mul k (ring_pow k (ring_sub k g b) q) (ring_sub k g a)`
    (LABEL_TAC "FI") THENL
     [X_GEN_TAC `g:A` THEN DISCH_TAC THEN
      USE_THEN "ID" (MP_TAC o SPEC `g:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`k:A ring`; `\w:K. ring_pow k (ring_sub k (g:A) (t w)) (e w)`;
        `s1:K->bool`; `s2:K->bool`] RING_PRODUCT_UNION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      BINOP_TAC THENL
       [EXPAND_TAC "n1" THEN
        MP_TAC(ISPECL [`k:A ring`; `s1:K->bool`; `e:K->num`;
                       `ring_sub k (g:A) a`] RING_PRODUCT_NSUM) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `w:K` THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
        EXPAND_TAC "n2" THEN
        MP_TAC(ISPECL [`k:A ring`; `s2:K->bool`; `e:K->num`;
                       `ring_sub k (g:A) b`] RING_PRODUCT_NSUM) THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC[];
          DISCH_THEN SUBST1_TAC] THEN
        MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `w:K` THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        SUBGOAL_THEN `(t:K->A) w = b` SUBST1_TAC THENL
         [ASM_SMT_TAC[]; REFL_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(n1 = 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      REMOVE_THEN "FI" (MP_TAC o SPEC `a:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_POW_0; RING_MUL_LID; RING_MUL_RZERO;
                   RING_POW; RING_SUB; FIELD_POW_EQ_0; RING_SUB_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `n1 = 1` ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      SUBGOAL_THEN `?m. 1 <= m /\ n1 = m + 1 /\ q = n2 + m`
      STRIP_ASSUME_TAC THENL
       [EXISTS_TAC `n1 - 1` THEN
        UNDISCH_TAC `n1 + n2 = q + 1` THEN
        UNDISCH_TAC `~(n1 = 1)` THEN UNDISCH_TAC `~(n1 = 0)` THEN
        ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `m:num`]
        FIELD_SUB_POW_NE_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
      UNDISCH_TAC
       `~(ring_pow k (ring_sub k (g:A) a) m =
          ring_pow k (ring_sub k g b) m)` THEN
      REWRITE_TAC[] THEN
      REMOVE_THEN "FI" (MP_TAC o SPEC `g:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_POW_ADD; RING_POW_1; RING_SUB] THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `ring_pow k (ring_sub k (g:A) a) m`;
        `ring_pow k (ring_sub k (g:A) b) m`; `ring_sub k (g:A) a`;
        `ring_pow k (ring_sub k (g:A) b) n2`] canc) THEN
      ASM_SIMP_TAC[RING_POW; RING_SUB; RING_SUB_EQ_0; FIELD_POW_EQ_0];
      ALL_TAC] THEN
    SUBGOAL_THEN `?w1:K. w1 IN s1` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(SET_RULE `~(s = {}) ==> ?x:K. x IN s`) THEN DISCH_TAC THEN
      UNDISCH_TAC `nsum (s1:K->bool) e = n1` THEN
      ASM_REWRITE_TAC[NSUM_CLAUSES] THEN ARITH_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `w1:K` THEN
    SUBGOAL_THEN `(w1:K) IN s /\ (t:K->A) w1 = a` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`e:K->num`; `s1:K->bool`; `w1:K`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `e (w1:K) = 1 /\ nsum (s1 DELETE w1) e = 0`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `e (w1:K) + nsum (s1 DELETE w1) e = 1` THEN
      SUBGOAL_THEN `1 <= e (w1:K)` MP_TAC THENL
       [ASM_SMT_TAC[]; ARITH_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:K` THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`e:K->num`; `s1 DELETE (w1:K)`; `w:K`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
    SUBGOAL_THEN `1 <= e (w:K)` MP_TAC THENL
     [ASM_SMT_TAC[]; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The two lemmas above for a family of value maps tv w (w in a finite set   *)
(* s, with exponents e w) and two reference maps av, bw on a set bs with an  *)
(* addition, all additive, such that for every x in bs and every g the       *)
(* product of the (g - tv w x)^(e w) is (g - bw x)^q (g - av x). Then each   *)
(* tv w is av or is bw on bs; and if k is infinite, the e w add up to q + 1  *)
(* and av, bw differ somewhere, exactly one w has tv w = av on bs, with      *)
(* e w = 1.                                                                  *)
(* ------------------------------------------------------------------------- *)

let FIBRE_VALUES_LAWS = prove
 (`!(k:A ring) (s:K->bool) (e:K->num) (bs:B->bool) (add:B->B->B)
    (tv:K->B->A) av bw q.
        field k /\ FINITE s /\
        (!w. w IN s ==> 1 <= e w) /\
        (!x y. x IN bs /\ y IN bs
               ==> add x y IN bs /\
                   av (add x y) = ring_add k (av x) (av y) /\
                   bw (add x y) = ring_add k (bw x) (bw y)) /\
        (!w x y. w IN s /\ x IN bs /\ y IN bs
                 ==> tv w (add x y) = ring_add k (tv w x) (tv w y)) /\
        (!x. x IN bs ==> av x IN ring_carrier k /\ bw x IN ring_carrier k) /\
        (!w x. w IN s /\ x IN bs ==> tv w x IN ring_carrier k) /\
        (!x g. x IN bs /\ g IN ring_carrier k
               ==> ring_product k s
                     (\w. ring_pow k (ring_sub k g (tv w x)) (e w)) =
                   ring_mul k (ring_pow k (ring_sub k g (bw x)) q)
                              (ring_sub k g (av x)))
        ==> (!w. w IN s
                 ==> (!x. x IN bs ==> tv w x = av x) \/
                     (!x. x IN bs ==> tv w x = bw x)) /\
            (INFINITE(ring_carrier k) /\ nsum s e = q + 1 /\
             (?y. y IN bs /\ ~(av y = bw y))
             ==> ?w1. w1 IN s /\ e w1 = 1 /\
                      (!x. x IN bs ==> tv w1 x = av x) /\
                      !w. w IN s /\ (!x. x IN bs ==> tv w x = av x)
                          ==> w = w1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "E" (el 2 (CONJUNCTS th)) THEN
    LABEL_TAC "AD" (el 3 (CONJUNCTS th)) THEN
    LABEL_TAC "TAD" (el 4 (CONJUNCTS th)) THEN
    LABEL_TAC "AC" (el 5 (CONJUNCTS th)) THEN
    LABEL_TAC "TC" (el 6 (CONJUNCTS th)) THEN
    LABEL_TAC "ID" (el 7 (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `!w:K. w IN s
          ==> (!x:B. x IN bs ==> (tv:K->B->A) w x = av x) \/
              (!x. x IN bs ==> tv w x = bw x)`
  (LABEL_TAC "DI") THENL
   [X_GEN_TAC `w:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `bs:B->bool`; `add:B->B->B`; `(tv:K->B->A) w`;
      `av:B->A`; `bw:B->A`] ADDITIVE_MAPS_EQ_ONE_OF_TWO) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(tv:K->B->A) w x IN ring_carrier k /\
        (av:B->A) x IN ring_carrier k /\ (bw:B->A) x IN ring_carrier k /\
        1 <= e (w:K)`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      USE_THEN "ID" (MP_TAC o SPECL [`x:B`; `(tv:K->B->A) w x`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
      MATCH_MP_TAC(ISPECL
       [`k:A ring`; `s:K->bool`; `e:K->num`; `\w:K. (tv:K->B->A) w x`;
        `(av:B->A) x`; `(bw:B->A) x`; `q:num`; `(tv:K->B->A) w x`; `w:K`]
       FIELD_PRODUCT_SUB_POW_ROOT) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "DI" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `s:K->bool`; `e:K->num`; `\w:K. (tv:K->B->A) w y`;
    `(av:B->A) y`; `(bw:B->A) y`; `q:num`]
   FIELD_PRODUCT_SUB_POW_SIMPLE_ROOT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      X_GEN_TAC `g:A` THEN DISCH_TAC THEN
      USE_THEN "ID" (MATCH_MP_TAC o SPECL [`y:B`; `g:A`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:K` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w1:K` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "DI" (MP_TAC o SPEC `w1:K`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `~q ==> p \/ q ==> p`) THEN
    DISCH_THEN(MP_TAC o SPEC `y:B`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:K` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The value at a place W of the function field of X_0(N q) of a function x  *)
(* of level N is the value of x at the restriction of W along the inclusion  *)
(* (the instance of CURVE_EVAL_RESTRICT of FLT/curverestrict.ml).            *)
(* ------------------------------------------------------------------------- *)

let X0NQ_EVAL_ALPHA_RESTRICT = prove
 (`!(k0:B ring) (hq:real->B) N q W x.
        field k0 /\ algebraically_closed_field k0 /\
        ring_homomorphism(rational_field,k0) hq /\ ~(N = 0) /\ prime q /\
        curve_place (k0,modular_function_field_bar k0 hq (N * q))
                    (laurent_const k0) W /\
        curve_place (k0,modular_function_field_bar k0 hq N)
                    (laurent_const k0)
          {y | y IN ring_carrier(modular_function_field_bar k0 hq N) /\
               hecke_alpha_bar k0 N q y IN W} /\
        x IN ring_carrier(modular_function_field_bar k0 hq N) /\ x IN W
        ==> curve_eval (k0,modular_function_field_bar k0 hq (N * q))
                       (laurent_const k0) W x =
            curve_eval (k0,modular_function_field_bar k0 hq N)
                       (laurent_const k0)
              {y | y IN ring_carrier(modular_function_field_bar k0 hq N) /\
                   hecke_alpha_bar k0 N q y IN W} x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hecke_alpha_bar] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k0:B ring`; `hq:real->B`; `q:num`; `N:num`]
    FINITE_ALONG_HECKE_ALPHA_BAR_OF_PRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MP_TAC(ISPECL
   [`k0:B ring`; `modular_function_field_bar (k0:B ring) hq N`;
    `modular_function_field_bar (k0:B ring) hq (N * q)`;
    `laurent_const (k0:B ring)`; `hecke_alpha_bar (k0:B ring) N q`;
    `{y | y IN ring_carrier(modular_function_field_bar (k0:B ring) hq N) /\
          y IN W}`;
    `W:(((1->num)->B)#((1->num)->B)->bool)->bool`;
    `x:((1->num)->B)#((1->num)->B)->bool`] CURVE_EVAL_RESTRICT) THEN
  SUBGOAL_THEN
   `hecke_alpha_bar (k0:B ring) N q o laurent_const k0 = laurent_const k0`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; hecke_alpha_bar]; ALL_TAC] THEN
  ASM_SIMP_TAC[hecke_alpha_bar; IN_ELIM_THM;
               MODULAR_FUNCTION_FIELD_BAR_EXTENSION;
               MODULAR_FUNCTION_FIELD_BAR_PLACE_DEGREE_ONE]);;

(* ------------------------------------------------------------------------- *)
(* The Frobenius image F y of a place y of the function field of X_0(N)      *)
(* over an algebraically closed field of characteristic q: if the series     *)
(* with the q-th powers of the coefficients of x lies in F y, then x lies    *)
(* in y and the value of that series at F y is the q-th power of the value   *)
(* of x at y. (Its substitution of T^q is x^q; beside X0_FROB_PLACE_EVAL.)   *)
(* ------------------------------------------------------------------------- *)

let X0_FROB_PLACE_EVAL_COEFFMAP = prove
 (`!(k:A ring) q N y x.
        algebraically_closed_field k /\ prime q /\ ring_char k = q /\
        ~(N = 0) /\
        curve_place (k,x0_function_field k N) (laurent_const k) y /\
        x IN ring_carrier(x0_function_field k N) /\
        laurent_coeffmap (k,k) (\c. ring_pow k c q) x IN
        frob_on_places_geom_level k q N y
        ==> x IN y /\
            curve_eval (k,x0_function_field k N) (laurent_const k)
              (frob_on_places_geom_level k q N y)
              (laurent_coeffmap (k,k) (\c. ring_pow k c q) x) =
            ring_pow k
              (curve_eval (k,x0_function_field k N) (laurent_const k) y x)
              q`,
  let yv = `y:(((1->num)->A)#((1->num)->A)->bool)->bool`
  and xv = `x:((1->num)->A)#((1->num)->A)->bool` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; yv]
    CURVE_PLACE_FROB_ON_PLACES_GEOM_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; yv;
                 `laurent_coeffmap (k,k) (\c:A. ring_pow k c q) x`]
    X0_FROB_PLACE_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `q:num`; `N:num`; xv]
    X0_FUNCTION_FIELD_QEXPAND_COEFFMAP_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `
            (x:((1->num)->A)#((1->num)->A)->bool) IN
            (y:(((1->num)->A)#((1->num)->A)->bool)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                   `laurent_const (k:A ring)`; yv; xv; `q:num`]
      CURVE_PLACE_POW_MEM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`; yv]
    CURVE_EVAL_RING_HOMOMORPHISM) THEN
  ASM_SIMP_TAC[X0_FUNCTION_FIELD_EXTENSION;
               X0_FUNCTION_FIELD_PLACE_DEGREE_ALGCLOSED] THEN
  DISCH_THEN(MP_TAC o SPECL [xv; `q:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW) THEN
  REWRITE_TAC[RING_POW_SUBRING_GENERATED] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `x0_function_field (k:A ring) N`;
                 `laurent_const (k:A ring)`; yv] CURVE_PLACE_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING]);;

the_interface := mg_x0model_d2base_saved_interface;;
type_invention_error := mg_x0model_d2base_saved_tie;;
