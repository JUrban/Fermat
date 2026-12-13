(* ========================================================================= *)
(* Frobenius-fixed divisors in a fixed divisor class (Lang's theorem for the *)
(* Frobenius twist, through Hilbert 90), with no new constant. For k         *)
(* algebraically closed, l with principal divisors and L(0) = h(k), and a    *)
(* semilinear g acting on k by a |-> a^q with finite orbits on l: if g . d - *)
(* d is principal, some g-fixed d' has d - d' principal.                     *)
(*                                                                           *)
(* Route. Write e i for FST(group_pow G g i). Every place has a finite orbit *)
(* (the images of w under the powers of g fixing an element of order 1 at w  *)
(* are zeros of it; CURVE_SEMILINEAR_PLACE_PERIOD), so some e r fixes d and  *)
(* f, where div f = g . d - d. Let n be the least period of g on the field E *)
(* fixed by e r (RING_ENDOMORPHISM_MINIMAL_PERIOD); n divides r and e 0,     *)
(* ..., e (n - 1) are distinct on E. The norm N(f) = f e1(f) ... e(n-1)(f)   *)
(* is fixed by g, its r/n-th power has divisor e r . d - d = 0, so N(f) has  *)
(* no zeros or poles and is a nonzero constant h c0 (L(0) = h(k);            *)
(* CURVE_SEMILINEAR_NORM_DIVISOR). A root u of u^M = c0^-1, M the sum of the *)
(* q^i for i < n, gives N(f h(u)) = 1, and Hilbert 90 (HILBERT_90_ITERATES,  *)
(* by Dedekind's independence of the characters e i on E,                    *)
(* Library/fieldtheory.ml's RING_HOMOMORPHISMS_INDEPENDENT) gives y nonzero  *)
(* with f h(u) g(y) = y. Then d' = d + div y is fixed and d - d' = div(1/y). *)
(* The case q = 0 needs no special treatment (q EXP 0 = 1, so M >= 1). The   *)
(* generic lemmas are stated for any family e of ring homomorphisms of l     *)
(* with e 0 = I and e (i + j) = e i o e j.                                   *)
(*                                                                           *)
(* g . d is frag_extend (frag_of o IMAGE (FST g)) d. Every hypothesis of the *)
(* main statement is used, and q may be any number.                          *)
(* ========================================================================= *)

needs "FLT/curvegalois.ml";;
needs "FLT/curvelspace.ml";;

(* ------------------------------------------------------------------------- *)
(* Iterates, the pigeonhole principle and a shifted sum                      *)
(* ------------------------------------------------------------------------- *)

let FINITE_SEQUENCE_REPEAT = prove
 (`!(f:num->A) s. FINITE s /\ (!n. f n IN s) ==> ?i j. i < j /\ f i = f j`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x y. (f:num->A) x = f y ==> x = y` ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN DISCH_TAC THEN
    DISJ_CASES_TAC(SPECL [`x:num`; `y:num`] LT_CASES) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:num->A` INFINITE_IMAGE_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `(:num)`) THEN
  REWRITE_TAC[num_INFINITE; INFINITE] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV]);;

let ACTION_PERIOD_MULT = prove
 (`!(f:num->A->A) m x.
        (!y. f 0 y = y) /\ (!i j y. f (i + j) y = f i (f j y)) /\ f m x = x
        ==> !n. f (m * n) x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[MULT_CLAUSES]);;

let RING_SUM_LT_SHIFT_SUC = prove
 (`!r (t:num->A) n.
        (!i. t i IN ring_carrier r)
        ==> ring_add r (ring_sum r {i | i < n} (\i. t(SUC i))) (t 0) =
            ring_add r (ring_sum r {i | i < n} t) (t n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN
  ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_SUM_CLAUSES; FINITE_NUMSEG_LT;
               IN_ELIM_THM; LT_REFL] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_add (r:A ring) s1 t0 = ring_add r s0 tn
    ==> ring_add r (ring_add r ts s1) t0 = ring_add r (ring_add r tn s0) ts`))
  THEN ASM_REWRITE_TAC[RING_SUM]);;

let RING_ENDOMORPHISM_FAMILY_BASICS = prove
 (`!l (e:num->B->B).
        (!i. ring_homomorphism(l,l) (e i))
        ==> (!i y. y IN ring_carrier l ==> e i y IN ring_carrier l) /\
            (!i. e i (ring_0 l) = ring_0 l) /\
            (!i. e i (ring_1 l) = ring_1 l) /\
            (!i y. y IN ring_carrier l
                   ==> e i (ring_neg l y) = ring_neg l (e i y)) /\
            (!i y z. y IN ring_carrier l /\ z IN ring_carrier l
                     ==> e i (ring_add l y z) = ring_add l (e i y) (e i z)) /\
            (!i y z. y IN ring_carrier l /\ z IN ring_carrier l
                     ==> e i (ring_mul l y z) = ring_mul l (e i y) (e i z))`,
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  MESON_TAC[]);;

let RING_PRODUCT_ITERATES_ADD = prove
 (`!l (e:num->B->B) x a b.
        (!i. ring_homomorphism(l,l) (e i)) /\
        (!i j y. e (i + j) y = e i (e j y)) /\
        x IN ring_carrier l
        ==> ring_product l {i | i < a + b} (\i. e i x) =
            ring_mul l (ring_product l {i | i < a} (\i. e i x))
                       (e a (ring_product l {i | i < b} (\i. e i x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ENDOMORPHISM_FAMILY_BASICS) THEN
  SPEC_TAC(`b:num`,`b:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ADD_CLAUSES; NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES;
                 RING_MUL_RID; RING_PRODUCT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ADD_CLAUSES; NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES;
               FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL; RING_PRODUCT] THEN
  MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(SPEC_ALL RING_MUL_AC))) THEN
  ASM_SIMP_TAC[RING_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a semilinear automorphism                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_SEMILINEAR_GROUP_MUL_COMPONENTS = prove
 (`!k l (h:A->B) x y.
        FST(group_mul (curve_semilinear_group (k,l) h) x y) = FST x o FST y /\
        SND(group_mul (curve_semilinear_group (k,l) h) x y) = SND x o SND y`,
  REWRITE_TAC[FORALL_PAIR_THM; CURVE_SEMILINEAR_GROUP; FST; SND]);;

let CURVE_SEMILINEAR_GROUP_ID_COMPONENTS = prove
 (`!k l (h:A->B).
        FST(group_id (curve_semilinear_group (k,l) h)) = I /\
        SND(group_id (curve_semilinear_group (k,l) h)) = I`,
  REWRITE_TAC[CURVE_SEMILINEAR_GROUP; FST; SND]);;

let CURVE_SEMILINEAR_GROUP_POW_ADD = prove
 (`!k l (h:A->B) g m n.
        FST(group_pow (curve_semilinear_group (k,l) h) g (m + n)) =
        FST(group_pow (curve_semilinear_group (k,l) h) g m) o
        FST(group_pow (curve_semilinear_group (k,l) h) g n)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; ADD_CLAUSES;
      CURVE_SEMILINEAR_GROUP_MUL_COMPONENTS;
                  CURVE_SEMILINEAR_GROUP_ID_COMPONENTS; I_O_ID; o_ASSOC]);;

let CURVE_SEMILINEAR_GROUP_POW_SND = prove
 (`!k l (h:A->B) g q.
        (!a. a IN ring_carrier k ==> SND g a = ring_pow k a q)
        ==> !n a. a IN ring_carrier k
                  ==> SND(group_pow (curve_semilinear_group (k,l) h) g n) a =
                      ring_pow k a (q EXP n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[group_pow; CURVE_SEMILINEAR_GROUP_ID_COMPONENTS;
      CURVE_SEMILINEAR_GROUP_MUL_COMPONENTS; o_THM;
              I_THM; EXP] THEN
  ASM_SIMP_TAC[RING_POW_1; RING_POW; RING_POW_POW] THEN
  REWRITE_TAC[MULT_SYM]);;

let CURVE_SEMILINEAR_GROUP_INV_COMPONENTS = prove
 (`!k l (h:A->B) x.
        x IN group_carrier(curve_semilinear_group (k,l) h)
        ==> FST(group_inv (curve_semilinear_group (k,l) h) x) o FST x = I /\
            FST x o FST(group_inv (curve_semilinear_group (k,l) h) x) = I`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`curve_semilinear_group (k,l) (h:A->B)`;
                 `x:(B->B)#(A->A)`] GROUP_MUL_LINV) THEN
  MP_TAC(ISPECL [`curve_semilinear_group (k,l) (h:A->B)`;
                 `x:(B->B)#(A->A)`] GROUP_MUL_RINV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `FST:(B->B)#(A->A)->B->B`) THEN
  REWRITE_TAC[CURVE_SEMILINEAR_GROUP_MUL_COMPONENTS;
      CURVE_SEMILINEAR_GROUP_ID_COMPONENTS] THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `FST:(B->B)#(A->A)->B->B`) THEN
  REWRITE_TAC[CURVE_SEMILINEAR_GROUP_MUL_COMPONENTS;
      CURVE_SEMILINEAR_GROUP_ID_COMPONENTS] THEN
  ASM_SIMP_TAC[]);;

let CURVE_SEMILINEAR_GROUP_ELEMENT = prove
 (`!k l (h:A->B) x.
        x IN group_carrier(curve_semilinear_group (k,l) h)
        ==> ring_monomorphism(l,l) (FST x) /\
            ring_homomorphism(l,l) (FST x) /\
            ring_automorphism l (FST x) /\ ring_automorphism k (SND x) /\
            (!y. y IN ring_carrier l ==> FST x y IN ring_carrier l) /\
            (!c. c IN ring_carrier k ==> FST x (h c) = h(SND x c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CURVE_SEMILINEAR_GROUP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_monomorphism(l,l) (FST(x:(B->B)#(A->A)))` ASSUME_TAC
  THENL
   [MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    ASM_REWRITE_TAC[GSYM ring_automorphism];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  ASM_MESON_TAC[PERMUTES_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Orders, places and divisors under the powers                              *)
(* ------------------------------------------------------------------------- *)

let CURVE_SEMILINEAR_DIVISOR_OF_IMAGE = prove
 (`!k l (h:A->B) g df f v.
        g IN group_carrier(curve_semilinear_group (k,l) h) /\
        df IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        f IN ring_carrier l /\
        (!w. curve_place (k,l) h w ==> dest_frag df w = curve_ord l w f) /\
        curve_place (k,l) h v
        ==> dest_frag (frag_extend (frag_of o IMAGE (FST g)) df) v =
            curve_ord l v (FST g f)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g' = group_inv (curve_semilinear_group (k,l) (h:A->B)) g` THEN
  SUBGOAL_THEN `g' IN group_carrier(curve_semilinear_group (k,l) (h:A->B))`
  ASSUME_TAC THENL [EXPAND_TAC "g'" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_INV_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `u = IMAGE (FST(g':(B->B)#(A->A))) v` THEN
  SUBGOAL_THEN `curve_place (k,l) (h:A->B) u` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
    EXISTS_TAC `SND(g':(B->B)#(A->A))` THEN
    ASM_SMT_TAC[IN_CURVE_SEMILINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `v = IMAGE (FST(g:(B->B)#(A->A))) u` SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN ASM_REWRITE_TAC[GSYM IMAGE_o; IMAGE_I]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `FST(g:(B->B)#(A->A))`;
                 `df:(B->bool)frag`; `u:B->bool`]
    CURVE_DIVISOR_IMAGE_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `FST(g:(B->B)#(A->A))`;
                 `u:B->bool`; `f:B`] CURVE_ORD_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[]);;

let CURVE_SEMILINEAR_GROUP_POW_ACTION = prove
 (`!k l (h:A->B) g.
        (!y. FST(group_pow (curve_semilinear_group (k,l) h) g 0) y = y) /\
        (!i j y. FST(group_pow (curve_semilinear_group (k,l) h) g (i + j)) y =
                 FST(group_pow (curve_semilinear_group (k,l) h) g i)
                  (FST(group_pow (curve_semilinear_group (k,l) h) g j) y)) /\
        (!w. IMAGE (FST(group_pow (curve_semilinear_group (k,l) h) g 0)) w =
             w) /\
        (!i j w.
           IMAGE (FST(group_pow (curve_semilinear_group (k,l) h) g (i + j)))
                 w =
           IMAGE (FST(group_pow (curve_semilinear_group (k,l) h) g i))
            (IMAGE (FST(group_pow (curve_semilinear_group (k,l) h) g j))
                   w)) /\
        (!d. frag_extend (frag_of o IMAGE
               (FST(group_pow (curve_semilinear_group (k,l) h) g 0))) d = d) /\
        (!i j d.
           frag_extend (frag_of o IMAGE
             (FST(group_pow (curve_semilinear_group (k,l) h) g (i + j)))) d =
           frag_extend (frag_of o IMAGE
             (FST(group_pow (curve_semilinear_group (k,l) h) g i)))
            (frag_extend (frag_of o IMAGE
              (FST(group_pow (curve_semilinear_group (k,l) h) g j))) d))`,
  REWRITE_TAC[CURVE_SEMILINEAR_GROUP_POW_ADD; GSYM IMAGE_o;
              FRAG_EXTEND_IMAGE_COMPOSE; o_THM] THEN
  REWRITE_TAC[group_pow; CURVE_SEMILINEAR_GROUP_ID_COMPONENTS; IMAGE_I; I_THM;
              FRAG_EXTEND_IMAGE_I]);;

let CURVE_SEMILINEAR_PLACE_PERIOD = prove
 (`!k l (h:A->B) g w.
        curve_has_principal_divisors (k,l) h /\
        g IN group_carrier(curve_semilinear_group (k,l) h) /\
        (!x. x IN ring_carrier l
             ==> ?n. 0 < n /\
                     FST(group_pow (curve_semilinear_group (k,l) h) g n)
                      x = x) /\
        curve_place (k,l) h w
        ==> ?n. 0 < n /\
                IMAGE (FST(group_pow (curve_semilinear_group (k,l) h) g n))
                      w = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`]
    CURVE_ORD_EQ_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(z:B = ring_0 l)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `curve_ord l w (z:B) = &1` THEN
    ASM_REWRITE_TAC[CURVE_ORD_0] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:B` o
    REWRITE_RULE[curve_has_principal_divisors]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dz:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_POW_ACTION) THEN
  ABBREV_TAC `G = curve_semilinear_group (k,l) (h:A->B)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. IMAGE (FST(group_pow G (g:(B->B)#(A->A)) (n0 * j))) w IN
        frag_support (dz:(B->bool)frag)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN
    ABBREV_TAC `x = group_pow G (g:(B->B)#(A->A)) (n0 * j)` THEN
    SUBGOAL_THEN `x IN group_carrier(G:((B->B)#(A->A))group)` ASSUME_TAC
    THENL [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SUBGOAL_THEN `FST(x:(B->B)#(A->A)) z = z` ASSUME_TAC THENL
     [EXPAND_TAC "x" THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\i. FST(group_pow G (g:(B->B)#(A->A)) i)`; `n0:num`; `z:B`]
       ACTION_PERIOD_MULT)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:(B->B)#(A->A)`]
      CURVE_SEMILINEAR_GROUP_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `curve_place (k,l) (h:A->B) (IMAGE (FST(x:(B->B)#(A->A))) w)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CURVE_PLACE_IMAGE THEN
      EXISTS_TAC `SND(x:(B->B)#(A->A))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[frag_support; IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN
    SUBST1_TAC(SYM(ASSUME `FST(x:(B->B)#(A->A)) z = z`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `FST(x:(B->B)#(A->A))`;
                   `w:B->bool`; `z:B`] CURVE_ORD_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\j. IMAGE (FST(group_pow G (g:(B->B)#(A->A)) (n0 * j))) w`;
                 `frag_support (dz:(B->bool)frag)`] FINITE_SEQUENCE_REPEAT)
                     THEN
  ASM_REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC o
    REWRITE_RULE[LT_EXISTS]) THEN
  EXISTS_TAC `n0 * SUC c` THEN
  ASM_REWRITE_TAC[LT_MULT; LT_0] THEN
  ABBREV_TAC `x = group_pow G (g:(B->B)#(A->A)) (n0 * i)` THEN
  SUBGOAL_THEN `x IN group_carrier(G:((B->B)#(A->A))group)` ASSUME_TAC
  THENL [EXPAND_TAC "x" THEN ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `x:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_INV_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `IMAGE (FST(x:(B->B)#(A->A))) w =
    IMAGE (FST(group_pow G (g:(B->B)#(A->A)) (n0 * (i + SUC c)))) w` THEN
  ASM_REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
  DISCH_THEN(MP_TAC o AP_TERM
   `IMAGE (FST(group_inv G (x:(B->B)#(A->A))))`) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN ASM_REWRITE_TAC[IMAGE_I; I_O_ID] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Periods of divisors; orders of the partial norms                          *)
(* ------------------------------------------------------------------------- *)

let CURVE_SEMILINEAR_DIVISOR_PERIOD = prove
 (`!k l (h:A->B) g d.
        curve_has_principal_divisors (k,l) h /\
        g IN group_carrier(curve_semilinear_group (k,l) h) /\
        (!x. x IN ring_carrier l
             ==> ?n. 0 < n /\
                     FST(group_pow (curve_semilinear_group (k,l) h) g n)
                      x = x) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w})
        ==> ?r. 0 < r /\
                frag_extend (frag_of o IMAGE
                  (FST(group_pow (curve_semilinear_group (k,l) h) g r))) d =
                d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_POW_ACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_PLACE_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pp") THEN
  ABBREV_TAC `G = curve_semilinear_group (k,l) (h:A->B)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!ss. FINITE ss
         ==> ss SUBSET {w | curve_place (k,l) (h:A->B) w}
             ==> ?r. 0 < r /\
                     !w. w IN ss
                         ==> IMAGE (FST(group_pow G (g:(B->B)#(A->A)) r)) w =
                             w`
  (MP_TAC o SPEC `frag_support (d:(B->bool)frag)`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN BETA_TAC THEN CONJ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `1:num` THEN REWRITE_TAC[NOT_IN_EMPTY; ARITH];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`v:B->bool`; `ss:(B->bool)->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `r1:num` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    USE_THEN "pp" (fun th -> X_CHOOSE_THEN `nv:num` STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME `curve_place (k,l) (h:A->B) v`))) THEN
    EXISTS_TAC `nv * r1:num` THEN ASM_REWRITE_TAC[LT_MULT; IN_INSERT] THEN
    X_GEN_TAC `u:B->bool` THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\i. IMAGE (FST(group_pow G (g:(B->B)#(A->A)) i))`; `nv:num`;
        `v:B->bool`] ACTION_PERIOD_MULT)) THEN
      ASM_SIMP_TAC[];
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\i. IMAGE (FST(group_pow G (g:(B->B)#(A->A)) i))`; `r1:num`;
        `u:B->bool`] ACTION_PERIOD_MULT)) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[FINITE_FRAG_SUPPORT] THEN ANTS_TAC THENL
   [UNDISCH_TAC
     `d IN group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B)
         w})`
    THEN REWRITE_TAC[FREE_ABELIAN_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [FRAG_EXPANSION] THEN
  MATCH_MP_TAC FRAG_EXTEND_EQ THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  AP_TERM_TAC THEN ASM_SIMP_TAC[]);;

let CURVE_SEMILINEAR_NORM_DIVISOR = prove
 (`!k l (h:A->B) g d f.
        g IN group_carrier(curve_semilinear_group (k,l) h) /\
        f IN ring_carrier l /\ ~(f = ring_0 l) /\
        frag_sub (frag_extend (frag_of o IMAGE (FST g)) d) d IN
        group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        (!w. curve_place (k,l) h w
             ==> dest_frag (frag_sub (frag_extend (frag_of o IMAGE (FST g)) d)
                                     d) w =
                 curve_ord l w f)
        ==> !m v.
              curve_place (k,l) h v
              ==> curve_ord l v
                   (ring_product l {i | i < m}
                     (\i. FST(group_pow (curve_semilinear_group (k,l) h) g i)
                           f)) =
                  dest_frag (frag_extend (frag_of o IMAGE
                    (FST(group_pow (curve_semilinear_group (k,l) h) g m))) d)
                   v - dest_frag d v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_POW_ACTION) THEN
  ABBREV_TAC `G = curve_semilinear_group (k,l) (h:A->B)` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ring_monomorphism(l,l) (FST(group_pow G (g:(B->B)#(A->A)) i)) /\
        (!y. y IN ring_carrier l
             ==> FST(group_pow G (g:(B->B)#(A->A)) i) y IN ring_carrier l)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `group_pow G (g:(B->B)#(A->A)) i`]
      CURVE_SEMILINEAR_GROUP_ELEMENT) THEN
    ASM_SIMP_TAC[GROUP_POW];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES; INT_SUB_REFL] THEN
    MATCH_MP_TAC CURVE_ORD_1 THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `h:A->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CURVE_PLACE_IMP) THEN
  SUBGOAL_THEN
   `FST(group_pow G (g:(B->B)#(A->A)) m) f IN ring_carrier l /\
    ~(FST(group_pow G (g:(B->B)#(A->A)) m) f = ring_0 l) /\
    ring_product l {i | i < m}
      (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f) IN ring_carrier l /\
    ~(ring_product l {i | i < m}
       (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f) = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT; INTEGRAL_DOMAIN_PRODUCT_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN; FINITE_NUMSEG_LT] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT;
               IN_ELIM_THM; LT_REFL] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
    `FST(group_pow G (g:(B->B)#(A->A)) m) f`;
    `ring_product l {i | i < m}
      (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f)`] CURVE_ORD_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
    `group_pow G (g:(B->B)#(A->A)) m`;
    `frag_sub (frag_extend (frag_of o IMAGE (FST(g:(B->B)#(A->A)))) d) d`;
    `f:B`; `v:B->bool`] CURVE_SEMILINEAR_DIVISOR_OF_IMAGE) THEN
  ASM_SIMP_TAC[GROUP_POW] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FRAG_EXTEND_SUB; DEST_FRAG_SUB] THEN
  SUBGOAL_THEN
   `frag_extend (frag_of o IMAGE (FST(group_pow G (g:(B->B)#(A->A)) m)))
     (frag_extend (frag_of o IMAGE (FST g)) d) =
    frag_extend (frag_of o IMAGE (FST(group_pow G g (SUC m)))) d`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ADD1; GROUP_POW_1];
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Partial norms, constants and the least period                             *)
(* ------------------------------------------------------------------------- *)

let RING_PRODUCT_ITERATES_FIXED = prove
 (`!l (e:num->B->B) x n.
        field l /\ (!i. ring_homomorphism(l,l) (e i)) /\
        (!y. e 0 y = y) /\ (!i j y. e (i + j) y = e i (e j y)) /\
        x IN ring_carrier l /\ ~(x = ring_0 l) /\ e n x = x
        ==> !m. e m (ring_product l {i | i < n} (\i. e i x)) =
                ring_product l {i | i < n} (\i. e i x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ENDOMORPHISM_FAMILY_BASICS) THEN
  SUBGOAL_THEN `ring_product l {i | i < 1} (\i. (e:num->B->B) i x) = x`
  ASSUME_TAC THENL
   [REWRITE_TAC[num_CONV `1:num`] THEN
    ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES; FINITE_EMPTY;
                 NOT_IN_EMPTY; RING_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(e:num->B->B) 1 (ring_product l {i | i < n} (\i. e i x)) =
    ring_product l {i | i < n} (\i. e i x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
    MAP_EVERY EXISTS_TAC [`l:B ring`; `x:B`] THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; RING_PRODUCT] THEN
    MP_TAC(ISPECL [`l:B ring`; `e:num->B->B`; `x:B`; `1:num`; `n:num`]
      RING_PRODUCT_ITERATES_ADD) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 + n = SUC n`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES; FINITE_NUMSEG_LT;
                 IN_ELIM_THM; LT_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`e:num->B->B`; `1:num`;
                 `ring_product l {i | i < n} (\i. (e:num->B->B) i x)`]
    ACTION_PERIOD_MULT) THEN
  ASM_REWRITE_TAC[MULT_CLAUSES]);;

let RING_PRODUCT_ITERATES_MULT = prove
 (`!l (e:num->B->B) x n.
        (!i. ring_homomorphism(l,l) (e i)) /\
        (!i j y. e (i + j) y = e i (e j y)) /\
        x IN ring_carrier l /\
        (!m. e m (ring_product l {i | i < n} (\i. e i x)) =
             ring_product l {i | i < n} (\i. e i x))
        ==> !c. ring_product l {i | i < n * c} (\i. e i x) =
                ring_pow l (ring_product l {i | i < n} (\i. e i x)) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES;
                ring_pow];
    ALL_TAC] THEN
  REWRITE_TAC[MULT_CLAUSES] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  MP_TAC(ISPECL [`l:B ring`; `e:num->B->B`; `x:B`; `n * c:num`; `n:num`]
    RING_PRODUCT_ITERATES_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ring_pow] THEN MATCH_MP_TAC RING_MUL_SYM THEN
  SIMP_TAC[RING_POW; RING_PRODUCT]);;

let RING_PRODUCT_ITERATES_CONST = prove
 (`!k l (h:A->B) (e:num->B->B) q u.
        ring_homomorphism(k,l) h /\ u IN ring_carrier k /\
        (!i c. c IN ring_carrier k ==> e i (h c) = h(ring_pow k c (q EXP i)))
        ==> !m. ring_product l {i | i < m} (\i. e i (h u)) =
                h(ring_pow k u (nsum {i | i < m} (\i. q EXP i)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
                       th)) STRIP_ASSUME_TAC) THEN
  GEN_TAC THEN TRANS_TAC EQ_TRANS
   `ring_product l {i | i < m} (\i. (h:A->B)(ring_pow k u (q EXP i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES; NSUM_CLAUSES;
                    RING_POW_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES; NSUM_CLAUSES;
               FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL; RING_POW_ADD;
               RING_POW]);;

let RING_ENDOMORPHISM_MINIMAL_PERIOD = prove
 (`!l (e:num->B->B) r.
        (!i. ring_monomorphism(l,l) (e i)) /\
        (!y. e 0 y = y) /\ (!i j y. e (i + j) y = e i (e j y)) /\ 0 < r
        ==> ?n. 0 < n /\ (?c. r = n * c) /\
                (!x. x IN ring_carrier l /\ e r x = x ==> e n x = x) /\
                (!i j. i < n /\ j < n /\
                       (!x. x IN ring_carrier l /\ e r x = x
                            ==> e i x = e j x)
                       ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\n. 0 < n /\
                    !x. x IN ring_carrier l /\ (e:num->B->B) r x = x
                        ==> e n x = x` num_WOP) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [EXISTS_TAC `r:num` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (LABEL_TAC "min"))) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `!x. x IN ring_carrier l /\ (e:num->B->B) r x = x
          ==> e (r MOD n) x = x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`e:num->B->B`; `n:num`; `x:B`] ACTION_PERIOD_MULT) THEN
      ASM_SIMP_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(e:num->B->B) r x = e (r MOD n + n * r DIV n) x`
      MP_TAC THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN
        MP_TAC(SPECL [`r:num`; `n:num`] DIVISION) THEN
        ASM_SIMP_TAC[ARITH_RULE `0 < (n:num) ==> ~(n = 0)`] THEN ARITH_TAC;
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    SUBGOAL_THEN `r MOD n = 0` MP_TAC THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      REMOVE_THEN "min" (MP_TAC o SPEC `r MOD n`) THEN
      ASM_SIMP_TAC[DIVISION; ARITH_RULE `0 < (n:num) ==> ~(n = 0)`] THEN
      ASM_ARITH_TAC;
      REWRITE_TAC[MOD_EQ_0] THEN MESON_TAC[MULT_SYM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < j /\ j < n /\
          (!x. x IN ring_carrier l /\ (e:num->B->B) r x = x
               ==> e i x = e j x)
          ==> F`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      REWRITE_RULE[LT_EXISTS] o check (fun th -> concl th = `(i:num) < j`))
          THEN
    REMOVE_THEN "min" (MP_TAC o SPEC `SUC d`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `i + SUC d < n` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LT_0] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[ring_monomorphism] o
      SPEC `i:num`) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ENDOMORPHISM_FAMILY_BASICS o
      MATCH_MP (MESON[RING_MONOMORPHISM_IMP_HOMOMORPHISM]
       `(!i. ring_monomorphism(l,l) ((e:num->B->B) i))
        ==> (!i. ring_homomorphism(l,l) (e i))`)) THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (is_forall o concl)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  DISJ_CASES_TAC(SPECL [`i:num`; `j:num`] LT_CASES) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `i:num`]) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert 90 for a cyclic family of characters                              *)
(* ------------------------------------------------------------------------- *)

let RING_ENDOMORPHISMS_SUBRING_INDEPENDENT = prove
 (`!l (e:num->B->B) E n (A:num->B).
        field l /\ E subring_of l /\ (!i. ring_homomorphism(l,l) (e i)) /\
        (!i j. i < n /\ j < n /\ (!x. x IN E ==> e i x = e j x) ==> i = j) /\
        (!i. A i IN ring_carrier l) /\ 0 < n /\ ~(A 0 = ring_0 l)
        ==> ?x. x IN E /\
                ~(ring_sum l {i | i < n} (\i. ring_mul l (A i) (e i x)) =
                  ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `~(!x:B. x IN E ==> (Q:B->bool) x) ==> ?x. x IN E /\ ~Q x`) THEN
  BETA_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((A:num->B) 0 = ring_0 l)` THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`e:num->B->B`; `subring_generated l (E:B->bool)`;
                 `l:B ring`; `{i:num | i < n}`; `A:num->B`]
    RING_HOMOMORPHISMS_INDEPENDENT) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; FIELD_IMP_INTEGRAL_DOMAIN;
               FINITE_NUMSEG_LT; IN_ELIM_THM;
               RING_HOMOMORPHISM_FROM_SUBRING_GENERATED] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[]
     `~(!x:B. x IN E ==> (f:B->B) x = (g:B->B) x)
      ==> ?x. x IN E /\ ~(f x = g x)`) THEN
    ASM_SMT_TAC[];
    DISCH_THEN(MP_TAC o SPEC `0:num`) THEN ASM_REWRITE_TAC[]]);;

let HILBERT_90_ITERATES = prove
 (`!l (e:num->B->B) r n a.
        field l /\ (!i. ring_monomorphism(l,l) (e i)) /\
        (!y. e 0 y = y) /\ (!i j y. e (i + j) y = e i (e j y)) /\
        0 < n /\
        (!x. x IN ring_carrier l /\ e r x = x ==> e n x = x) /\
        (!i j. i < n /\ j < n /\
               (!x. x IN ring_carrier l /\ e r x = x ==> e i x = e j x)
               ==> i = j) /\
        a IN ring_carrier l /\
        ring_product l {i | i < n} (\i. e i a) = ring_1 l
        ==> ?y. y IN ring_carrier l /\ ~(y = ring_0 l) /\
                ring_mul l a (e 1 y) = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "fix" o ONCE_REWRITE_RULE[GSYM I_THM])
   (CONJUNCTS_THEN2 (LABEL_TAC "dist" o ONCE_REWRITE_RULE[GSYM I_THM])
     STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `!i. ring_homomorphism(l,l) ((e:num->B->B) i)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_ENDOMORPHISM_FAMILY_BASICS) THEN
  SUBGOAL_THEN `!i y. (e:num->B->B) (SUC i) y = e 1 (e i y)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `SUC i = 1 + i`]; ALL_TAC] THEN
  ABBREV_TAC `E = {x | x IN ring_carrier l /\ (e:num->B->B) r x = x}` THEN
  SUBGOAL_THEN `(E:B->bool) subring_of l` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[subring_of; SUBSET; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_NEG; RING_ADD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?A:num->B. (!i. A i IN ring_carrier l) /\ A 0 = ring_1 l /\
               A n = ring_1 l /\
               (!i. A(SUC i) = ring_mul l ((e:num->B->B) i a) (A i))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `\i. ring_product l {j | j < i} (\j. (e:num->B->B) j a)` THEN
    ASM_SIMP_TAC[RING_PRODUCT; NUMSEG_CLAUSES_LT; RING_PRODUCT_CLAUSES;
                 FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ring_mul l a ((e:num->B->B) 1 ((A:num->B) i)) = A(SUC i)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_SIMP_TAC[RING_MUL_RID]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul (l:B ring) a p1 = q
      ==> ring_mul l a (ring_mul l x p1) = ring_mul l x q`)) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `e:num->B->B`; `E:B->bool`; `n:num`;
                 `A:num->B`] RING_ENDOMORPHISMS_SUBRING_INDEPENDENT) THEN
  ASM_SIMP_TAC[FIELD_NONTRIVIAL] THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    REMOVE_THEN "dist" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "E" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_THEN `x:B` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (e:num->B->B) n x = x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:B) IN E` THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    REMOVE_THEN "fix" (fun th -> SIMP_TAC[REWRITE_RULE[I_THM] th]);
    ALL_TAC] THEN
  REMOVE_THEN "fix" (K ALL_TAC) THEN REMOVE_THEN "dist" (K ALL_TAC) THEN
  ABBREV_TAC
   `y = ring_sum l {i | i < n}
         (\i. ring_mul l ((A:num->B) i) ((e:num->B->B) i x))` THEN
  SUBGOAL_THEN `(y:B) IN ring_carrier l` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(e:num->B->B) 1 y =
    ring_sum l {i | i < n}
     (\i. ring_mul l (e 1 ((A:num->B) i)) (e 1 (e i x)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN
    MP_TAC(ISPECL [`\i. ring_mul l ((A:num->B) i) ((e:num->B->B) i x)`;
                   `{i:num | i < n}`]
     (MATCH_MP RING_HOMOMORPHISM_SUM
       (SPEC `1:num`
         (ASSUME `!i. ring_homomorphism(l,l) ((e:num->B->B) i)`)))) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`;
    `\i. ring_mul l ((e:num->B->B) 1 ((A:num->B) i)) (e 1 (e i x))`;
    `a:B`; `{i:num | i < n}`] RING_SUM_LMUL)) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; RING_MUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum l {i | i < n}
     (\i. ring_mul l ((A:num->B) (SUC i)) ((e:num->B->B) (SUC i) x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `\i. ring_mul l ((A:num->B) i) ((e:num->B->B) i x)`;
    `n:num`] RING_SUM_LT_SHIFT_SUC)) THEN
  ANTS_TAC THENL [GEN_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
                  ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(A:num->B) 0 = ring_1 l`;
              ASSUME `(A:num->B) n = ring_1 l`;
              ASSUME `(e:num->B->B) n x = x`;
              ASSUME `!y. (e:num->B->B) 0 y = y`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_ADD_RCANCEL; RING_SUM]);;

let CURVE_DIVISOR_FROBENIUS_SEMILINEAR_FIXED = prove
 (`!k l (h:A->B) q g d.
        field_extension (k,l) h /\ algebraically_closed_field k /\
        curve_has_principal_divisors (k,l) h /\
        curve_lspace (k,l) h frag_0 = IMAGE h (ring_carrier k) /\
        g IN group_carrier(curve_semilinear_group (k,l) h) /\
        (!a. a IN ring_carrier k ==> SND g a = ring_pow k a q) /\
        (!x. x IN ring_carrier l
             ==> ?n. 0 < n /\
                     FST(group_pow (curve_semilinear_group (k,l) h) g n)
                      x = x) /\
        d IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        frag_sub (frag_extend (frag_of o IMAGE (FST g)) d) d IN
        curve_principal_divisors (k,l) h
        ==> ?d'. d' IN group_carrier
                        (free_abelian_group {w | curve_place (k,l) h w}) /\
                 frag_extend (frag_of o IMAGE (FST g)) d' = d' /\
                 frag_sub d d' IN curve_principal_divisors (k,l) h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (LABEL_TAC "L0" o ONCE_REWRITE_RULE[GSYM I_THM])
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "per") (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o REWRITE_RULE[curve_principal_divisors; IN_ELIM_THM])))))))))
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `f:B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "divf"))))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[field_extension]
    (ASSUME `field_extension (k,l) (h:A->B)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_POW_ACTION) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`;
                 `d:(B->bool)frag`] CURVE_SEMILINEAR_DIVISOR_PERIOD) THEN
  USE_THEN "per" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `(f:B) IN ring_carrier l`))) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = curve_semilinear_group (k,l) (h:A->B)` THEN
  DISCH_THEN(X_CHOOSE_THEN `rf:num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `rd:num` STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN REMOVE_THEN "per" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!i. ring_monomorphism(l,l) (FST(group_pow G (g:(B->B)#(A->A)) i))) /\
    (!i. ring_homomorphism(l,l) (FST(group_pow G (g:(B->B)#(A->A)) i))) /\
    (!i c. c IN ring_carrier k
           ==> FST(group_pow G (g:(B->B)#(A->A)) i) ((h:A->B) c) =
               h(ring_pow k c (q EXP i)))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`;
                   `q:num`] CURVE_SEMILINEAR_GROUP_POW_SND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!i. group_pow G (g:(B->B)#(A->A)) i IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`;
                   `group_pow G (g:(B->B)#(A->A)) i`]
      CURVE_SEMILINEAR_GROUP_ELEMENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `0 < rd * rf /\
    frag_extend (frag_of o IMAGE
      (FST(group_pow G (g:(B->B)#(A->A)) (rd * rf)))) d = d /\
    FST(group_pow G (g:(B->B)#(A->A)) (rd * rf)) f = f`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LT_MULT] THEN CONJ_TAC THENL
     [MP_TAC(BETA_RULE(ISPECL
       [`\i. frag_extend (frag_of o IMAGE
               (FST(group_pow G (g:(B->B)#(A->A)) i)))`;
        `rd:num`; `d:(B->bool)frag`] ACTION_PERIOD_MULT)) THEN
      ASM_SIMP_TAC[];
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`\i. FST(group_pow G (g:(B->B)#(A->A)) i)`; `rf:num`; `f:B`]
       ACTION_PERIOD_MULT)) THEN
      ASM_SIMP_TAC[]];
    ABBREV_TAC `r = rd * rf:num`] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `\i. FST(group_pow G (g:(B->B)#(A->A)) i)`; `r:num`]
   RING_ENDOMORPHISM_MINIMAL_PERIOD)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num` (ASSUME_TAC o SYM))
     (CONJUNCTS_THEN2 (LABEL_TAC "fix" o ONCE_REWRITE_RULE[GSYM I_THM])
                      (LABEL_TAC "dist" o
                       ONCE_REWRITE_RULE[GSYM I_THM]))))) THEN
  SUBGOAL_THEN `FST(group_pow G (g:(B->B)#(A->A)) n) f = f` ASSUME_TAC THENL
   [USE_THEN "fix" (MATCH_MP_TAC o REWRITE_RULE[I_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]
    (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
      (ASSUME `ring_monomorphism(k,l) (h:A->B)`))) THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `\i. FST(group_pow G (g:(B->B)#(A->A)) i)`; `f:B`; `n:num`]
   RING_PRODUCT_ITERATES_FIXED)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `\i. FST(group_pow G (g:(B->B)#(A->A)) i)`; `f:B`; `n:num`]
   RING_PRODUCT_ITERATES_MULT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `c:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(c:num = 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(ASSUME `0 < (r:num)`) THEN
    MP_TAC(ASSUME `(n:num) * c = r`) THEN
    REWRITE_TAC[ASSUME `c:num = 0`; MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product l {i | i < n}
      (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f) IN ring_carrier l /\
    ~(ring_product l {i | i < n}
       (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f) = ring_0 l) /\
    !v. curve_place (k,l) (h:A->B) v
        ==> curve_ord l v
             (ring_product l {i | i < n}
               (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f)) = &0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_PRODUCT] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                   FINITE_NUMSEG_LT; IN_ELIM_THM; NOT_EXISTS_THM] THEN
      X_GEN_TAC `i:num` THEN
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                     `FST(group_pow G (g:(B->B)#(A->A)) i)`; `f:B`]
        RING_MONOMORPHISM_EQ_0) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`;
                   `d:(B->bool)frag`; `f:B`] CURVE_SEMILINEAR_NORM_DIVISOR)
                       THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`r:num`; `v:B->bool`]) THEN
    ASM_REWRITE_TAC[INT_SUB_REFL] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
      `ring_product l {i | i < n}
        (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f)`; `c:num`]
      CURVE_ORD_POW) THEN
    ASM_REWRITE_TAC[RING_PRODUCT] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_OF_NUM_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?c0. c0 IN ring_carrier k /\ ~(c0 = ring_0 k) /\
         ring_product l {i | i < n}
          (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f) = (h:A->B) c0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_product l {i | i < n}
       (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f) IN
      curve_lspace (k,l) (h:A->B) frag_0`
    MP_TAC THENL
     [REWRITE_TAC[curve_lspace; IN_ELIM_THM; DEST_FRAG_0; INT_ADD_RID] THEN
      ASM_SIMP_TAC[INT_LE_REFL];
      ALL_TAC] THEN
    USE_THEN "L0" (SUBST1_TAC o REWRITE_RULE[I_THM]) THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c0:A` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~(ring_product l {i | i < n}
         (\i. FST(group_pow G (g:(B->B)#(A->A)) i) f) = ring_0 l)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "L0" (K ALL_TAC) THEN
  ABBREV_TAC `M = nsum {i | i < n} (\i. q EXP i)` THEN
  SUBGOAL_THEN `~(M:num = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN
    SIMP_TAC[NSUM_EQ_0_IFF; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `0:num`) THEN ASM_REWRITE_TAC[EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_inv k c0:A`; `M:num`]
    ALGEBRAICALLY_CLOSED_FIELD_NTH_ROOT) THEN
  ASM_SIMP_TAC[RING_INV] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(u:A = ring_0 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `u:A`; `M:num`] INTEGRAL_DOMAIN_POW_EQ_0) THEN
    ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; FIELD_INV_EQ_0];
    ALL_TAC] THEN
  ASSUME_TAC(MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM
    (ASSUME `ring_monomorphism(k,l) (h:A->B)`)) THEN
  SUBGOAL_THEN `(h:A->B) u IN ring_carrier l /\ ~(h u = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `u:A`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`;
    `\i. FST(group_pow G (g:(B->B)#(A->A)) i)`; `q:num`; `u:A`]
   RING_PRODUCT_ITERATES_CONST)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_mul l f ((h:A->B) u) IN ring_carrier l /\
    ~(ring_mul l f ((h:A->B) u) = ring_0 l) /\
    ring_product l {i | i < n}
      (\i. FST(group_pow G (g:(B->B)#(A->A)) i) (ring_mul l f (h u))) =
    ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
                 FIELD_IMP_INTEGRAL_DOMAIN] THEN
    TRANS_TAC EQ_TRANS
     `ring_product l {i | i < n}
       (\i. ring_mul l (FST(group_pow G (g:(B->B)#(A->A)) i) f)
                       (FST(group_pow G g i) ((h:A->B) u)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`l:B ring`; `l:B ring`;
                     `FST(group_pow G (g:(B->B)#(A->A)) i)`]
        RING_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`l:B ring`; `\i. FST(group_pow G (g:(B->B)#(A->A)) i) f`;
      `\i. FST(group_pow G (g:(B->B)#(A->A)) i) ((h:A->B) u)`;
      `{i:num | i < n}`] RING_PRODUCT_MUL)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      MP_TAC(MATCH_MP RING_ENDOMORPHISM_FAMILY_BASICS (ASSUME
       `!i. ring_homomorphism(l,l)
             (FST(group_pow G (g:(B->B)#(A->A)) i))`)) THEN
      ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul l ((h:A->B) c0) (h (ring_inv k c0)) =
      h(ring_mul k c0 (ring_inv k c0))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`l:B ring`; `\i. FST(group_pow G (g:(B->B)#(A->A)) i)`; `r:num`; `n:num`;
    `ring_mul l f ((h:A->B) u)`] HILBERT_90_ITERATES)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "fix" (ACCEPT_TAC o REWRITE_RULE[I_THM]);
      USE_THEN "dist" (ACCEPT_TAC o REWRITE_RULE[I_THM])];
    DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC)] THEN
  REMOVE_THEN "fix" (K ALL_TAC) THEN REMOVE_THEN "dist" (K ALL_TAC) THEN
  SUBGOAL_THEN `group_pow G (g:(B->B)#(A->A)) 1 = g`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[GROUP_POW_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`]
    CURVE_SEMILINEAR_GROUP_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST(g:(B->B)#(A->A)) y IN ring_carrier l /\
    ~(FST(g:(B->B)#(A->A)) y = ring_0 l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`l:B ring`; `l:B ring`; `FST(g:(B->B)#(A->A))`; `y:B`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `y:B` o REWRITE_RULE[curve_has_principal_divisors]
      o
    check (fun th -> concl th = `curve_has_principal_divisors (k,l) (h:A->B)`))
  THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `dy:(B->bool)frag` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `frag_add d dy IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
                   `d:(B->bool)frag`; `dy:(B->bool)frag`] GROUP_MUL) THEN
    ASM_REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))];
    ALL_TAC] THEN
  EXISTS_TAC `frag_add d (dy:(B->bool)frag)` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_DIVISOR_EQ) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CURVE_DIVISOR_IMAGE THEN
      EXISTS_TAC `SND(g:(B->B)#(A->A))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:B->bool` THEN DISCH_TAC THEN
    REWRITE_TAC[FRAG_EXTEND_ADD; DEST_FRAG_ADD] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `g:(B->B)#(A->A)`;
                   `dy:(B->bool)frag`; `y:B`; `v:B->bool`]
                       CURVE_SEMILINEAR_DIVISOR_OF_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "divf" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `curve_place (k,l) (h:A->B) v`))) THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `ring_mul l f ((h:A->B) u)`; `FST(g:(B->B)#(A->A)) y`]
      CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`;
                   `f:B`; `(h:A->B) u`] CURVE_ORD_MUL) THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `v:B->bool`; `u:A`]
      CURVE_ORD_CONST) THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `frag_sub d (frag_add d dy) = frag_neg (dy:(B->bool)frag)`
  SUBST1_TAC THENL [CONV_TAC FRAG_MODULE; ALL_TAC] THEN
  REWRITE_TAC[curve_principal_divisors; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`free_abelian_group {w | curve_place (k,l) (h:A->B) w}`;
                   `dy:(B->bool)frag`] GROUP_INV) THEN
    ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 FREE_ABELIAN_GROUP))];
    ALL_TAC] THEN
  EXISTS_TAC `ring_inv l y:B` THEN ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0] THEN
  X_GEN_TAC `w:B->bool` THEN DISCH_TAC THEN REWRITE_TAC[DEST_FRAG_NEG] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `w:B->bool`; `y:B`]
    CURVE_ORD_INV) THEN
  ASM_SIMP_TAC[]);;
