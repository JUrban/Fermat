(* ========================================================================= *)
(* THE REDUCTION OF A CURVE WITH TWO COMPONENTS: THE CLASSES OF K0 KILLED BY *)
(* p, DIVISIBILITY BY p AND THE SMALL ROOT, OVER A RESIDUE CURVE OF GENUS 0. *)
(*                                                                           *)
(* Setting: a covering of FLT/mg_cover_defs.ml whose residue curve fb        *)
(* has genus 0, a coordinate datum (t,ys,ts) with the group K0, its          *)
(* coordinates and its radius of FLT/mg_cover_k0.ml, and a prime p           *)
(* with 0 < |p| < 1 (so that the residue curve has characteristic p and the  *)
(* base field characteristic 0), with an element lam, |lam|^(p-1) = |p|.     *)
(* Nothing is special to modular curves.                                     *)
(*                                                                           *)
(* THE NODE ORDERS OF A ROOT. curve_cover_node_orders (k,l) h fb (w1,r1)     *)
(* (m,xs) p (dw,da) a: a e (e < m) are the orders at the nodes xs e of the   *)
(* residue of a scaling, on the first chart, of a function with the divisor  *)
(* p dw - da. curve_cover_torsion_orders .. x a: the same for a divisor dw   *)
(* of the class x and da = 0. They exist (_EXISTS), subtract (_SUB), have a  *)
(* sum divisible by p (_SUM), and the tropical lemma of FLT/                 *)
(* mg_cover_trop.ml reads: if p divides all a e, the class of dw lies in K0  *)
(* (CURVE_COVER_NODE_ORDERS_TROPICAL, _KERNEL).                              *)
(*                                                                           *)
(* THE THEOREMS.                                                             *)
(*  CURVE_COVER_K0_TORSION_COUNT: if K0 has at most p^t classes              *)
(*     killed by p, it has exactly p^t, and every family of integers is,     *)
(*     modulo p and for e < t, the family of node orders of a class killed   *)
(*     by p (the p^(2t) classes of Pic0 killed by p, CURVE_PIC0_PRIME_POWER_ *)
(*     TORSION_CARD, map to p^t families with kernel in K0).                 *)
(*  CURVE_COVER_K0_TORSION_CARD: K0 has exactly p^t classes killed by p.     *)
(*  CURVE_COVER_K0_DIVISIBLE: every class of K0 is p times a class of K0     *)
(*     (CURVE_PIC0_ZDIVISIBLE and the count).                                *)
(*  CURVE_COVER_K0_SMALL_ROOT: a class z of K0 of radius < |lam|^p is p      *)
(*     times exactly one class w of K0 of radius < |lam|, and the radius of  *)
(*     w times |p| is the radius of z.                                       *)
(* The last three rest on theorems of FLT/mg_cover_k0_levels.ml and          *)
(* FLT/mg_cover_k0_genus0.ml (the coordinates of K0 are additive modulo      *)
(* products; multiplication by p on the levels; at most p^t classes killed   *)
(* by p; the polar parts of the functions of L(sum ys); the count of the     *)
(* fixed points of the Frobenius-linear map on the polar parts).             *)
(*                                                                           *)
(* SECTIONS: GENERAL LEMMAS; 1 the node orders of a root; 2 the node         *)
(* orders of the classes killed by p; 3 the count; 4 a prime p with          *)
(* 0 < |p| < 1: the count and divisibility; 5 the residues of the            *)
(* coordinates over lam and the classes killed by p; 6 the small root.       *)
(*                                                                           *)
(* The needs lines are read as in fresh loads of the first, the third, the   *)
(* fourth and the fifth of them (the calls between them set the numeral      *)
(* priorities). The text is priority-robust (num on top, then real, then     *)
(* int); the interface and type_invention_error are restored at the end.     *)
(* ========================================================================= *)

let mg_cover_div_saved_tie = !type_invention_error;;
(* The needs lines. The first is read as in a fresh load of that file. The   *)
(* two calls after it put the files of the third line that are still to be   *)
(* read into the numeral priorities of a fresh load of that line (FLT/       *)
(* curvelaplacian.ml: complex on top; the files after it: num on top). The   *)
(* three files that the fourth line reads set their own priorities. The      *)
(* call before the fifth puts Library/integer.ml (divisibility of integers)  *)
(* into the numeral priorities of a fresh load of it (num on top).           *)
type_invention_error := false;;
needs "FLT/curveabelthm.ml";;
prioritize_complex();;
type_invention_error := false;;
prioritize_num();;
type_invention_error := false;;
needs "FLT/mg_cover_trop.ml";;
type_invention_error := false;;
needs "FLT/mg_cover_k0_levels.ml";;
prioritize_num();;
type_invention_error := false;;
needs "Library/integer.ml";;
type_invention_error := true;;

let mg_cover_div_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* General lemmas (none of them uses a covering).                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A field with an absolute value in which some natural number n has         *)
(* 0 < |n| < 1 has characteristic 0 (in characteristic c > 0 a power of n    *)
(* is 1, by Fermat's little theorem).                                        *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_NUM_CHAR_0 = prove
 (`!k (abv:A->real) n.
        field k /\ absolute_value k abv /\
        &0 < abv(ring_of_num k n) /\ abv(ring_of_num k n) < &1
        ==> ring_char k = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `k:A ring` INTEGRAL_DOMAIN_CHAR) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  MATCH_MP_TAC(TAUT `(q ==> F) ==> p \/ q ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides n)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM RING_OF_NUM_EQ_0] THEN DISCH_TAC THEN
    UNDISCH_TAC `&0 < (abv:A->real)(ring_of_num k n)` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ABSOLUTE_VALUE_0; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) - 1 = 0) /\ ~(ring_1 k:A = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC;
      ASM_MESON_TAC[field]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `ring_char (k:A ring)`] FERMAT_LITTLE_PRIME) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_OF_NUM_EQ; RING_OF_NUM_EXP; RING_OF_NUM_1] THEN
  DISCH_THEN(MP_TAC o AP_TERM `abv:A->real`) THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_1; RING_OF_NUM] THEN
  MP_TAC(ISPECL [`ring_char (k:A ring) - 1`;
                 `(abv:A->real)(ring_of_num k n)`] REAL_POW_1_LT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Counting by fibres: if two elements of a finite set u of a group with     *)
(* the same value of f differ by an element of the finite set nk, then u     *)
(* has at most CARD nk * CARD (IMAGE f u) elements.                          *)
(* ------------------------------------------------------------------------- *)

let CARD_LE_FIBRES_SUBGROUP = prove
 (`!G (u:A->bool) nk (f:A->B).
        FINITE u /\ FINITE nk /\ u SUBSET group_carrier G /\
        (!x y. x IN u /\ y IN u /\ f x = f y ==> group_div G x y IN nk)
        ==> CARD u <= CARD nk * CARD(IMAGE f u)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `rp = \b:B. @z:A. z IN u /\ f z = b` THEN
  SUBGOAL_THEN
   `!x:A. x IN u ==> (rp:B->A) (f x) IN u /\ f(rp(f x)) = f x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "rp" THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:A. (group_div G x ((rp:B->A)(f x)),(f:A->B) x)`; `u:A->bool`]
   CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `group_div G (x:A) (rp ((f:A->B) x)) = group_div G y (rp (f y))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[group_div] THEN
    MP_TAC(ISPECL
     [`G:A group`; `x:A`; `y:A`; `group_inv G ((rp:B->A)((f:A->B) y))`]
     GROUP_MUL_RCANCEL) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[SUBSET; GROUP_INV]; SIMP_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC LE_TRANS `CARD((nk:A->bool) CROSS IMAGE (f:A->B) u)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_CROSS; FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_CROSS] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[CARD_CROSS; FINITE_IMAGE; LE_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* If d divides the sum of f over e < t + 1 and every f e with e < t, then   *)
(* it divides f t too.                                                       *)
(* ------------------------------------------------------------------------- *)

let ISUM_LAST_DIVIDES = prove
 (`!t (f:num->int) d.
        d divides isum {e | e < t + 1} f /\
        (!e. e < t ==> d divides f e)
        ==> !e. e < t + 1 ==> d divides f e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. n <= t ==> (d:int) divides isum {e | e < n} f`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[LT; EMPTY_GSPEC; ISUM_CLAUSES; INT_DIVIDES_0];
      DISCH_TAC THEN
      SUBGOAL_THEN `{e | e < SUC n} = n INSERT {e | e < n}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
        ALL_TAC] THEN
      SIMP_TAC[ISUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
      MATCH_MP_TAC INT_DIVIDES_ADD THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:int) divides f (t:num)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:int) divides isum {e | e < t + 1} f` THEN
    SUBGOAL_THEN `{e | e < t + 1} = t INSERT {e | e < t}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[ISUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num`) THEN REWRITE_TAC[LE_REFL] THEN
    SPEC_TAC(`isum {e:num | e < t} (f:num->int)`,`sm:int`) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN REWRITE_TAC[ARITH_RULE `e < t + 1 <=> e < t \/ e = t`]
  THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Remainders as natural numbers, and an elementary inequality of products.  *)
(* ------------------------------------------------------------------------- *)

let NUM_OF_INT_REM_EQ = prove
 (`!p x y. ~(p = 0)
           ==> (num_of_int(x rem &p) = num_of_int(y rem &p) <=>
                (&p) divides (x - y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_CONG; GSYM INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT_REM]);;

let NUM_OF_INT_REM_LT = prove
 (`!p x. ~(p = 0) ==> num_of_int(x rem &p) < p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT_REM] THEN MATCH_MP_TAC INT_LT_REM THEN
  REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_ARITH_TAC);;

let MULT_SQUARE_LE_IMP_EQ = prove
 (`!c n i. 0 < c /\ n <= c /\ i <= c /\ c * c <= n * i ==> n = c /\ i = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n < c) /\ ~(i < c)` MP_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `n * i <= n * c /\ n * c < c * c` MP_TAC THENL
       [REWRITE_TAC[LE_MULT_LCANCEL; LT_MULT_RCANCEL] THEN ASM_ARITH_TAC;
        UNDISCH_TAC `c * c <= n * i` THEN ARITH_TAC];
      SUBGOAL_THEN `n * i <= c * i /\ c * i < c * c` MP_TAC THENL
       [REWRITE_TAC[LE_MULT_RCANCEL; LT_MULT_LCANCEL] THEN ASM_ARITH_TAC;
        UNDISCH_TAC `c * c <= n * i` THEN ARITH_TAC]];
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The ultrametric inequality for an absolute value whose unit ball is a     *)
(* valuation ring: |x + y| <= max |x| |y| and |x - y| <= max |x| |y|. (The   *)
(* first is the statement ABSOLUTE_VALUE_ADD_LE_MAX_OF_VALUATION_SUBRING of  *)
(* FLT/curveannulusabv.ml, which this file does not load.)                   *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_UNIT_BALL_ULTRAMETRIC = prove
 (`!k v (av:A->real) x y.
     field k /\ valuation_subring k v /\ absolute_value k av /\
     (!a. a IN ring_carrier k ==> (a IN v <=> av a <= &1)) /\
     x IN ring_carrier k /\ y IN ring_carrier k
     ==> av(ring_add k x y) <= max (av x) (av y)`,
  let fid = prove
   (`!k x y:A. field k /\ x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k)
               ==> ring_add k x y =
                   ring_mul k x (ring_add k (ring_1 k)
                                   (ring_mul k y (ring_inv k x)))`,
    FIELD_TAC) in
  let lem = prove
   (`!k v (av:A->real) x y.
       field k /\ valuation_subring k v /\ absolute_value k av /\
       (!a. a IN ring_carrier k ==> (a IN v <=> av a <= &1)) /\
       x IN ring_carrier k /\ y IN ring_carrier k /\ ~(x = ring_0 k) /\
       av y <= av x
       ==> av(ring_add k x y) <= av x`,
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[fid] THEN
    SUBGOAL_THEN `ring_inv k (x:A) IN ring_carrier k /\
                  ring_mul k (y:A) (ring_inv k x) IN ring_carrier k /\
                  ring_add k (ring_1 k) (ring_mul k (y:A) (ring_inv k x)) IN
                      ring_carrier k` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (av:A->real) x` ASSUME_TAC THENL
     [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_mul k (y:A) (ring_inv k x) IN v` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_INV; ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV]
         THEN
      ONCE_REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_add k (ring_1 k) (ring_mul k (y:A) (ring_inv k x)) IN v`
        ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[valuation_subring; subring_of]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(av:A->real)(ring_add k (ring_1 k) (ring_mul k (y:A)
        (ring_inv k x))) <= &1` ASSUME_TAC THENL
     [UNDISCH_TAC `ring_add k (ring_1 k) (ring_mul k (y:A) (ring_inv k x)) IN
         v` THEN
      ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `x:A`; `ring_add k (ring_1 k)
        (ring_mul k (y:A) (ring_inv k x))`] ABSOLUTE_VALUE_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_1; RING_MUL; RING_INV]; DISCH_THEN
         SUBST1_TAC] THEN
    MP_TAC(SPECL [`(av:A->real) x`; `(av:A->real)(ring_add k (ring_1 k)
        (ring_mul k (y:A) (ring_inv k x)))`; `(&1:real)`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_MUL_RID]) in
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(av:A->real) y <= av x` THENL
   [ASM_CASES_TAC `x:A = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_ADD_LZERO] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `av:A->real`; `x:A`; `y:A`] lem)
          THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ASM_CASES_TAC `y:A = ring_0 k` THENL
     [ASM_SIMP_TAC[RING_ADD_RZERO] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`k:A ring`; `v:A->bool`; `av:A->real`; `y:A`; `x:A`] lem)
          THEN
      ASM_SIMP_TAC[RING_ADD_SYM] THEN ASM_REAL_ARITH_TAC]]);;

let ABSOLUTE_VALUE_UNIT_BALL_ULTRAMETRIC_SUB = prove
 (`!k v (av:A->real) x y.
     field k /\ valuation_subring k v /\ absolute_value k av /\
     (!a. a IN ring_carrier k ==> (a IN v <=> av a <= &1)) /\
     x IN ring_carrier k /\ y IN ring_carrier k
     ==> av(ring_sub k x y) <= max (av x) (av y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `av:A->real`; `x:A`;
                 `ring_neg k (y:A)`] ABSOLUTE_VALUE_UNIT_BALL_ULTRAMETRIC) THEN
  ASM_SIMP_TAC[RING_NEG] THEN
  MP_TAC(ISPECL [`k:A ring`; `av:A->real`; `y:A`] ABSOLUTE_VALUE_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Two finite sets of the same size and a relation R that is total on the    *)
(* first into the second and injective: every element of the second is       *)
(* related to an element of the first.                                       *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_INJECTIVE_RELATION_ONTO = prove
 (`!(s:A->bool) (t:B->bool) R n.
        s HAS_SIZE n /\ t HAS_SIZE n /\
        (!x. x IN s ==> ?y. y IN t /\ R x y) /\
        (!x x' y. x IN s /\ x' IN s /\ R x y /\ R x' y ==> x = x')
        ==> !y. y IN t ==> ?x. x IN s /\ R x y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o
    REWRITE_RULE[HAS_SIZE; RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
    STRIP_ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `f:A->B` (LABEL_TAC "f")) (LABEL_TAC "inj")))) THEN
  MP_TAC(ISPECL [`s:A->bool`; `t:B->bool`; `f:A->B`]
    SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o snd o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
    USE_THEN "inj" MATCH_MP_TAC THEN EXISTS_TAC `(f:A->B) x` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN MP_TAC(SPEC `y:B` th)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a quotient in an abelian group.                                 *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_DIV_POW = prove
 (`!G (x:A) y.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> !n. group_pow G (group_div G x y) n =
                group_div G (group_pow G x n) (group_pow G y n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `x:A`; `y:A`; `&n:int`]
    ABELIAN_GROUP_DIV_ZPOW) THEN
  ASM_REWRITE_TAC[GROUP_NPOW]);;

(* ========================================================================= *)
(* 1. THE NODE ORDERS OF A ROOT.                                             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* a is a family of node orders for (dw,da): there are a function gw with    *)
(* the divisor p dw - da and a scaling c of gw on the first chart such that  *)
(* a e is the order at the node xs e of the residue of c gw, for e < m.      *)
(* (The family is determined by dw and da up to multiples of p times the     *)
(* node orders of a function; its class modulo p depends on the classes      *)
(* only.)                                                                    *)
(* ------------------------------------------------------------------------- *)

let curve_cover_node_orders = new_definition
 `curve_cover_node_orders (k:A ring,l:B ring) (h:A->B) (fb:C ring)
        (w1:B->bool,r1:B->C) (m:num,xs:num->C->bool) (p:num)
        (dw:(B->bool)frag,da:(B->bool)frag) (a:num->int) <=>
   ?gw c. gw IN ring_carrier l /\ ~(gw = ring_0 l) /\
          (!P. curve_place (k,l) h P
               ==> curve_ord l P gw =
                   &p * dest_frag dw P - dest_frag da P) /\
          c IN ring_carrier k /\ ring_mul l (h c) gw IN w1 /\
          ~(r1(ring_mul l (h c) gw) = ring_0 fb) /\
          !e. e < m
              ==> a e = curve_ord fb (xs e) (r1(ring_mul l (h c) gw))`;;

let CURVE_COVER_NODE_ORDERS_EXISTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p dw da.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     frag_sub (frag_cmul (&p) dw) da IN curve_principal_divisors (k,l) h
     ==> ?a. curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p (dw,da) a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_CURVE_PRINCIPAL_DIVISORS; curve_cover_node_orders] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `gw:B` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(fun th ->
    let ths = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
    ASSUME_TAC(el 5 ths)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP
    CURVE_TWO_COMPONENT_COVERING_BASE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`; `gw:B`] REGULAR_PROLONGATION_SCALING_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC
   `\e:num. curve_ord fb ((xs:num->C->bool) e)
              ((r1:B->C)(ring_mul l (h(c:A)) gw))` THEN
  MAP_EVERY EXISTS_TAC [`gw:B`; `c:A`] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tropical lemma in this language.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODE_ORDERS_TROPICAL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p dw da a.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p /\
     dw IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
     curve_divisor_degree (k,l) h dw = &0 /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) da /\
     right_coset (free_abelian_group {w | curve_place (k,l) h w})
       (curve_principal_divisors (k,l) h INTER
        {e | curve_divisor_degree (k,l) h e = &0}) da IN
     curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) /\
     curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p (dw,da) a /\
     (!e. e < m ==> (&p) divides a e)
     ==> right_coset (free_abelian_group {w | curve_place (k,l) h w})
           (curve_principal_divisors (k,l) h INTER
            {e | curve_divisor_degree (k,l) h e = &0}) dw IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_node_orders] THEN
  INTRO_TAC "cov g0 dat pp pc dwc dwd ada dak \
             (@gw c. gc gn go sc sw sr sa) sdiv" THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `p:num`; `dw:(B->bool)frag`; `da:(B->bool)frag`; `gw:B`;
    `c:A`] CURVE_COVER_TROPICAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    REMOVE_THEN "sa" (fun th -> ASM_SIMP_TAC[GSYM th]);
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Node orders subtract: from gw, c for (dw,da) and gw', c' for (dw',da')    *)
(* the function gw / gw' with the scaling c / c' serves (dw - dw',da - da'). *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODE_ORDERS_SUB = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p dw da a dw' da' a'.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p (dw,da) a /\
     curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p (dw',da') a'
     ==> curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p
           (frag_sub dw dw',frag_sub da da') (\e. a e - a' e)`,
  let rp1 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`]
  and kf =
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `I:C->C`] in
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_node_orders] THEN
  INTRO_TAC "cov (@gw c. gc gn go sc sw sr sa) \
             (@gw' c'. gc' gn' go' sc' sw' sr' sa')" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul l (gw:B) (ring_inv l gw')`;
    `ring_mul k (c:A) (ring_inv k c')`] THEN
  SUBGOAL_THEN
   `ring_inv l (gw':B) IN ring_carrier l /\
    ~(ring_inv l (gw':B) = ring_0 l) /\
    ring_inv k (c':A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL (rp1 @ [`gw':B`; `c':A`])
    REGULAR_PROLONGATION_SCALING_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "iw" (CONJUNCT1 th) THEN
    LABEL_TAC "inz" (CONJUNCT2(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL
   (rp1 @ [`gw:B`; `ring_inv l (gw':B)`; `c:A`; `ring_inv k (c':A)`])
   REGULAR_PROLONGATION_SCALING_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "mw" (CONJUNCT1 th) THEN
    LABEL_TAC "mnz" (CONJUNCT2(CONJUNCT2 th))) THEN
  ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0] THEN CONJ_TAC THENL
   [X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gw:B`;
                   `ring_inv l (gw':B)`] CURVE_ORD_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `gw':B`]
      CURVE_ORD_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DEST_FRAG_SUB] THEN ASM_SIMP_TAC[] THEN INT_ARITH_TAC;
    X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `curve_place (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                  ((xs:num->C->bool) e)`
    ASSUME_TAC THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     (rp1 @ kf @ [`(xs:num->C->bool) e`; `gw:B`; `ring_inv l (gw':B)`;
                  `c:A`; `ring_inv k (c':A)`])
     REGULAR_PROLONGATION_SCALING_MUL_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     (rp1 @ kf @ [`(xs:num->C->bool) e`; `gw':B`; `c':A`])
     REGULAR_PROLONGATION_SCALING_INV_ORD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the node orders is divisible by p when da is admissible (the   *)
(* degree of the reduction of p dw - da on the first chart).                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODE_ORDERS_SUM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p dw da a.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     dw IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) da /\
     curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p (dw,da) a
     ==> (&p) divides isum {e | e < m} a`,
  let rp1 =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`]
  and unabbrev nm =
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && is_var(rand(concl th)) &&
      fst(dest_var(rand(concl th))) = nm)) in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[curve_cover_node_orders; curve_cover_admissible] THEN
  INTRO_TAC "cov dwc (dag da1 da2) (@gw c. gc gn go sc sw sr sa)" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_ISUM_NODES th) THEN
    LABEL_TAC "gdiv" (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th)) THEN
  SUBGOAL_THEN `!P. P IN dom1 ==> curve_place (k,l) (h:A->B) P`
  (LABEL_TAC "dp1") THENL [ASM_SMT_TAC[COMPONENT_CHART_IMP]; ALL_TAC] THEN
  MP_TAC(ISPECL (rp1 @ [`gw:B`; `c:A`])
    REGULAR_PROLONGATION_SCALED_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `dg = frag_sub (frag_cmul (&p) dw) (da:(B->bool)frag)` THEN
  SUBGOAL_THEN
   `(dg:(B->bool)frag) IN
    group_carrier(free_abelian_group {P | curve_place (k,l) (h:A->B) P})`
  ASSUME_TAC THENL
   [unabbrev "dg" THEN MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_SUB THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_CMUL THEN ASM_REWRITE_TAC[];
      USE_THEN "gdiv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (rp1 @ [`dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
           `pm1:(B->bool)->(C->bool)`; `dg:(B->bool)frag`;
           `ring_mul l ((h:A->B) c) gw`])
   COMPONENT_CHART_REDUCTION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `P:B->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:B->bool`; `c:A`;
                   `gw:B`] CURVE_ORD_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN unabbrev "dg" THEN
    REWRITE_TAC[DEST_FRAG_SUB; DEST_FRAG_CMUL] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  unabbrev "dg" THEN
  REWRITE_TAC[CURVE_CHART_REDUCTION_SUB; CURVE_CHART_REDUCTION_CMUL;
              CURVE_DIVISOR_DEGREE_SUB; CURVE_DIVISOR_DEGREE_CMUL] THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
  SUBGOAL_THEN
   `isum {e:num | e < m}
      (\e. curve_ord fb ((xs:num->C->bool) e)
             ((r1:B->C)(ring_mul l (h(c:A)) gw))) =
    isum {e:num | e < m} a`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (INT_ARITH `x:int = --y ==> y = --x`))
  THEN REWRITE_TAC[INT_DIVIDES_RNEG] THEN
  MATCH_MP_TAC INT_DIVIDES_RMUL THEN REWRITE_TAC[INT_DIVIDES_REFL]);;

(* ========================================================================= *)
(* 2. THE NODE ORDERS OF THE CLASSES KILLED BY p.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* a is a family of node orders of the class x: x is the class of a divisor  *)
(* dx of degree 0 and a is a family of node orders for (dx,0), that is of a  *)
(* function with the divisor p dx.                                           *)
(* ------------------------------------------------------------------------- *)

let curve_cover_torsion_orders = new_definition
 `curve_cover_torsion_orders (k:A ring,l:B ring) (h:A->B) (fb:C ring)
        (w1:B->bool,r1:B->C) (m:num,xs:num->C->bool) (p:num)
        (x:(B->bool)frag->bool) (a:num->int) <=>
   ?dx. dx IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
        curve_divisor_degree (k,l) h dx = &0 /\
        x = right_coset (free_abelian_group {w | curve_place (k,l) h w})
              (curve_principal_divisors (k,l) h INTER
               {e | curve_divisor_degree (k,l) h e = &0}) dx /\
        curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p (dx,frag_0) a`;;

let CURVE_COVER_TORSION_ORDERS_EXISTS = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     x IN group_carrier(curve_pic0 (k,l) h) /\
     group_pow (curve_pic0 (k,l) h) x p = group_id(curve_pic0 (k,l) h)
     ==> ?a. curve_cover_torsion_orders (k,l) h fb (w1,r1) (m,xs) p x a`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov xc xp" THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  REMOVE_THEN "xc" MP_TAC THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dx:(B->bool)frag`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST_ALL_TAC)) THEN
  REMOVE_THEN "xp" MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dx:(B->bool)frag`; `p:num`]
   CURVE_PIC0_POW_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_cmul (&p) (dx:(B->bool)frag)`]
   CURVE_PIC0_EQ_ID) THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_FRAG_CMUL; CURVE_DIVISOR_DEGREE_CMUL;
               INT_MUL_RZERO] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `p:num`; `dx:(B->bool)frag`;
    `frag_0:(B->bool)frag`] CURVE_COVER_NODE_ORDERS_EXISTS) THEN
  ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) frag_0 = x`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->int` THEN DISCH_TAC THEN
  REWRITE_TAC[curve_cover_torsion_orders] THEN
  EXISTS_TAC `dx:(B->bool)frag` THEN ASM_REWRITE_TAC[]);;

let CURVE_COVER_TORSION_ORDERS_SUM = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p x a.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_torsion_orders (k,l) h fb (w1,r1) (m,xs) p x a
     ==> (&p) divides isum {e | e < m} a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_torsion_orders] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `dx:(B->bool)frag` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `p:num`; `dx:(B->bool)frag`;
    `frag_0:(B->bool)frag`; `a:num->int`] CURVE_COVER_NODE_ORDERS_SUM) THEN
  ASM_REWRITE_TAC[CURVE_COVER_ADMISSIBLE_0]);;

(* ------------------------------------------------------------------------- *)
(* The kernel. Residue curve of genus 0 and of characteristic p. If a is a   *)
(* family of node orders for (dw,da), da admissible with class in K0, and b  *)
(* a family of node orders of a class y killed by p, and p divides a e - b e *)
(* for all e < m, then the class of dw divided by y lies in K0.              *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_NODE_ORDERS_KERNEL = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p dw da a y b.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p /\
     dw IN group_carrier(free_abelian_group {w | curve_place (k,l) h w}) /\
     curve_divisor_degree (k,l) h dw = &0 /\
     curve_cover_admissible v (fb,s) (dom1,pm1) (dom2,pm2) da /\
     right_coset (free_abelian_group {w | curve_place (k,l) h w})
       (curve_principal_divisors (k,l) h INTER
        {e | curve_divisor_degree (k,l) h e = &0}) da IN
     curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
       (curve_cover_nodes m (xs,xt)) /\
     curve_cover_node_orders (k,l) h fb (w1,r1) (m,xs) p (dw,da) a /\
     curve_cover_torsion_orders (k,l) h fb (w1,r1) (m,xs) p y b /\
     (!e. e < m ==> (&p) divides (a e - b e))
     ==> group_div (curve_pic0 (k,l) h)
           (right_coset (free_abelian_group {w | curve_place (k,l) h w})
             (curve_principal_divisors (k,l) h INTER
              {e | curve_divisor_degree (k,l) h e = &0}) dw) y IN
         curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
           (curve_cover_nodes m (xs,xt))`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`] in
  REPEAT GEN_TAC THEN REWRITE_TAC[curve_cover_torsion_orders] THEN
  INTRO_TAC "cov g0 dat pp pc dwc dwd ada dak no (@dy. dyc dyd yeq nob) \
             sdiv" THEN
  REMOVE_THEN "yeq" SUBST1_TAC THEN
  USE_THEN "cov" (fun th -> ASSUME_TAC(el 1 (CONJUNCTS
    (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dw:(B->bool)frag`;
    `dy:(B->bool)frag`] CURVE_PIC0_DIV_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   (cv @ [`p:num`; `dw:(B->bool)frag`; `da:(B->bool)frag`; `a:num->int`;
          `dy:(B->bool)frag`; `frag_0:(B->bool)frag`; `b:num->int`])
   CURVE_COVER_NODE_ORDERS_SUB) THEN
  ASM_REWRITE_TAC[FRAG_MODULE `frag_sub (x:A frag) frag_0 = x`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   (cv @ [`t:num`; `ys:num->C->bool`; `ts:num->B`; `p:num`;
          `frag_sub dw (dy:(B->bool)frag)`; `da:(B->bool)frag`;
          `\e:num. (a:num->int) e - b e`])
   CURVE_COVER_NODE_ORDERS_TROPICAL) THEN
  ASM_SIMP_TAC[FREE_ABELIAN_GROUP_FRAG_SUB; CURVE_DIVISOR_DEGREE_SUB;
               INT_SUB_REFL]);;

(* ========================================================================= *)
(* 3. THE COUNT OF THE CLASSES OF K0 KILLED BY p.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Residue curve of genus 0 and of characteristic p, base field of           *)
(* characteristic 0. If K0 has at most p^t classes killed by p, it has       *)
(* exactly p^t, and every family of integers b is, modulo p and for e < t,   *)
(* the family of node orders of a class killed by p. (The p^(2t) classes of  *)
(* Pic0 killed by p are mapped to the p^t families modulo p on e < t; two    *)
(* classes with the same image differ by a class of K0, by the tropical      *)
(* lemma, the node orders having a sum divisible by p.)                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_COUNT = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ring_char fb = p /\ ring_char k = 0 /\
     FINITE {u | u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                       (curve_cover_nodes m (xs,xt)) /\
                 group_pow (curve_pic0 (k,l) h) u p =
                 group_id (curve_pic0 (k,l) h)} /\
     CARD {u | u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                     (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) u p =
               group_id (curve_pic0 (k,l) h)} <= p EXP t
     ==> {u | u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                     (curve_cover_nodes m (xs,xt)) /\
               group_pow (curve_pic0 (k,l) h) u p =
               group_id (curve_pic0 (k,l) h)} HAS_SIZE (p EXP t) /\
         !b:num->int.
            ?x a. x IN group_carrier (curve_pic0 (k,l) h) /\
                  group_pow (curve_pic0 (k,l) h) x p =
                  group_id (curve_pic0 (k,l) h) /\
                  curve_cover_torsion_orders (k,l) h fb (w1,r1) (m,xs) p
                    x a /\
                  !e. e < t ==> (&p) divides (a e - b e)`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`] in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat pp pc k0 fn cn" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "tm"
   (CONJUNCT1(REWRITE_RULE[curve_cover_coordinates] th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "tm" (fun a ->
    LABEL_TAC "gl" (CONJUNCT1(MATCH_MP CURVE_COVER_GENUS_ZERO_GENUS
     (CONJ c (CONJ g a))))))) THEN
  SUBGOAL_THEN `~(p = 0) /\ 0 < p EXP t` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; EXP_LT_0]; ALL_TAC] THEN
  ABBREV_TAC
   `nk = {u | u IN curve_cover_k0 (k,l) (h:A->B) (v:A->bool) (fb:C ring,s)
                    (dom1,pm1) (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
              group_pow (curve_pic0 (k,l) h) u p =
              group_id (curve_pic0 (k,l) h)}` THEN
  ABBREV_TAC
   `hk = {y | y IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
              group_pow (curve_pic0 (k,l) h) y p =
              group_id (curve_pic0 (k,l) h)}` THEN
  SUBGOAL_THEN
   `(hk:((B->bool)frag->bool)->bool) HAS_SIZE (p EXP t * p EXP t)`
  (LABEL_TAC "hs") THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`; `1`]
      CURVE_PIC0_PRIME_POWER_TORSION_CARD) THEN
    ASM_REWRITE_TAC[EXP_1; MULT_CLAUSES; GSYM EXP_ADD] THEN
    REWRITE_TAC[ARITH_RULE `2 * t = t + t`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN (hk:((B->bool)frag->bool)->bool) <=>
        x IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
        group_pow (curve_pic0 (k,l) h) x p = group_id (curve_pic0 (k,l) h)`
  (LABEL_TAC "hm") THENL
   [EXPAND_TAC "hk" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN (nk:((B->bool)frag->bool)->bool) <=>
        u IN curve_cover_k0 (k,l) (h:A->B) (v:A->bool) (fb:C ring,s)
               (dom1,pm1) (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
        group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)`
  (LABEL_TAC "nm") THENL
   [EXPAND_TAC "nk" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `av = \x:(B->bool)frag->bool.
           @a. curve_cover_torsion_orders (k,l) (h:A->B) (fb:C ring)
                 (w1,r1) (m,xs) p x a` THEN
  SUBGOAL_THEN
   `!x. x IN (hk:((B->bool)frag->bool)->bool)
        ==> curve_cover_torsion_orders (k,l) (h:A->B) (fb:C ring)
              (w1,r1) (m,xs) p x ((av:((B->bool)frag->bool)->num->int) x)`
  (LABEL_TAC "avs") THENL
   [X_GEN_TAC `x:(B->bool)frag->bool` THEN
    USE_THEN "hm" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    EXPAND_TAC "av" THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(ISPECL (cv @ [`p:num`; `x:(B->bool)frag->bool`])
      CURVE_COVER_TORSION_ORDERS_EXISTS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN (hk:((B->bool)frag->bool)->bool) /\ y IN hk /\
          (!e. e < t
               ==> (&p) divides
                   ((av:((B->bool)frag->bool)->num->int) x e - av y e))
          ==> group_div (curve_pic0 (k,l) (h:A->B)) x y IN nk`
  (LABEL_TAC "ker") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "avs" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME `(x:(B->bool)frag->bool) IN hk`)) THEN
      MP_TAC(MATCH_MP th (ASSUME `(y:(B->bool)frag->bool) IN hk`))) THEN
    DISCH_THEN(LABEL_TAC "ty") THEN DISCH_THEN(LABEL_TAC "tx") THEN
    SUBGOAL_THEN
     `(&p) divides isum {e:num | e < m}
                     ((av:((B->bool)frag->bool)->num->int) x) /\
      (&p) divides isum {e:num | e < m}
                     ((av:((B->bool)frag->bool)->num->int) y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         (cv @ [`p:num`; `x:(B->bool)frag->bool`;
                `(av:((B->bool)frag->bool)->num->int) x`])
         CURVE_COVER_TORSION_ORDERS_SUM);
        MP_TAC(ISPECL
         (cv @ [`p:num`; `y:(B->bool)frag->bool`;
                `(av:((B->bool)frag->bool)->num->int) y`])
         CURVE_COVER_TORSION_ORDERS_SUM)] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!e. e < m
          ==> (&p) divides
              ((av:((B->bool)frag->bool)->num->int) x e - av y e)`
    (LABEL_TAC "all") THENL
     [MP_TAC(ISPECL
       [`t:num`;
        `\e:num. (av:((B->bool)frag->bool)->num->int) x e - av y e`;
        `&p:int`] ISUM_LAST_DIVIDES) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`(av:((B->bool)frag->bool)->num->int) x`;
        `(av:((B->bool)frag->bool)->num->int) y`; `{e:num | e < m}`]
       ISUM_SUB) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC INT_DIVIDES_SUB THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "nm" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hm" (fun th ->
      STRIP_ASSUME_TAC(REWRITE_RULE[th]
        (ASSUME `(x:(B->bool)frag->bool) IN hk`)) THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[th]
        (ASSUME `(y:(B->bool)frag->bool) IN hk`))) THEN
    CONJ_TAC THENL
     [USE_THEN "tx" (fun th ->
        MP_TAC(REWRITE_RULE[curve_cover_torsion_orders] th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `dx:(B->bool)frag` (fun th ->
        let ths = CONJUNCTS th in
        LABEL_TAC "dxc" (el 0 ths) THEN LABEL_TAC "dxd" (el 1 ths) THEN
        SUBST1_TAC(el 2 ths) THEN LABEL_TAC "nox" (el 3 ths))) THEN
      MP_TAC(ISPECL
       (cv @ [`t:num`; `ys:num->C->bool`; `ts:num->B`; `p:num`;
              `dx:(B->bool)frag`; `frag_0:(B->bool)frag`;
              `(av:((B->bool)frag->bool)->num->int) x`;
              `y:(B->bool)frag->bool`;
              `(av:((B->bool)frag->bool)->num->int) y`])
       CURVE_COVER_NODE_ORDERS_KERNEL) THEN
      ASM_SIMP_TAC[CURVE_COVER_ADMISSIBLE_0; CURVE_PIC0_COSET_0;
                   IN_SUBGROUP_ID];
      MP_TAC(ISPECL
       [`curve_pic0 (k,l) (h:A->B)`; `x:(B->bool)frag->bool`;
        `y:(B->bool)frag->bool`; `&p:int`] ABELIAN_GROUP_DIV_ZPOW) THEN
      ASM_SIMP_TAC[ABELIAN_CURVE_PIC0; GROUP_NPOW] THEN
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[GROUP_DIV_REFL; GROUP_ID]];
    ALL_TAC] THEN
  ABBREV_TAC
   `ph = \x:(B->bool)frag->bool. \e:num.
           if e < t
           then num_of_int((av:((B->bool)frag->bool)->num->int) x e rem &p)
           else 0` THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k,l) (h:A->B)`; `hk:((B->bool)frag->bool)->bool`;
    `nk:((B->bool)frag->bool)->bool`;
    `ph:((B->bool)frag->bool)->num->num`] CARD_LE_FIBRES_SUBGROUP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[HAS_SIZE];
      USE_THEN "fn" ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN USE_THEN "hm" (fun th -> SIMP_TAC[th]);
      MAP_EVERY X_GEN_TAC
       [`x:(B->bool)frag->bool`; `y:(B->bool)frag->bool`] THEN
      EXPAND_TAC "ph" THEN REWRITE_TAC[FUN_EQ_THM] THEN STRIP_TAC THEN
      USE_THEN "ker" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN
      ASM_SIMP_TAC[NUM_OF_INT_REM_EQ]];
    DISCH_THEN(LABEL_TAC "c1")] THEN
  ABBREV_TAC
   `fs = {f:num->num | (!e. e IN {e | e < t} ==> f e IN {n | n < p}) /\
                       (!e. ~(e IN {e | e < t}) ==> f e = 0)}` THEN
  SUBGOAL_THEN `(fs:(num->num)->bool) HAS_SIZE (p EXP t)`
  (LABEL_TAC "fss") THENL
   [EXPAND_TAC "fs" THEN MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
    REWRITE_TAC[HAS_SIZE_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:num->int.
      (\e:num. if e < t then num_of_int(b e rem &p) else 0) IN fs`
  (LABEL_TAC "bfs") THENL
   [GEN_TAC THEN EXPAND_TAC "fs" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NUM_OF_INT_REM_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ph:((B->bool)frag->bool)->num->num) hk SUBSET fs`
  (LABEL_TAC "isub") THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:(B->bool)frag->bool` THEN DISCH_TAC THEN
    EXPAND_TAC "ph" THEN USE_THEN "bfs" MATCH_ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`p EXP t`; `CARD(nk:((B->bool)frag->bool)->bool)`;
    `CARD(IMAGE (ph:((B->bool)frag->bool)->num->num) hk)`]
   MULT_SQUARE_LE_IMP_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [TRANS_TAC LE_TRANS `CARD(fs:(num->num)->bool)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN ASM_SMT_TAC[HAS_SIZE];
        ASM_SMT_TAC[HAS_SIZE; LE_REFL]];
      ASM_SMT_TAC[HAS_SIZE]];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC[HAS_SIZE]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (ph:((B->bool)frag->bool)->num->num) hk = fs`
  (LABEL_TAC "ieq") THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[HAS_SIZE];
    ALL_TAC] THEN
  X_GEN_TAC `b:num->int` THEN
  USE_THEN "bfs" (fun th -> USE_THEN "ieq" (fun ie -> MP_TAC
   (REWRITE_RULE[IN_IMAGE] (REWRITE_RULE[GSYM ie] (SPEC `b:num->int` th)))))
  THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "beq") (LABEL_TAC "xh"))) THEN
  MAP_EVERY EXISTS_TAC
   [`x:(B->bool)frag->bool`; `(av:((B->bool)frag->bool)->num->int) x`] THEN
  USE_THEN "hm" (fun th -> USE_THEN "xh" (fun xh ->
    STRIP_ASSUME_TAC(REWRITE_RULE[th] xh))) THEN
  USE_THEN "avs" (fun th -> USE_THEN "xh" (fun xh ->
    ASSUME_TAC(MATCH_MP th xh))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  REMOVE_THEN "beq" (fun th -> MP_TAC(AP_THM th `e:num`)) THEN
  EXPAND_TAC "ph" THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NUM_OF_INT_REM_EQ] THEN
  MATCH_ACCEPT_TAC(INTEGER_RULE
   `!p x y:int. p divides x - y ==> p divides y - x`));;

(* ========================================================================= *)
(* 4. A PRIME p WITH 0 < |p| < 1: THE COUNT AND DIVISIBILITY.                *)
(* ========================================================================= *)

(* The theorems from here on rest on theorems of FLT/                        *)
(* mg_cover_k0_levels.ml and FLT/mg_cover_k0_genus0.ml. They are proved      *)
(* with a variant of prove without its test on the hypotheses of the result  *)
(* (they have none).                                                         *)

let mg_cover_div_prove(t,tac) =
  let th = TAC_PROOF(([],t),tac) in
  let t' = concl th in
  if t' = t then th else
  try EQ_MP (ALPHA t' t) th
  with Failure _ ->
    failwith "mg_cover_div_prove: justification generated wrong theorem";;

(* ------------------------------------------------------------------------- *)
(* A prime p with 0 < |p| < 1: the residue curve has characteristic p and    *)
(* the base field has characteristic 0.                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_PRIME_SETTING = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt p.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     prime p /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1
     ==> ring_char fb = p /\ ring_char k = 0`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov pp a0 a1" THEN CONJ_TAC THENL
   [USE_THEN "cov" (fun c -> USE_THEN "pp" (fun pth -> REWRITE_TAC
     [MATCH_MP CURVE_COVER_RESIDUE_CHAR (CONJ c pth)])) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ABSOLUTE_VALUE_NUM_CHAR_0 THEN
    MAP_EVERY EXISTS_TAC [`abv:A->real`; `p:num`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cov" (fun th ->
      let b = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th)
      and f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
      REWRITE_TAC[el 5 b; el 0 f])]);;

(* ------------------------------------------------------------------------- *)
(* K0 has exactly p^t classes killed by p.                                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_TORSION_CARD = mg_cover_div_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb)
     ==> {u | u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (u) p
            = group_id (curve_pic0 (k,l) h)} HAS_SIZE (p EXP t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP CURVE_COVER_K0_TORSION_CARD_LE th) THEN MP_TAC th) THEN
  INTRO_TAC "cov g0 dat pp p2 a0 a1 lc l1 l2" THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  USE_THEN "cov" (fun c -> USE_THEN "pp" (fun pth -> USE_THEN "a0" (fun x ->
    USE_THEN "a1" (fun y -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_PRIME_SETTING
       (CONJ c (CONJ pth (CONJ x y)))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`; `t:num`; `ys:num->C->bool`;
    `ts:num->B`; `p:num`] CURVE_COVER_K0_TORSION_COUNT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* K0 is p-divisible: every class z of K0 is p times a class of K0. (Pic0    *)
(* is divisible: z = p w0; a family of node orders of w0 for the fibre       *)
(* divisor of z is, modulo p, that of a class x killed by p; then w0 - x     *)
(* lies in K0, by the tropical lemma.)                                       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_DIVISIBLE = mg_cover_div_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam z.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     z IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt))
     ==> ?w. w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (w) p
            = z`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`] in
  let rec use_labels ls kf =
    match ls with
      [] -> kf []
    | lb::r -> USE_THEN lb (fun th -> use_labels r (fun ths -> kf (th::ths)))
  in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2 a0 a1 lc l1 l2 zk" THEN
  use_labels ["cov"; "g0"; "dat"; "pp"; "p2"; "a0"; "a1"; "lc"; "l1"; "l2"]
   (fun ths -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_K0_TORSION_CARD_LE (end_itlist CONJ ths))) THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    ASSUME_TAC(el 1 (CONJUNCTS
     (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "gdiv" (MATCH_MP CURVE_COVER_GOOD_DIVISOR_IN_DIVISORS th) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  USE_THEN "dat" (fun th -> LABEL_TAC "tm"
   (CONJUNCT1(REWRITE_RULE[curve_cover_coordinates] th))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "pp" (fun pth -> USE_THEN "a0" (fun x ->
    USE_THEN "a1" (fun y -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_PRIME_SETTING
       (CONJ c (CONJ pth (CONJ x y)))))))) THEN
  MP_TAC(ISPECL
   (cv @ [`t:num`; `ys:num->C->bool`; `ts:num->B`; `p:num`])
   CURVE_COVER_K0_TORSION_COUNT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "sur" o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `(z:(B->bool)frag->bool) IN group_carrier (curve_pic0 (k,l) (h:A->B))`
  ASSUME_TAC THENL
   [USE_THEN "ksub" (MP_TAC o CONJUNCT1 o REWRITE_RULE[subgroup_of]) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?t0. t0 IN ring_carrier l /\ transcendental_over (k,l) (h:A->B) t0 /\
         finite_extension
          (subfield_generated l (t0 INSERT IMAGE h (ring_carrier k)),l) I`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      CURVE_OVER_TRANSCENDENTAL_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[FIELD_EXTENSION_CHAR0_PERFECT];
      MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[transcendental_over]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `&p:int`; `z:(B->bool)frag->bool`]
   CURVE_PIC0_ZDIVISIBLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_SMT_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_NPOW] THEN
  DISCH_THEN(X_CHOOSE_THEN `w0:(B->bool)frag->bool`
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "pz"))) THEN
  ASM_SIMP_TAC[CURVE_PIC0] THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dw0:(B->bool)frag`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "dwc") (LABEL_TAC "dwd"))
     SUBST_ALL_TAC)) THEN
  REMOVE_THEN "pz" MP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dw0:(B->bool)frag`; `p:num`]
   CURVE_PIC0_POW_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "pz") THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "zk" (fun zk -> USE_THEN "pz" (fun pz ->
      let th = MATCH_MP CURVE_COVER_K0_DIVISOR (CONJ c (CONJ g (CONJ a zk)))
      in LABEL_TAC "fz" (CONJUNCT1 th) THEN
         MP_TAC(TRANS pz (CONJUNCT2 th))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a ->
    USE_THEN "fz" (fun f ->
      (let ths = CONJUNCTS(MATCH_MP CURVE_COVER_FIBRE_DIVISOR_K0
                   (CONJ c (CONJ a f))) in
       LABEL_TAC "ada" (el 0 ths) THEN LABEL_TAC "dak" (el 2 ths))))) THEN
  ABBREV_TAC
   `da = frag_sub
          (curve_cover_k0_divisor (k,l) (h:A->B) (dom1,pm1)
            (t,ys:num->C->bool,ts) z)
          (curve_cover_base_divisor (k,l) h (dom1,pm1) (t,ys,ts))` THEN
  SUBGOAL_THEN
   `(da:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h da = &0 /\
    frag_cmul (&p) (dw0:(B->bool)frag) IN
    group_carrier(free_abelian_group {w | curve_place (k,l) (h:A->B) w}) /\
    curve_divisor_degree (k,l) h (frag_cmul (&p) dw0) = &0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "gdiv" MATCH_MP_TAC THEN USE_THEN "ada"
       (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[curve_cover_admissible]);
      USE_THEN "cov" (fun c -> USE_THEN "ada" (fun a -> ACCEPT_TAC
       (MATCH_MP CURVE_COVER_ADMISSIBLE_DEGREE (CONJ c a))));
      MATCH_MP_TAC FREE_ABELIAN_GROUP_FRAG_CMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[CURVE_DIVISOR_DEGREE_CMUL; INT_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `frag_cmul (&p) (dw0:(B->bool)frag)`;
    `da:(B->bool)frag`] CURVE_PIC0_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   (cv @ [`p:num`; `dw0:(B->bool)frag`; `da:(B->bool)frag`])
   CURVE_COVER_NODE_ORDERS_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `na:num->int` (LABEL_TAC "no0")) THEN
  MP_TAC(ISPECL
   (cv @ [`p:num`; `dw0:(B->bool)frag`; `da:(B->bool)frag`; `na:num->int`])
   CURVE_COVER_NODE_ORDERS_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "s0") THEN
  USE_THEN "sur" (MP_TAC o SPEC `na:num->int`) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:(B->bool)frag->bool`
   (X_CHOOSE_THEN `nb:num->int` (fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "xc" (el 0 ths) THEN LABEL_TAC "xp" (el 1 ths) THEN
      LABEL_TAC "tx" (el 2 ths) THEN LABEL_TAC "cg" (el 3 ths)))) THEN
  MP_TAC(ISPECL
   (cv @ [`p:num`; `x:(B->bool)frag->bool`; `nb:num->int`])
   CURVE_COVER_TORSION_ORDERS_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "s1") THEN
  SUBGOAL_THEN
   `!e. e < m ==> (&p) divides ((na:num->int) e - nb e)`
  (LABEL_TAC "all") THENL
   [MP_TAC(ISPECL
     [`t:num`; `\e:num. (na:num->int) e - nb e`; `&p:int`]
     ISUM_LAST_DIVIDES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`na:num->int`; `nb:num->int`; `{e:num | e < m}`]
        ISUM_SUB) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC INT_DIVIDES_SUB THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `e:num` THEN DISCH_TAC THEN
      REMOVE_THEN "cg" (MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_ACCEPT_TAC(INTEGER_RULE
       `!p x y:int. p divides x - y ==> p divides y - x`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   (cv @ [`t:num`; `ys:num->C->bool`; `ts:num->B`; `p:num`;
          `dw0:(B->bool)frag`; `da:(B->bool)frag`; `na:num->int`;
          `x:(B->bool)frag->bool`; `nb:num->int`])
   CURVE_COVER_NODE_ORDERS_KERNEL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  EXISTS_TAC
   `group_div (curve_pic0 (k,l) (h:A->B))
      (right_coset (free_abelian_group {w | curve_place (k,l) h w})
        (curve_principal_divisors (k,l) h INTER
         {e | curve_divisor_degree (k,l) h e = &0}) dw0)
      (x:(B->bool)frag->bool)` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`curve_pic0 (k,l) (h:A->B)`;
    `right_coset (free_abelian_group {w | curve_place (k,l) (h:A->B) w})
       (curve_principal_divisors (k,l) h INTER
        {e | curve_divisor_degree (k,l) h e = &0}) dw0`;
    `x:(B->bool)frag->bool`; `&p:int`] ABELIAN_GROUP_DIV_ZPOW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_CURVE_PIC0] THEN ASM_SIMP_TAC[CURVE_PIC0] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `dw0:(B->bool)frag` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_NPOW] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "xp" SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `dw0:(B->bool)frag`; `p:num`]
   CURVE_PIC0_POW_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[group_div; GROUP_INV_ID] THEN ASM_SIMP_TAC[GROUP_MUL_RID]);;

(* ========================================================================= *)
(* 5. THE RESIDUES OF THE COORDINATES OVER lam AND THE CLASSES KILLED BY p.  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* An element lam with |lam|^(p-1) = |p| and 0 < |p| < 1 is not 0 and has    *)
(* 0 < |lam| < 1.                                                            *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTE_VALUE_ROOT_OF_PRIME_FACTS = prove
 (`!k (abv:A->real) p lam.
        absolute_value k abv /\ prime p /\
        &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
        lam IN ring_carrier k /\
        abv lam pow (p - 1) = abv (ring_of_num k p)
        ==> ~(lam = ring_0 k) /\ &0 < abv lam /\ abv lam < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p - 1 = 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(lam:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC
     `(abv:A->real) (ring_0 k) pow (p - 1) = abv (ring_of_num k p)` THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[REAL_POW_ZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `lam:A`]
    ABSOLUTE_VALUE_POS_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`p - 1`; `(abv:A->real) lam`] REAL_POW_LE_1) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Residues of quotients: for |c| <= |a|, a <> 0, the quotient c / a lies in *)
(* v and its residue is 0 iff |c| < |a|; two such quotients c / a, c' / a    *)
(* have the same residue iff |c - c'| < |a|.                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_RESIDUE_QUOTIENT_EQ_0 = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt c a.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     c IN ring_carrier k /\ a IN ring_carrier k /\ ~(a = ring_0 k) /\
     abv c <= abv a
     ==> ring_div k c a IN v /\
         (s(ring_div k c a) = ring_0 fb <=> abv c < abv a)`,
  REPEAT GEN_TAC THEN INTRO_TAC "cov cc ac an le" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    (let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
     ASSUME_TAC(el 0 f) THEN ASSUME_TAC(el 5 f))) THEN
  SUBGOAL_THEN
   `ring_div k (c:A) a IN ring_carrier k /\ &0 < (abv:A->real) a /\
    abv(ring_div k c a) = abv c / abv a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_DIV; ABSOLUTE_VALUE_DIV] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_div k (c:A) a IN v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ring_div k (c:A) a` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_CASES_TAC `ring_div k (c:A) a = ring_0 k` THENL
   [SUBGOAL_THEN `c:A = ring_0 k` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[FIELD_DIV_EQ_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`;
                   `ring_div k (c:A) a`]
      ABSOLUTE_VALUE_VALUATION_UNIT_CASES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID]]);;

let CURVE_COVER_RESIDUE_QUOTIENT_EQ = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt c c' a.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     c IN ring_carrier k /\ c' IN ring_carrier k /\
     a IN ring_carrier k /\ ~(a = ring_0 k) /\
     abv c <= abv a /\ abv c' <= abv a
     ==> (s(ring_div k c a) = s(ring_div k c' a) <=>
          abv(ring_sub k c c') < abv a)`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`]
  and fl = prove
   (`!(r:A ring) c c' a.
        field r /\ c IN ring_carrier r /\ c' IN ring_carrier r /\
        a IN ring_carrier r /\ ~(a = ring_0 r)
        ==> ring_div r (ring_sub r c c') a =
            ring_sub r (ring_div r c a) (ring_div r c' a)`,
    FIELD_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov cc cc' ac an le le'" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    (let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
     ASSUME_TAC(el 0 f) THEN ASSUME_TAC(el 5 f))) THEN
  SUBGOAL_THEN
   `ring_sub k (c:A) c' IN ring_carrier k /\
    (abv:A->real)(ring_sub k c c') <= abv a`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB] THEN
    MP_TAC(ISPECL [`k:A ring`; `v:A->bool`; `abv:A->real`; `c:A`; `c':A`]
      ABSOLUTE_VALUE_UNIT_BALL_ULTRAMETRIC_SUB) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL (cv @ [`c:A`; `a:A`]) CURVE_COVER_RESIDUE_QUOTIENT_EQ_0) THEN
  MP_TAC(ISPECL (cv @ [`c':A`; `a:A`]) CURVE_COVER_RESIDUE_QUOTIENT_EQ_0) THEN
  MP_TAC(ISPECL (cv @ [`ring_sub k (c:A) c'`; `a:A`])
    CURVE_COVER_RESIDUE_QUOTIENT_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`k:A ring`; `c:A`; `c':A`; `a:A`] fl) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_SUB_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Two classes x, y of K0 of radius at most |lam| < 1 whose coordinates      *)
(* have the same residues after division by lam: x / y has radius < |lam|.   *)
(* (The coordinates are additive modulo products of radii.)                  *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_RESIDUE_DIFFERENCE = mg_cover_div_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts lam x y.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     lam IN ring_carrier k /\ &0 < abv lam /\ abv lam < &1 /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x <= abv lam /\
     curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) y <= abv lam /\
     (!j. j < t
          ==> s(ring_div k (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                              (t,ys,ts) x j) lam) =
              s(ring_div k (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                              (t,ys,ts) y j) lam))
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts)
           (group_div (curve_pic0 (k,l) h) x y) < abv lam`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`]
  and rl = prove
   (`!(r:A ring) a b c d.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> d = ring_add r (ring_sub r a b)
                  (ring_sub r (ring_sub r d (ring_add r a c))
                              (ring_sub r (ring_0 r) (ring_add r b c)))`,
    REPEAT STRIP_TAC THEN RING_TAC) in
  REPEAT GEN_TAC THEN INTRO_TAC "cov g0 dat lc l0 l1 xk yk rx ry res" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    (let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
     ASSUME_TAC(el 0 f) THEN ASSUME_TAC(el 1 f) THEN ASSUME_TAC(el 13 f))
    THEN LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN
   `(y:(B->bool)frag->bool) IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
    group_inv (curve_pic0 (k,l) h) y IN
    curve_cover_k0 (k,l) h (v:A->bool) (fb:C ring,s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt)) /\
    group_mul (curve_pic0 (k,l) h) x (group_inv (curve_pic0 (k,l) h) y) IN
    curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt))`
  (CONJUNCTS_THEN2 (LABEL_TAC "yc")
    (CONJUNCTS_THEN2 (LABEL_TAC "yik") (LABEL_TAC "xyk"))) THENL
   [ASM_SMT_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_MUL; subgroup_of; SUBSET];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "xk" (fun xk -> USE_THEN "yk" (fun yk ->
    USE_THEN "yik" (fun yik -> USE_THEN "xyk" (fun xyk ->
      let coord th = CONJUNCT1(MATCH_MP CURVE_COVER_K0_COORDINATES
                       (CONJ c (CONJ g (CONJ a th)))) in
      LABEL_TAC "rm" (CONJUNCT2(MATCH_MP CURVE_COVER_K0_RADIUS_MUL
        (CONJ c (CONJ g (CONJ a (CONJ yk yk)))))) THEN
      LABEL_TAC "ad1" (MATCH_MP CURVE_COVER_K0_COORDINATE_ADD
        (CONJ c (CONJ g (CONJ a (CONJ xk yik))))) THEN
      LABEL_TAC "ad2" (MATCH_MP CURVE_COVER_K0_COORDINATE_ADD
        (CONJ c (CONJ g (CONJ a (CONJ yk yik))))) THEN
      LABEL_TAC "kx" (coord xk) THEN LABEL_TAC "ky" (coord yk) THEN
      LABEL_TAC "ki" (coord yik) THEN LABEL_TAC "kxy" (coord xyk) THEN
      LABEL_TAC "cid"
       (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `x:(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(fun th -> LABEL_TAC "bx0" (CONJUNCT1 th) THEN
                       LABEL_TAC "bx" (CONJUNCT1(CONJUNCT2 th))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
    `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
    `ys:num->C->bool`; `ts:num->B`; `y:(B->bool)frag->bool`]
   CURVE_COVER_K0_RADIUS_BOUNDS) THEN
  DISCH_THEN(fun th -> LABEL_TAC "by0" (CONJUNCT1 th) THEN
                       LABEL_TAC "by" (CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN `~(lam:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "l0" MP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `abv:A->real`] ABSOLUTE_VALUE_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[group_div; CURVE_COVER_K0_RADIUS_LT] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MAP_EVERY (fun lb -> REMOVE_THEN lb (fun th ->
      LABEL_TAC lb (MATCH_MP th (ASSUME `(j:num) < t`))))
   ["ad1"; "ad2"; "res"; "kx"; "ky"; "ki"; "kxy"; "bx"; "by"; "cid"] THEN
  SUBGOAL_THEN
   `group_mul (curve_pic0 (k,l) (h:A->B)) y
      (group_inv (curve_pic0 (k,l) h) y) = group_id (curve_pic0 (k,l) h)`
  (fun th -> REMOVE_THEN "ad2" (LABEL_TAC "ad2" o REWRITE_RULE[th])) THENL
   [ASM_SIMP_TAC[GROUP_MUL_RINV]; ALL_TAC] THEN
  REMOVE_THEN "cid" (fun c ->
    REMOVE_THEN "ad2" (LABEL_TAC "ad2" o REWRITE_RULE[c])) THEN
  REMOVE_THEN "rm" (fun r ->
    REMOVE_THEN "ad1" (LABEL_TAC "ad1" o REWRITE_RULE[r]) THEN
    REMOVE_THEN "ad2" (LABEL_TAC "ad2" o REWRITE_RULE[r])) THEN
  ABBREV_TAC
   `ca = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts) x j` THEN
  ABBREV_TAC
   `cb = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts) y j` THEN
  ABBREV_TAC
   `ci = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts) (group_inv (curve_pic0 (k,l) h) y) j` THEN
  ABBREV_TAC
   `cx = curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
           (t,ys:num->C->bool,ts)
           (group_mul (curve_pic0 (k,l) h) x
              (group_inv (curve_pic0 (k,l) h) y)) j` THEN
  ABBREV_TAC
   `rx = curve_cover_k0_radius (k,l) (h:A->B) (abv:A->real) (dom1,pm1)
           (t,ys:num->C->bool,ts) x` THEN
  ABBREV_TAC
   `ry = curve_cover_k0_radius (k,l) (h:A->B) (abv:A->real) (dom1,pm1)
           (t,ys:num->C->bool,ts) y` THEN
  SUBGOAL_THEN
   `(ca:A) IN ring_carrier k /\ (cb:A) IN ring_carrier k /\
    (ci:A) IN ring_carrier k /\ (cx:A) IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL (cv @ [`ca:A`; `cb:A`; `lam:A`])
    CURVE_COVER_RESIDUE_QUOTIENT_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "res" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ca:A`; `cb:A`; `ci:A`; `cx:A`] rl) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `abv:A->real`; `ring_sub k (ca:A) cb`;
    `ring_sub k (ring_sub k (cx:A) (ring_add k ca ci))
                (ring_sub k (ring_0 k) (ring_add k cb ci))`]
   ABSOLUTE_VALUE_UNIT_BALL_ULTRAMETRIC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `v:A->bool`; `abv:A->real`;
    `ring_sub k (cx:A) (ring_add k ca ci)`;
    `ring_sub k (ring_0 k) (ring_add k (cb:A) ci)`]
   ABSOLUTE_VALUE_UNIT_BALL_ULTRAMETRIC_SUB) THEN
  ASM_SIMP_TAC[RING_SUB; RING_ADD; RING_0] THEN
  MP_TAC(ISPECL [`rx:real`; `(abv:A->real) lam`; `ry:real`;
                 `(abv:A->real) lam`] REAL_LE_MUL2) THEN
  MP_TAC(ISPECL [`ry:real`; `(abv:A->real) lam`; `ry:real`;
                 `(abv:A->real) lam`] REAL_LE_MUL2) THEN
  MP_TAC(ISPECL [`(abv:A->real) lam`; `(abv:A->real) lam`; `&1`]
    REAL_LT_LMUL) THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN
  USE_THEN "ad1" MP_TAC THEN USE_THEN "ad2" MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A class x of K0 of radius at most |lam| whose p-th power has all          *)
(* coordinates of absolute value < |lam|^p: the residues al j of the         *)
(* coordinates of x divided by lam are the polar parts of a function hh of   *)
(* L(sum ys) with hh^p - hh constant on the nodes (a fixed point of the      *)
(* Frobenius-linear map of the polar parts). By the level one law: the       *)
(* second function has polar parts 0, so it is a constant.                   *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_POLAR_FIXED = mg_cover_div_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x <= abv lam /\
     (!j. j < t
          ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     (group_pow (curve_pic0 (k,l) h) x p) j) <
              abv lam pow p)
     ==> ?hh. hh IN curve_lspace (subfield_generated fb (IMAGE s v),fb) I
                     (iterate frag_add (IMAGE ys {j | j < t}) frag_of) /\
              (!j. j < t
                   ==> curve_eval (subfield_generated fb (IMAGE s v),fb) I
                         (ys j) (ring_mul fb (r1 (ts j)) hh) =
                       s (ring_div k (curve_cover_k0_coordinate (k,l) h
                                        (dom1,pm1) (t,ys,ts) x j) lam)) /\
              (!e. e < m
                   ==> ring_sub fb
                        (ring_pow fb
                          (curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (xs e) hh) p)
                        (curve_eval (subfield_generated fb (IMAGE s v),fb)
                           I (xs e) hh) =
                       ring_sub fb
                        (ring_pow fb
                          (curve_eval (subfield_generated fb (IMAGE s v),fb)
                             I (xs 0) hh) p)
                        (curve_eval (subfield_generated fb (IMAGE s v),fb)
                           I (xs 0) hh))`,
  let cv =
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `abv:A->real`; `pv:A`;
    `fb:C ring`; `s:A->C`; `w1:B->bool`; `r1:B->C`;
    `dom1:(B->bool)->bool`; `nodes1:(C->bool)->bool`;
    `pm1:(B->bool)->(C->bool)`; `w2:B->bool`; `r2:B->C`;
    `dom2:(B->bool)->bool`; `nodes2:(C->bool)->bool`;
    `pm2:(B->bool)->(C->bool)`; `m:num`; `adom:num->(B->bool)->bool`;
    `t1:num->B`; `t2:num->B`; `q:num->A`; `wd:num->num`;
    `xs:num->C->bool`; `xt:num->C->bool`]
  and kf =
   [`subfield_generated fb (IMAGE (s:A->C) v)`; `fb:C ring`; `I:C->C`] in
  let rec use_labels ls kk =
    match ls with
      [] -> kk []
    | lb::r -> USE_THEN lb (fun th -> use_labels r (fun ths -> kk (th::ths)))
  in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2 a0 a1 lc l1 l2 xk rx sm" THEN
  use_labels ["cov"; "g0"; "dat"; "pp"; "p2"; "a0"; "a1"; "lc"; "l1"; "l2";
              "xk"; "rx"]
   (fun ths -> MP_TAC(CONJUNCT2
     (MATCH_MP CURVE_COVER_K0_LEVEL_ONE (end_itlist CONJ ths)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `hh:C` (X_CHOOSE_THEN `hh':C`
   (X_CHOOSE_THEN `c0:C` (fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "h1" (el 0 ths) THEN LABEL_TAC "h2" (el 1 ths) THEN
      LABEL_TAC "c0" (el 2 ths) THEN LABEL_TAC "pol" (el 3 ths) THEN
      LABEL_TAC "nod" (el 4 ths))))) THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_NODES th) THEN
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_CHARTS th) THEN
    (let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
     MAP_EVERY ASSUME_TAC
      [el 0 f; el 5 f; el 7 f; el 8 f; el 10 f; el 13 f]) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `p:num`; `lam:A`]
    ABSOLUTE_VALUE_ROOT_OF_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow (curve_pic0 (k,l) (h:A->B)) x p IN
    curve_cover_k0 (k,l) h (v:A->bool) (fb:C ring,s) (dom1,pm1) (dom2,pm2)
      (curve_cover_nodes m (xs,xt))`
  (LABEL_TAC "xpk") THENL
   [MATCH_MP_TAC IN_SUBGROUP_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "xpk" (fun xp -> LABEL_TAC "kp" (CONJUNCT1
     (MATCH_MP CURVE_COVER_K0_COORDINATES
       (CONJ c (CONJ g (CONJ a xp))))))))) THEN
  SUBGOAL_THEN
   `ring_pow k (lam:A) p IN ring_carrier k /\
    ~(ring_pow k (lam:A) p = ring_0 k) /\
    (abv:A->real)(ring_pow k lam p) = abv lam pow p`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW; FIELD_POW_EQ_0] THEN
    MATCH_MP_TAC ABSOLUTE_VALUE_POW THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[field];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
              ((ys:num->C->bool) j) (ring_mul fb ((r1:B->C) (ts j)) hh') =
            ring_0 fb`
  (LABEL_TAC "pol0") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pol" (fun th -> REWRITE_TAC
     [CONJUNCT2(MATCH_MP th (ASSUME `(j:num) < t`))]) THEN
    MP_TAC(ISPECL
     (cv @ [`curve_cover_k0_coordinate (k,l) (h:A->B) (dom1,pm1)
               (t,ys:num->C->bool,ts)
               (group_pow (curve_pic0 (k,l) h) x p) j`;
            `ring_pow k (lam:A) p`]) CURVE_COVER_RESIDUE_QUOTIENT_EQ_0) THEN
    USE_THEN "kp" (fun th -> ASSUME_TAC
     (CONJUNCT1(MATCH_MP th (ASSUME `(j:num) < t`)))) THEN
    USE_THEN "sm" (fun th -> ASSUME_TAC
     (MATCH_MP th (ASSUME `(j:num) < t`))) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    MP_TAC(SPEC `hh':C` (CONJUNCT2
     (MATCH_MP CURVE_COVER_POLAR_PARTS (CONJ c (CONJ g a)))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hc") THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `v:A->bool`; `fb:C ring`; `s:A->C`;
    `w1:B->bool`; `r1:B->C`] REGULAR_PROLONGATION_RESIDUE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sv0" o CONJUNCT1) THEN
  SUBGOAL_THEN `!c:C. c IN IMAGE (s:A->C) v ==> c IN ring_carrier fb`
  (LABEL_TAC "sv") THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w y:C. curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I w y
            IN IMAGE s v`
  (LABEL_TAC "evc") THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL (kf @ [`w:C->bool`; `y:C`]) CURVE_EVAL_IN_CARRIER) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. e < m
        ==> ring_add fb
             (ring_sub fb
               (ring_pow fb
                 (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
                    ((xs:num->C->bool) e) hh) p)
               (curve_eval (subfield_generated fb (IMAGE s v),fb) I
                  (xs e) hh)) c0 = hh'`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `e:num` THEN DISCH_TAC THEN
    USE_THEN "nod" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `(e:num) < m`))]) THEN
    MP_TAC(ISPECL (kf @ [`(xs:num->C->bool) e`; `hh':C`])
      CURVE_EVAL_CONST) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[COMPONENT_CHART_IMP];
    ALL_TAC] THEN
  EXISTS_TAC `hh:C` THEN
  CONJ_TAC THENL [USE_THEN "h1" ACCEPT_TAC; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "pol" (fun th -> REWRITE_TAC
     [CONJUNCT1(MATCH_MP th (ASSUME `(j:num) < t`))]);
    ALL_TAC] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`fb:C ring`;
    `ring_sub fb
      (ring_pow fb
        (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
           ((xs:num->C->bool) e) hh) p)
      (curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs e) hh)`;
    `ring_sub fb
      (ring_pow fb
        (curve_eval (subfield_generated fb (IMAGE (s:A->C) v),fb) I
           ((xs:num->C->bool) 0) hh) p)
      (curve_eval (subfield_generated fb (IMAGE s v),fb) I (xs 0) hh)`;
    `c0:C`] RING_ADD_RCANCEL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  USE_THEN "eq" (fun th -> REWRITE_TAC
   [MATCH_MP th (ASSUME `(e:num) < m`); MATCH_MP th (ASSUME `0 < m`)]));;

(* ------------------------------------------------------------------------- *)
(* Two classes of K0 with the same p-th power whose quotient has radius      *)
(* < |lam| are equal (the quotient is killed by p, and a class of K0 killed  *)
(* by p other than 0 has radius |lam|).                                      *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_POWER_INJECTIVE = mg_cover_div_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam x y.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     y IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     group_pow (curve_pic0 (k,l) h) x p =
     group_pow (curve_pic0 (k,l) h) y p /\
     curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts)
       (group_div (curve_pic0 (k,l) h) x y) < abv lam
     ==> x = y`,
  let rec use_labels ls kk =
    match ls with
      [] -> kk []
    | lb::r -> USE_THEN lb (fun th -> use_labels r (fun ths -> kk (th::ths)))
  in
  let ps = ["cov"; "g0"; "dat"; "pp"; "p2"; "a0"; "a1"; "lc"; "l1"; "l2"] in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2 a0 a1 lc l1 l2 xk yk pe dl" THEN
  USE_THEN "cov" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th))) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  SUBGOAL_THEN `abelian_group (curve_pic0 (k,l) (h:A->B))`
  (LABEL_TAC "ab") THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:(B->bool)frag->bool) IN group_carrier (curve_pic0 (k,l) (h:A->B)) /\
    y IN group_carrier (curve_pic0 (k,l) h)`
  (CONJUNCTS_THEN2 (LABEL_TAC "xc") (LABEL_TAC "yc")) THENL
   [USE_THEN "ksub" (MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_div (curve_pic0 (k,l) (h:A->B)) x y =
    group_id (curve_pic0 (k,l) h)`
  MP_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "dne") THEN
    SUBGOAL_THEN
     `group_div (curve_pic0 (k,l) (h:A->B)) x y IN
      curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt))`
    (LABEL_TAC "dk") THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (curve_pic0 (k,l) (h:A->B))
        (group_div (curve_pic0 (k,l) h) x y) p =
      group_id (curve_pic0 (k,l) h)`
    (LABEL_TAC "dp") THENL
     [use_labels ["ab"; "xc"; "yc"] (fun ths -> REWRITE_TAC
       [MATCH_MP ABELIAN_GROUP_DIV_POW (end_itlist CONJ ths)]) THEN
      USE_THEN "pe" SUBST1_TAC THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN MATCH_MP_TAC GROUP_POW THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    use_labels (ps @ ["dk"; "dp"; "dne"]) (fun ths -> MP_TAC
     (MATCH_MP CURVE_COVER_K0_TORSION_RADIUS (end_itlist CONJ ths))) THEN
    USE_THEN "dl" MP_TAC THEN REAL_ARITH_TAC;
    USE_THEN "xc" (fun a -> USE_THEN "yc" (fun b ->
      REWRITE_TAC[MATCH_MP GROUP_DIV_EQ_ID (CONJ a b)]))]);;

(* ------------------------------------------------------------------------- *)
(* The class 0 has radius 0.                                                 *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_RADIUS_ID = prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts)
     ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts)
           (group_id (curve_pic0 (k,l) h)) = &0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    ASSUME_TAC(MATCH_MP CURVE_COVER_K0_COORDINATE_ID th) THEN
    ASSUME_TAC(el 5 (CONJUNCTS
      (MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE (CONJUNCT1 th))))) THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN
  REWRITE_TAC[CURVE_COVER_K0_RADIUS_BOUNDS] THEN
  REWRITE_TAC[CURVE_COVER_K0_RADIUS_LE; REAL_LE_REFL] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x = &0 ==> x <= &0`) THEN
  MATCH_MP_TAC ABSOLUTE_VALUE_0 THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* For such a class x there is a class u of K0 killed by p, of radius at     *)
(* most |lam|, whose coordinates have the same residues after division by    *)
(* lam. (The classes of K0 killed by p are mapped by these residues one to   *)
(* one into the p^t fixed points; there are p^t of them, so the map is       *)
(* onto.)                                                                    *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_POLAR_TORSION = mg_cover_div_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam x.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     x IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
            (curve_cover_nodes m (xs,xt)) /\
     curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) x <= abv lam /\
     (!j. j < t
          ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts)
                     (group_pow (curve_pic0 (k,l) h) x p) j) <
              abv lam pow p)
     ==> ?u. u IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
                    (curve_cover_nodes m (xs,xt)) /\
             group_pow (curve_pic0 (k,l) h) u p =
             group_id (curve_pic0 (k,l) h) /\
             curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) u <=
             abv lam /\
             !j. j < t
                 ==> s (ring_div k (curve_cover_k0_coordinate (k,l) h
                                      (dom1,pm1) (t,ys,ts) x j) lam) =
                     s (ring_div k (curve_cover_k0_coordinate (k,l) h
                                      (dom1,pm1) (t,ys,ts) u j) lam)`,
  let rec use_labels ls kk =
    match ls with
      [] -> kk []
    | lb::r -> USE_THEN lb (fun th -> use_labels r (fun ths -> kk (th::ths)))
  in
  let ps = ["cov"; "g0"; "dat"; "pp"; "p2"; "a0"; "a1"; "lc"; "l1"; "l2"] in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2 a0 a1 lc l1 l2 xk rx sm" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    (let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
     MAP_EVERY ASSUME_TAC [el 0 f; el 1 f]) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `p:num`; `lam:A`]
    ABSOLUTE_VALUE_ROOT_OF_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cov" (fun c -> USE_THEN "pp" (fun pth -> USE_THEN "a0" (fun x ->
    USE_THEN "a1" (fun y -> STRIP_ASSUME_TAC
     (MATCH_MP CURVE_COVER_PRIME_SETTING
       (CONJ c (CONJ pth (CONJ x y)))))))) THEN
  use_labels ps (fun ths -> LABEL_TAC "ns"
    (MATCH_MP CURVE_COVER_K0_TORSION_CARD (end_itlist CONJ ths))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "g0" (fun g -> USE_THEN "dat" (fun a ->
    USE_THEN "pp" (fun pth -> LABEL_TAC "fxs"
     (MATCH_MP CURVE_COVER_FROBENIUS_FIXED_SIZE
       (CONJ c (CONJ g (CONJ a (CONJ pth
          (ASSUME `ring_char (fb:C ring) = p`)))))))))) THEN
  USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> LABEL_TAC "cid"
    (MATCH_MP CURVE_COVER_K0_COORDINATE_ID (CONJ c a)))) THEN
  SUBGOAL_THEN `(abv:A->real) (ring_0 k) = &0` (LABEL_TAC "ab0") THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u. u IN curve_cover_k0 (k,l) (h:A->B) v (fb:C ring,s) (dom1,pm1)
               (dom2,pm2) (curve_cover_nodes m (xs,xt)) /\
        group_pow (curve_pic0 (k,l) h) u p = group_id (curve_pic0 (k,l) h)
        ==> curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) u <=
            abv lam /\
            (!j. j < t
                 ==> abv (curve_cover_k0_coordinate (k,l) h (dom1,pm1)
                            (t,ys,ts) (group_pow (curve_pic0 (k,l) h) u p)
                            j) <
                     abv lam pow p)`
  (LABEL_TAC "tor") THENL
   [X_GEN_TAC `u:(B->bool)frag->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uk") (LABEL_TAC "up")) THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `u = group_id (curve_pic0 (k,l) (h:A->B))` THENL
       [POP_ASSUM SUBST_ALL_TAC THEN
        REWRITE_TAC[CURVE_COVER_K0_RADIUS_LE] THEN
        USE_THEN "cid" (fun th -> SIMP_TAC[th]) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE];
        POP_ASSUM(LABEL_TAC "une") THEN
        use_labels (ps @ ["uk"; "up"; "une"]) (fun ths -> REWRITE_TAC
         [MATCH_MP CURVE_COVER_K0_TORSION_RADIUS (end_itlist CONJ ths);
          REAL_LE_REFL])];
      USE_THEN "up" SUBST1_TAC THEN
      USE_THEN "cid" (fun th -> SIMP_TAC[th]) THEN
      ASM_SIMP_TAC[REAL_POW_LT]];
    ALL_TAC] THEN
  USE_THEN "ns" (fun nth -> USE_THEN "fxs" (fun fth ->
    MP_TAC(ISPECL
     [rand(rator(concl nth)); rand(rator(concl fth));
      `\(u:(B->bool)frag->bool) (a:num->C).
          !j. j < t
              ==> a j =
                  (s:A->C) (ring_div k
                    (curve_cover_k0_coordinate (k,l) (h:A->B)
                       (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts) u j) lam)`;
      `p EXP t`] HAS_SIZE_INJECTIVE_RELATION_ONTO) THEN
    REWRITE_TAC[nth; fth])) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `u:(B->bool)frag->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "uk") (LABEL_TAC "up")) THEN
      USE_THEN "tor" (fun th -> USE_THEN "uk" (fun a ->
        USE_THEN "up" (fun b -> MP_TAC(MATCH_MP th (CONJ a b))))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ru") (LABEL_TAC "su")) THEN
      use_labels (ps @ ["uk"; "ru"; "su"]) (fun ths -> MP_TAC
       (MATCH_MP CURVE_COVER_K0_POLAR_FIXED (end_itlist CONJ ths))) THEN
      DISCH_THEN(X_CHOOSE_THEN `hh:C` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "pv") ASSUME_TAC))) THEN
      EXISTS_TAC
       `\j:num. if j < t
                then (s:A->C) (ring_div k
                       (curve_cover_k0_coordinate (k,l) (h:A->B)
                          (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts) u j)
                       lam)
                else ring_0 fb` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `hh:C` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC];
    ALL_TAC] THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC
     `\j:num. if j < t
              then (s:A->C) (ring_div k
                     (curve_cover_k0_coordinate (k,l) (h:A->B)
                        (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts) x j)
                     lam)
              else ring_0 fb`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      use_labels (ps @ ["xk"; "rx"; "sm"]) (fun ths -> MP_TAC
       (MATCH_MP CURVE_COVER_K0_POLAR_FIXED (end_itlist CONJ ths))) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `hh:C` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (LABEL_TAC "pv") ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(B->bool)frag->bool`
     (CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 (LABEL_TAC "uk") (LABEL_TAC "up"))
       (LABEL_TAC "eq"))) THEN
    EXISTS_TAC `u:(B->bool)frag->bool` THEN
    USE_THEN "uk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "up" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [USE_THEN "tor" (fun th -> USE_THEN "uk" (fun a ->
        USE_THEN "up" (fun b ->
          ACCEPT_TAC(CONJUNCT1(MATCH_MP th (CONJ a b))))));
      ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "eq" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC
   [`u:(B->bool)frag->bool`; `u':(B->bool)frag->bool`; `a:num->C`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "uk") (LABEL_TAC "up"))
    (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "vk") (LABEL_TAC "vp"))
      (CONJUNCTS_THEN2 (LABEL_TAC "ea") (LABEL_TAC "eb")))) THEN
  USE_THEN "tor" (fun th -> USE_THEN "uk" (fun a -> USE_THEN "up" (fun b ->
    LABEL_TAC "ru" (CONJUNCT1(MATCH_MP th (CONJ a b)))))) THEN
  USE_THEN "tor" (fun th -> USE_THEN "vk" (fun a -> USE_THEN "vp" (fun b ->
    LABEL_TAC "rv" (CONJUNCT1(MATCH_MP th (CONJ a b)))))) THEN
  SUBGOAL_THEN
   `!j. j < t
        ==> (s:A->C) (ring_div k
              (curve_cover_k0_coordinate (k,l) (h:A->B)
                 (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts) u j) lam) =
            s (ring_div k
              (curve_cover_k0_coordinate (k,l) h (dom1,pm1) (t,ys,ts) u' j)
              lam)`
  (LABEL_TAC "rs") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ea" (MP_TAC o SPEC `j:num`) THEN
    REMOVE_THEN "eb" (MP_TAC o SPEC `j:num`) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  use_labels ["cov"; "g0"; "dat"; "lc"] (fun ths1 ->
   use_labels ["uk"; "vk"; "ru"; "rv"; "rs"] (fun ths2 ->
    LABEL_TAC "dl" (MATCH_MP CURVE_COVER_K0_RESIDUE_DIFFERENCE
     (end_itlist CONJ (ths1 @
       [ASSUME `&0 < (abv:A->real) lam`; ASSUME `(abv:A->real) lam < &1`] @
       ths2))))) THEN
  use_labels (ps @ ["uk"; "vk"]) (fun ths ->
   USE_THEN "up" (fun a -> USE_THEN "vp" (fun b -> USE_THEN "dl" (fun d ->
    ACCEPT_TAC(MATCH_MP CURVE_COVER_K0_POWER_INJECTIVE
     (end_itlist CONJ (ths @ [TRANS a (SYM b); d]))))))));;

(* ========================================================================= *)
(* 6. THE SMALL ROOT.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A class z of K0 of radius < |lam|^p is p times exactly one class w of K0  *)
(* of radius < |lam|, and radius(w) |p| = radius(z). (K0 is divisible: z =   *)
(* p w0. The radius of w0 is at most |lam|, since a larger radius is raised  *)
(* to the p-th power by p. So the residues of the coordinates of w0 over lam *)
(* are those of a class u killed by p, and w = w0 - u has radius < |lam|;    *)
(* below |lam| multiplication by p multiplies the radius by |p|. Two such    *)
(* roots differ by a class killed by p of radius < |lam|, which is 0.)       *)
(* ------------------------------------------------------------------------- *)

let CURVE_COVER_K0_SMALL_ROOT = mg_cover_div_prove
 (`!k l (h:A->B) v abv pv (fb:C ring) s w1 r1 dom1 nodes1 pm1
    w2 r2 dom2 nodes2 pm2 m adom t1 t2 q wd xs xt t ys ts p lam z.
     curve_two_component_covering (k,l) h (v,abv,pv) (fb,s)
       (w1,r1) (dom1,nodes1,pm1) (w2,r2) (dom2,nodes2,pm2) m
       (adom,t1,t2,q,wd) (xs,xt) /\
     curve_genus (subfield_generated fb (IMAGE s v),fb) I = 0 /\
     curve_cover_coordinates (k,l) h v (fb,s) (w1,r1) (dom1,nodes1,pm1) m
       (t,ys,ts) /\
     prime p /\ ~(p = 2) /\
     &0 < abv (ring_of_num k p) /\ abv (ring_of_num k p) < &1 /\
     lam IN ring_carrier k /\
     abv lam pow (p - 1) = abv (ring_of_num k p) /\
     s (ring_div k (ring_of_num k p) (ring_pow k lam (p - 1))) =
     ring_neg fb (ring_1 fb) /\
     z IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ curve_cover_k0_radius (k,l) h abv
            (dom1,pm1) (t,ys,ts) (z) < abv lam pow p
     ==> (?w. w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (w) p
            = z /\ curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (w)
            < abv lam /\
              curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (w) *
                  abv (ring_of_num k p) = curve_cover_k0_radius (k,l) h abv
                  (dom1,pm1) (t,ys,ts) (z)) /\
         (!w w'. w IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (w) p
            = z /\ curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts) (w)
            < abv lam /\
                 w' IN curve_cover_k0 (k,l) h v (fb,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt)) /\ group_pow (curve_pic0 (k,l) h) (w')
            p = z /\ curve_cover_k0_radius (k,l) h abv (dom1,pm1) (t,ys,ts)
            (w') < abv lam
                 ==> w = w')`,
  let rec use_labels ls kk =
    match ls with
      [] -> kk []
    | lb::r -> USE_THEN lb (fun th -> use_labels r (fun ths -> kk (th::ths)))
  in
  let ps = ["cov"; "g0"; "dat"; "pp"; "p2"; "a0"; "a1"; "lc"; "l1"; "l2"] in
  REPEAT GEN_TAC THEN
  INTRO_TAC "cov g0 dat pp p2 a0 a1 lc l1 l2 zk rz" THEN
  USE_THEN "cov" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP CURVE_TWO_COMPONENT_COVERING_BASE th) THEN
    (let f = CONJUNCTS(MATCH_MP CURVE_TWO_COMPONENT_COVERING_FACTS th) in
     MAP_EVERY ASSUME_TAC [el 0 f; el 1 f]) THEN
    LABEL_TAC "ksub" (MATCH_MP CURVE_COVER_K0_SUBGROUP th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `abv:A->real`; `p:num`; `lam:A`]
    ABSOLUTE_VALUE_ROOT_OF_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (curve_pic0 (k,l) (h:A->B))`
  (LABEL_TAC "ab") THENL
   [MATCH_MP_TAC ABELIAN_CURVE_PIC0 THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "ksub" (LABEL_TAC "sub" o REWRITE_RULE[SUBSET] o
    MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THENL
   [use_labels (ps @ ["zk"]) (fun ths -> MP_TAC
     (MATCH_MP CURVE_COVER_K0_DIVISIBLE (end_itlist CONJ ths))) THEN
    DISCH_THEN(X_CHOOSE_THEN `w0:(B->bool)frag->bool`
      (CONJUNCTS_THEN2 (LABEL_TAC "w0k") (LABEL_TAC "w0p"))) THEN
    SUBGOAL_THEN
     `curve_cover_k0_radius (k,l) (h:A->B) abv
        (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts) w0 <= abv (lam:A)`
    (LABEL_TAC "r0") THENL
     [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_THEN(LABEL_TAC "big") THEN
      use_labels (ps @ ["w0k"; "big"]) (fun ths -> MP_TAC
       (MATCH_MP CURVE_COVER_K0_LEVEL_LARGE (end_itlist CONJ ths))) THEN
      USE_THEN "w0p" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`p:num`; `(abv:A->real) lam`;
        `curve_cover_k0_radius (k,l) (h:A->B) abv
           (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts) w0`]
       REAL_POW_LT2) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_IMP_LE; PRIME_IMP_NZ]; ALL_TAC] THEN
      REMOVE_THEN "rz" MP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. j < t
          ==> abv (curve_cover_k0_coordinate (k,l) (h:A->B)
                     (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts)
                     (group_pow (curve_pic0 (k,l) h) w0 p) j) <
              abv (lam:A) pow p`
    (LABEL_TAC "sm") THENL
     [USE_THEN "w0p" SUBST1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `l:B ring`; `h:A->B`; `abv:A->real`;
        `dom1:(B->bool)->bool`; `pm1:(B->bool)->(C->bool)`; `t:num`;
        `ys:num->C->bool`; `ts:num->B`; `z:(B->bool)frag->bool`]
       CURVE_COVER_K0_RADIUS_BOUNDS) THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "rz" MP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    use_labels (ps @ ["w0k"; "r0"; "sm"]) (fun ths -> MP_TAC
     (MATCH_MP CURVE_COVER_K0_POLAR_TORSION (end_itlist CONJ ths))) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:(B->bool)frag->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "uk") (CONJUNCTS_THEN2 (LABEL_TAC "up")
       (CONJUNCTS_THEN2 (LABEL_TAC "ru") (LABEL_TAC "rs"))))) THEN
    use_labels ["cov"; "g0"; "dat"; "lc"] (fun ths1 ->
     use_labels ["w0k"; "uk"; "r0"; "ru"; "rs"] (fun ths2 ->
      LABEL_TAC "dl" (MATCH_MP CURVE_COVER_K0_RESIDUE_DIFFERENCE
       (end_itlist CONJ (ths1 @
         [ASSUME `&0 < (abv:A->real) lam`;
          ASSUME `(abv:A->real) lam < &1`] @ ths2))))) THEN
    SUBGOAL_THEN
     `group_div (curve_pic0 (k,l) (h:A->B)) w0 u IN
      curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt))`
    (LABEL_TAC "wk") THENL
     [MATCH_MP_TAC IN_SUBGROUP_DIV THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_pow (curve_pic0 (k,l) (h:A->B))
        (group_div (curve_pic0 (k,l) h) w0 u) p = z`
    (LABEL_TAC "wp") THENL
     [USE_THEN "sub" (fun sb -> USE_THEN "w0k" (fun a ->
        USE_THEN "uk" (fun b -> USE_THEN "ab" (fun ab -> REWRITE_TAC
         [MATCH_MP ABELIAN_GROUP_DIV_POW
           (CONJ ab (CONJ (MATCH_MP sb a) (MATCH_MP sb b)))])))) THEN
      USE_THEN "w0p" SUBST1_TAC THEN USE_THEN "up" SUBST1_TAC THEN
      REWRITE_TAC[group_div; GROUP_INV_ID] THEN
      MATCH_MP_TAC GROUP_MUL_RID THEN
      USE_THEN "sub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    EXISTS_TAC `group_div (curve_pic0 (k,l) (h:A->B)) w0 u` THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "wk" ACCEPT_TAC;
      USE_THEN "wp" ACCEPT_TAC;
      USE_THEN "dl" ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC
     `group_div (curve_pic0 (k,l) (h:A->B)) w0 u =
      group_id (curve_pic0 (k,l) h)` THENL
     [REMOVE_THEN "wp" (SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[GROUP_POW_ID] THEN
      USE_THEN "cov" (fun c -> USE_THEN "dat" (fun a -> REWRITE_TAC
       [MATCH_MP CURVE_COVER_K0_RADIUS_ID (CONJ c a)])) THEN
      REAL_ARITH_TAC;
      POP_ASSUM(LABEL_TAC "wne") THEN
      use_labels (ps @ ["wk"; "wne"; "dl"]) (fun ths -> MP_TAC(CONJUNCT1
       (MATCH_MP CURVE_COVER_K0_LEVEL_SMALL (end_itlist CONJ ths)))) THEN
      USE_THEN "wp" (fun th -> REWRITE_TAC[th]) THEN
      REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC
     [`w:(B->bool)frag->bool`; `w':(B->bool)frag->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wk") (CONJUNCTS_THEN2
      (LABEL_TAC "wp") (CONJUNCTS_THEN2 (LABEL_TAC "wr") (CONJUNCTS_THEN2
        (LABEL_TAC "vk") (CONJUNCTS_THEN2 (LABEL_TAC "vp")
          (LABEL_TAC "vr")))))) THEN
    SUBGOAL_THEN
     `group_inv (curve_pic0 (k,l) (h:A->B)) w' IN
      curve_cover_k0 (k,l) h v (fb:C ring,s) (dom1,pm1) (dom2,pm2)
        (curve_cover_nodes m (xs,xt))`
    (LABEL_TAC "ik") THENL
     [MATCH_MP_TAC IN_SUBGROUP_INV THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `curve_cover_k0_radius (k,l) (h:A->B) abv
        (dom1,pm1:(B->bool)->(C->bool)) (t,ys,ts)
        (group_div (curve_pic0 (k,l) h) w w') < abv (lam:A)`
    (LABEL_TAC "dl") THENL
     [REWRITE_TAC[group_div] THEN
      use_labels ["cov"; "g0"; "dat"; "wk"; "ik"] (fun ths ->
        MP_TAC(CONJUNCT1(MATCH_MP CURVE_COVER_K0_RADIUS_MUL
          (end_itlist CONJ ths)))) THEN
      use_labels ["cov"; "g0"; "dat"; "vk"; "vk"] (fun ths ->
        REWRITE_TAC[CONJUNCT2(MATCH_MP CURVE_COVER_K0_RADIUS_MUL
          (end_itlist CONJ ths))]) THEN
      USE_THEN "wr" MP_TAC THEN USE_THEN "vr" MP_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    use_labels (ps @ ["wk"; "vk"]) (fun ths ->
     USE_THEN "wp" (fun a -> USE_THEN "vp" (fun b -> USE_THEN "dl" (fun d ->
      ACCEPT_TAC(MATCH_MP CURVE_COVER_K0_POWER_INJECTIVE
       (end_itlist CONJ (ths @ [TRANS a (SYM b); d])))))))]);;

the_interface := mg_cover_div_saved_interface;;
type_invention_error := mg_cover_div_saved_tie;;
