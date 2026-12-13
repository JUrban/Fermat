(* ========================================================================= *)
(* Modularity lifting, the automorphic side: SHAPIRO'S LEMMA FOR A TORUS SET *)
(* AND THE LEVEL MAPS. For a torus set (xs,a,x0) of a modulus m prime to N   *)
(* (a finite transitive set with an action of GL2(Z/m) whose base point has  *)
(* the diagonal matrices as stabilizer), the class of a crossed homomorphism *)
(* f of Gamma_0(N) with values in the functions k[xs] goes to the            *)
(* homomorphism y |-> f (conj_lower m y) x0 of Gamma_0(N m^2)                *)
(* (MLSHAP_TORUS_SET_SHAPIRO). This file relates that map to the parabolic   *)
(* classes and to the level maps i_d, j_d for d prime to m, all at the level *)
(* of crossed homomorphisms.                                                 *)
(*                                                                           *)
(*   mlshr_parabolic_crossed G M act f    f g is of the form g.v - v for     *)
(*        every g of G with trace(g)^2 = 4                                   *)
(*   mlshr_parabolic_classes N H m vm rho    the classes of such crossed     *)
(*        homomorphisms in H^1(Gamma_H(N), vm), vm a module of GL2(Z/m)      *)
(*   MLSHR_TORUS_PARABOLIC_CROSSED   y |-> f (conj_lower m y) x0 vanishes on *)
(*        the elements of trace +-2 of Gamma_0(N m^2) iff f is parabolic     *)
(*   MLSHR_PARABOLIC_CLASS, MLSHR_PARABOLIC_NATURAL,                         *)
(*   MLSHR_PARABOLIC_CROSSED_POSTCOMPOSE   the class of f is parabolic iff f *)
(*        is; homomorphisms of the coefficient modules keep the parabolic    *)
(*        classes                                                            *)
(*                                                                           *)
(*   mlshr_ideg_twist (N e) m d a xs f = (g |-> D^-1 . f (conj_lower d g)),  *)
(*        D = diag(d,1) modulo m: MLSHR_IDEG_TWIST: a crossed homomorphism   *)
(*        of Gamma_0(N e) whose image is i_d of the image of f (levels N m^2 *)
(*        and (N e) m^2, d a divisor of e); MLSHR_IDEG_TWIST_NATURAL: the    *)
(*        twist commutes with the endomorphisms of the module k[xs]          *)
(*   mlshr_cor G s2 rr M act fc    the corestriction of a crossed            *)
(*        homomorphism fc of a subgroup s2 through a section rr of its right *)
(*        cosets: MLSHR_PERM_COR (it is a crossed homomorphism of G; its     *)
(*        value at x0 on the stabilizer is a transfer), MLSHR_COR_NATURAL    *)
(*   mlshr_jdeg_twist m d a xs f = (s |-> D . f (conj_upper d s)):           *)
(*        MLSHR_JDEG_COR: the image of its corestriction from                *)
(*        conj_lower d (Gamma_0(N e)) to Gamma_0(N) is j_d of the image of   *)
(*        f; MLSHR_JDEG_COR_NATURAL: it commutes with the endomorphisms      *)
(*                                                                           *)
(* The general lemmas (sections 1, 2, 6 and 8): a                            *)
(* function on a finite set with a permutation is a coboundary v o sg - v    *)
(* iff its sums over the cycles vanish (MLSHR_CYCLE_SUMS_COBOUNDARY); a      *)
(* crossed homomorphism with values in the functions on a finite transitive  *)
(* G-set has f g = g.v - v as soon as it vanishes at the base point on the   *)
(* conjugates of the powers of g that fix it (MLSHR_PERM_PRINCIPAL_AT); the  *)
(* corestriction in the form of Shapiro's lemma; and                         *)
(*   MLSHR_ORBIT_SUM_TRANSFER   for a crossed homomorphism fc of a group G   *)
(*        with values in the functions on a finite transitive G-set, the sum *)
(*        of fc(g) over the set is the transfer, from the stabilizer of x0   *)
(*        to G, of s |-> fc(s)(x0) (MLSHR_ORBIT_SUM_TRANSFER_POINTWISE: the  *)
(*        same for a function with the pointwise rule).                      *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 33 theorems of this file are kept.  *)

(* The files that this file needs, in the order of a fresh load: the file of *)
(* Shapiro's lemma for sets with an action of GL2(Z/m) is read as in a fresh *)
(* load of its own, the others under the numeral priorities of theirs.       *)
let ml_aut_shapiro_recipes_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ml_aut_shapiro_prod.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/gammahfg.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_coeff.ml";;
type_invention_error := false;;
needs "FLT/cohparabolic.ml";;
type_invention_error := false;;
needs "FLT/cohcarrier_base.ml";;
needs "FLT/cohcarrier_matrices.ml";;
type_invention_error := true;;

let ml_aut_shapiro_recipes_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ========================================================================= *)
(* 1. A function w on a finite set with an injective map sg of the set into  *)
(* itself is of the form v o sg - v as soon as its sums over the cycles of   *)
(* sg vanish (and only then).                                                *)
(* ========================================================================= *)

let MLSHR_CYCLE_SUMS_COBOUNDARY = prove
 (`!(k:A ring) (xs:P->bool) (sg:P->P) (w:P->A).
        FINITE xs /\ (!x. x IN xs ==> sg x IN xs) /\
        (!x y. x IN xs /\ y IN xs /\ sg x = sg y ==> x = y) /\
        (!x. x IN xs ==> w x IN ring_carrier k) /\
        (!x n. x IN xs /\ ITER n sg x = x
               ==> ring_sum k {i | i < n} (\i. w (ITER i sg x)) = ring_0 k)
        ==> ?v. (!x. x IN xs ==> v x IN ring_carrier k) /\
                !x. x IN xs ==> w x = ring_sub k (v (sg x)) (v x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "st")
   (CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "wc")
     (LABEL_TAC "cyc"))))) THEN
  SUBGOAL_THEN `!n (x:P). x IN xs ==> ITER n sg x IN xs` (LABEL_TAC "it")
  THENL [INDUCT_TAC THEN ASM_SIMP_TAC[ITER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (x:P) y. x IN xs /\ y IN xs /\ ITER n sg x = ITER n sg y ==> x = y`
  (LABEL_TAC "iti") THENL
   [INDUCT_TAC THEN REWRITE_TAC[ITER] THENL [SIMP_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The partial sums along an orbit: one step, and additivity.              *)
  SUBGOAL_THEN
   `!(y:P) n. y IN xs
        ==> ring_sum k {i | i < SUC n} (\i. (w:P->A) (ITER i sg y)) =
            ring_add k (ring_sum k {i | i < n} (\i. w (ITER i sg y)))
                       (w (ITER n sg y))`
  (LABEL_TAC "s1") THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d (y:P) p. y IN xs
        ==> ring_sum k {i | i < d + p} (\i. (w:P->A) (ITER i sg y)) =
            ring_add k (ring_sum k {i | i < p} (\i. w (ITER i sg y)))
              (ring_sum k {i | i < d} (\i. w (ITER i sg (ITER p sg y))))`
  (LABEL_TAC "s2") THENL
   [INDUCT_TAC THEN REPEAT STRIP_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT] THEN
      SIMP_TAC[RING_ADD_RZERO; RING_SUM];
      REWRITE_TAC[ADD_CLAUSES] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[ITER_ADD] THEN
      MATCH_MP_TAC(RING_RULE
       `!a b c:A. a IN ring_carrier k /\ b IN ring_carrier k /\
                  c IN ring_carrier k
                  ==> ring_add k (ring_add k a b) c =
                      ring_add k a (ring_add k b c)`) THEN
      ASM_SIMP_TAC[RING_SUM]];
    ALL_TAC] THEN
  (* Every point comes back: the iterates of x cannot all differ.            *)
  SUBGOAL_THEN `!x:P. x IN xs ==> ?d. ~(d = 0) /\ ITER d sg x = x`
  (LABEL_TAC "ord") THENL
   [X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!i d. ITER (i + d) sg (x:P) = ITER i sg x ==> ITER d sg x = x`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ITER_ADD] THEN DISCH_TAC THEN
      USE_THEN "iti" MATCH_MP_TAC THEN EXISTS_TAC `i:num` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(!i j. ITER i sg (x:P) = ITER j sg x ==> i = j)` MP_TAC
    THENL
     [DISCH_TAC THEN
      MP_TAC(BETA_RULE(ISPEC `\i. ITER i sg (x:P)` INFINITE_IMAGE_INJ)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o C MATCH_MP num_INFINITE) THEN
      REWRITE_TAC[INFINITE] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)) THEN
    DISJ_CASES_TAC(ARITH_RULE `i:num <= j \/ j <= i`) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    EXISTS_TAC `d:num` THEN
    (CONJ_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ARITH_TAC;
       FIRST_X_ASSUM MATCH_MP_TAC]) THENL
     [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The relation "y reaches x" is symmetric on xs.                          *)
  SUBGOAL_THEN
   `!(y:P) d. ITER d sg y = y ==> !c. ITER (c * d) sg y = y`
  (LABEL_TAC "mult") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[MULT_CLAUSES; ITER; GSYM ITER_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:P) y j. x IN xs /\ y IN xs /\ ITER j sg y = x
                ==> ?j'. ITER j' sg x = y`
  (LABEL_TAC "sym") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ord" (fun th ->
      X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC
       (MATCH_MP th (ASSUME `(y:P) IN xs`))) THEN
    MP_TAC(SPEC `d:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:num` SUBST_ALL_TAC) THEN
    UNDISCH_THEN `ITER j sg (y:P) = x` (SUBST_ALL_TAC o SYM) THEN
    EXISTS_TAC `j * e:num` THEN REWRITE_TAC[ITER_ADD] THEN
    SUBGOAL_THEN `j * e + j = j * SUC e` SUBST1_TAC THENL
     [REWRITE_TAC[MULT_CLAUSES] THEN MATCH_ACCEPT_TAC ADD_SYM; ALL_TAC] THEN
    USE_THEN "mult" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `ITER (SUC e) sg (y:P) = y`)]);
    ALL_TAC] THEN
  (* A base point bp x in the orbit of x, the same for x and sg x, and the   *)
  (* number jx x of steps from it to x.                                      *)
  ABBREV_TAC `bp = \x:P. @y. y IN xs /\ ?j. ITER j sg y = x` THEN
  SUBGOAL_THEN
   `!x:P. x IN xs ==> (bp x:P) IN xs /\ ?j. ITER j sg (bp x) = x`
  (LABEL_TAC "bp") THENL
   [X_GEN_TAC `x:P` THEN DISCH_TAC THEN EXPAND_TAC "bp" THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:P` THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN REWRITE_TAC[ITER];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:P. x IN xs ==> (bp ((sg:P->P) x):P) = bp x`
  (LABEL_TAC "bps") THENL
   [X_GEN_TAC `x:P` THEN DISCH_TAC THEN EXPAND_TAC "bp" THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)`) THEN
    DISCH_TAC THEN EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THENL
     [USE_THEN "sym" (MP_TAC o SPECL [`(sg:P->P) x`; `y:P`; `j:num`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `j1:num`) THEN
      USE_THEN "sym" (MP_TAC o SPECL [`y:P`; `x:P`; `SUC j1`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ITER_ALT]; DISCH_THEN ACCEPT_TAC];
      EXISTS_TAC `SUC j` THEN ASM_REWRITE_TAC[ITER]];
    ALL_TAC] THEN
  ABBREV_TAC `jx = \x:P. @j. ITER j sg ((bp:P->P) x) = x` THEN
  SUBGOAL_THEN `!x:P. x IN xs ==> ITER (jx x) sg ((bp:P->P) x) = x`
  (LABEL_TAC "jx") THENL
   [X_GEN_TAC `x:P` THEN DISCH_TAC THEN EXPAND_TAC "jx" THEN
    CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* Two numbers of steps to the same point give the same partial sum.       *)
  SUBGOAL_THEN
   `!(y:P) p d. y IN xs /\ ITER (d + p) sg y = ITER p sg y
        ==> ring_sum k {i | i < d + p} (\i. (w:P->A) (ITER i sg y)) =
            ring_sum k {i | i < p} (\i. w (ITER i sg y))`
  (LABEL_TAC "wd") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sum k {i | i < d} (\i. (w:P->A) (ITER i sg (ITER p sg (y:P)))) =
      ring_0 k`
    SUBST1_TAC THENL
     [USE_THEN "cyc" MATCH_MP_TAC THEN ASM_SIMP_TAC[ITER_ADD];
      SIMP_TAC[RING_ADD_RZERO; RING_SUM]];
    ALL_TAC] THEN
  (* The function v: the partial sum from the base point.                    *)
  EXISTS_TAC
   `\x:P. ring_sum k {i | i < (jx:P->num) x}
                     (\i. (w:P->A) (ITER i sg ((bp:P->P) x)))` THEN
  REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(sg:P->P) x IN xs` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "jx" (fun th ->
    MP_TAC(MATCH_MP th (ASSUME `(sg:P->P) x IN xs`))) THEN
  USE_THEN "jx" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:P) IN xs`))) THEN
  USE_THEN "bp" (fun th ->
    ASSUME_TAC(CONJUNCT1(MATCH_MP th (ASSUME `(x:P) IN xs`)))) THEN
  USE_THEN "bps" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(x:P) IN xs`)]) THEN
  ABBREV_TAC `y:P = bp (x:P)` THEN
  ABBREV_TAC `p = (jx:P->num) x` THEN
  ABBREV_TAC `q = (jx:P->num) ((sg:P->P) x)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sum k {i | i < q} (\i. (w:P->A) (ITER i sg (y:P))) =
    ring_sum k {i | i < SUC p} (\i. w (ITER i sg y))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ITER q sg (y:P) = ITER (SUC p) sg y` MP_TAC THENL
     [ASM_REWRITE_TAC[ITER]; ALL_TAC] THEN
    DISJ_CASES_TAC(ARITH_RULE `SUC p <= q \/ q <= SUC p`) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST1_TAC o
      GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    ONCE_REWRITE_TAC[ADD_SYM] THENL
     [DISCH_TAC THEN USE_THEN "wd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ASSUME_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      USE_THEN "wd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(RING_RULE
   `!a b:A. a IN ring_carrier k /\ b IN ring_carrier k
            ==> b = ring_sub k (ring_add k a b) a`) THEN
  ASM_SIMP_TAC[RING_SUM]);;

(* ========================================================================= *)
(* 2. Crossed homomorphisms with values in the functions on a G-set xs,      *)
(* along the powers of one element g (G acts on xs by a and on the functions *)
(* by act gg f = (y |-> f(a gg^-1 y)), as in the general lemmas of           *)
(* FLT/ml_aut_shapiro.ml). The value at g^n is the sum of the                *)
(* translates of the value at g; the value at t^-1 u t at the point x0 is    *)
(* the value at u at the point t x0 when u fixes t x0; and on a finite       *)
(* transitive G-set f g is of the form g.v - v as soon as f vanishes at x0   *)
(* on the conjugates of the powers of g that fix x0.                         *)
(* ========================================================================= *)

(* The inverse of g^n acts as the n-th iterate of the action of g^-1.        *)
let MLSHR_ACTION_POW_ITER = prove
 (`!(G:K group) (xs:Y->bool) (a:K->Y->Y) g n x.
        group_action G xs a /\ g IN group_carrier G /\ x IN xs
        ==> a (group_inv G (group_pow G g n)) x =
            ITER n (a (group_inv G g)) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`x:Y`,`x:Y`) THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN X_GEN_TAC `x:Y` THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[group_pow; ITER; GROUP_INV_ID];
    REWRITE_TAC[group_pow; ITER_ALT] THEN
    ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_POW; GROUP_INV]]);;

(* The facts of a crossed homomorphism with values in the functions on xs,   *)
(* unfolded: its values, and the cocycle rule at a point.                    *)
let MLSHR_PERM_CROSSED = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y)
    (act:K->(Y->A)->(Y->A)) f.
        group_action G xs a /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act
        ==> group_module k G (product_module xs (\y:Y. ring_module k)) act /\
            (!s. s IN group_carrier G ==> f s IN EXTENSIONAL xs) /\
            (!s y. s IN group_carrier G /\ y IN xs
                   ==> f s y IN ring_carrier k) /\
            (!s t y. s IN group_carrier G /\ t IN group_carrier G /\ y IN xs
                     ==> f (group_mul G s t) y =
                         ring_add k (f s y) (f t (a (group_inv G s) y))) /\
            (!y. y IN xs ==> f (group_id G) y = ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                 `act:K->(Y->A)->(Y->A)`] MLSHAP_PERM_GROUP_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`;
    `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
    `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`] CROSSED_HOMOMORPHISM_ID) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC
   `(f:K->Y->A) IN
    crossed_homomorphisms G (product_module xs (\y:Y. ring_module k)) act` THEN
  ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; product_module;
    PRODUCT_GROUP; ring_module; RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[GEN_REWRITE_RULE LAND_CONV [IN] (SPEC_ALL IN_EXTENSIONAL)] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[IN_EXTENSIONAL];
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[RESTRICTION]]);;

(* The value at g^n is the sum of the translates of the value at g.          *)
let MLSHR_CROSSED_POW_EVAL = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y)
    (act:K->(Y->A)->(Y->A)) f g n x.
        group_action G xs a /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act /\
        g IN group_carrier G /\ x IN xs
        ==> f (group_pow G g n) x =
            ring_sum k {i | i < n}
                     (\i. f g (ITER i (a (group_inv G g)) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                 `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`] MLSHR_PERM_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "coc")
     (LABEL_TAC "one"))))) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[group_pow; CONJUNCT1 RING_SUM_CLAUSES_NUMSEG_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (g:K) (SUC n) = group_mul G (group_pow G g n) g`
  SUBST1_TAC THENL
   [REWRITE_TAC[ADD1] THEN ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `g:K`; `n:num`;
                 `x:Y`] MLSHR_ACTION_POW_ITER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `ITER n ((a:K->Y->Y) (group_inv G g)) x IN xs` ASSUME_TAC
  THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `group_action G (xs:Y->bool) (a:K->Y->Y)` THEN
    REWRITE_TAC[group_action] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_POW];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_POW; CONJUNCT2 RING_SUM_CLAUSES_NUMSEG_LT]);;

(* The value at t^-1 u t at x0 is the value at u at t x0, when u fixes that  *)
(* point.                                                                    *)
let MLSHR_CROSSED_CONJ_EVAL = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y)
    (act:K->(Y->A)->(Y->A)) f x0 t u.
        group_action G xs a /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act /\
        x0 IN xs /\ t IN group_carrier G /\ u IN group_carrier G /\
        a u (a t x0) = a t x0
        ==> a (group_mul G (group_inv G t) (group_mul G u t)) x0 = x0 /\
            f (group_mul G (group_inv G t) (group_mul G u t)) x0 =
            f u (a t x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                 `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`] MLSHR_PERM_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "coc")
     (LABEL_TAC "one"))))) THEN
  MP_TAC(ASSUME `group_action G (xs:Y->bool) (a:K->Y->Y)`) THEN
  GEN_REWRITE_TAC LAND_CONV [group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clo") (CONJUNCTS_THEN2
   (LABEL_TAC "aid") (LABEL_TAC "amul"))) THEN
  ABBREV_TAC `x:Y = (a:K->Y->Y) t x0` THEN
  SUBGOAL_THEN `(x:Y) IN xs` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:K->Y->Y) (group_inv G t) x = x0` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
    EXISTS_TAC `xs:Y->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:K->Y->Y) (group_inv G u) x = x` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [SYM(ASSUME `(a:K->Y->Y) u x = x`)] THEN
    MATCH_MP_TAC GROUP_ACTION_LINV THEN
    EXISTS_TAC `xs:Y->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add k ((f:K->Y->A) (group_inv G t) x0) (f t (x:Y)) = ring_0 k`
  ASSUME_TAC THENL
   [USE_THEN "coc" (MP_TAC o SPECL [`group_inv G (t:K)`; `t:K`; `x0:Y`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G t) (t:K) = group_id G /\
      group_inv G (group_inv G t) = t`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_INV_INV]; ALL_TAC] THEN
    USE_THEN "one" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(x0:Y) IN xs`)]) THEN
    REWRITE_TAC[ASSUME `(a:K->Y->Y) t x0 = x`] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV; GROUP_MUL; GROUP_INV_INV] THEN
  MATCH_MP_TAC(RING_RULE
   `!a b c:A. a IN ring_carrier k /\ b IN ring_carrier k /\
              c IN ring_carrier k /\ ring_add k a c = ring_0 k
              ==> ring_add k a (ring_add k b c) = b`) THEN
  ASM_SIMP_TAC[GROUP_INV]);;

(* THE CRITERION. On a finite transitive G-set: if f vanishes at x0 on the   *)
(* conjugates t^-1 g^n t that fix x0, then f g is of the form g.v - v. (The  *)
(* sums of f g over the orbits of g are the values f(g^n) x at the points    *)
(* fixed by g^n, which are values at x0 of such conjugates.)                 *)
let MLSHR_PERM_PRINCIPAL_AT = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) f g.
        FINITE xs /\ group_action G xs a /\ x0 IN xs /\
        (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        f IN crossed_homomorphisms G (product_module xs (\y:Y. ring_module k))
                                   act /\
        g IN group_carrier G /\
        (!n t. t IN group_carrier G /\
               a (group_mul G (group_inv G t)
                    (group_mul G (group_pow G g n) t)) x0 = x0
               ==> f (group_mul G (group_inv G t)
                        (group_mul G (group_pow G g n) t)) x0 = ring_0 k)
        ==> ?v. v IN group_carrier(FST(product_module xs
                                         (\y:Y. ring_module k))) /\
                f g = group_div (FST(product_module xs (\y:Y. ring_module k)))
                                (act g v) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tr")
    (CONJUNCTS_THEN2 (LABEL_TAC "actf") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "van")))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                 `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`] MLSHR_PERM_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ext")
   (CONJUNCTS_THEN2 (LABEL_TAC "val") (CONJUNCTS_THEN2 (LABEL_TAC "coc")
     (LABEL_TAC "one"))))) THEN
  MP_TAC(ASSUME `group_action G (xs:Y->bool) (a:K->Y->Y)`) THEN
  GEN_REWRITE_TAC LAND_CONV [group_action] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clo") (CONJUNCTS_THEN2
   (LABEL_TAC "aid") (LABEL_TAC "amul"))) THEN
  ABBREV_TAC `sg = (a:K->Y->Y) (group_inv G g)` THEN
  SUBGOAL_THEN `!z:Y. z IN xs ==> (sg:Y->Y) z IN xs` (LABEL_TAC "sgin") THENL
   [EXPAND_TAC "sg" THEN ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:Y. z IN xs ==> (a:K->Y->Y) g (sg z) = z`
  (LABEL_TAC "rinv") THENL
   [EXPAND_TAC "sg" THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GROUP_ACTION_RINV THEN EXISTS_TAC `xs:Y->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `xs:Y->bool`; `sg:Y->Y`; `(f:K->Y->A) g`]
    MLSHR_CYCLE_SUMS_COBOUNDARY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:Y`; `y:Y`] THEN STRIP_TAC THEN
      TRANS_TAC EQ_TRANS `(a:K->Y->Y) g (sg (x:Y))` THEN CONJ_TAC THENL
       [USE_THEN "rinv" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `(x:Y) IN xs`)]);
        ASM_REWRITE_TAC[] THEN
        USE_THEN "rinv" (fun th ->
          REWRITE_TAC[MATCH_MP th (ASSUME `(y:Y) IN xs`)])];
      ASM_SIMP_TAC[];
      ALL_TAC];
    ALL_TAC] THENL
   [MAP_EVERY X_GEN_TAC [`x:Y`; `n:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`; `g:K`; `n:num`;
                   `x:Y`] MLSHR_CROSSED_POW_EVAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "tr" (fun th ->
      X_CHOOSE_THEN `t:K` STRIP_ASSUME_TAC
       (MATCH_MP th (ASSUME `(x:Y) IN xs`))) THEN
    SUBGOAL_THEN `(a:K->Y->Y) (group_pow G g n) x = x` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `g:K`; `n:num`;
                     `x:Y`] MLSHR_ACTION_POW_ITER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [SYM(ASSUME
         `(a:K->Y->Y) (group_inv G (group_pow G g n)) x = x`)] THEN
      MATCH_MP_TAC GROUP_ACTION_RINV THEN EXISTS_TAC `xs:Y->bool` THEN
      ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `act:K->(Y->A)->(Y->A)`; `f:K->Y->A`; `x0:Y`; `t:K`;
                   `group_pow G (g:K) n`] MLSHR_CROSSED_CONJ_EVAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    USE_THEN "van" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v0:Y->A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION xs (v0:Y->A)` THEN
  USE_THEN "actf" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(g:K) IN group_carrier G`)]) THEN
  REWRITE_TAC[group_div; product_module; PRODUCT_GROUP; ring_module;
              RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `xs:Y->bool` THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:Y` THEN DISCH_TAC THEN
  USE_THEN "sgin" (fun th ->
    ASSUME_TAC(MATCH_MP th (ASSUME `(x:Y) IN xs`))) THEN
  ASM_SIMP_TAC[RESTRICTION; ring_sub]);;

(* ========================================================================= *)
(* 3. THE PARABOLIC CLASSES WITH COEFFICIENTS. A crossed homomorphism f of a *)
(* group G of integer matrices with values in a G-module is parabolic when   *)
(* its value at every g with trace(g)^2 = 4 is of the form g.v - v: it is    *)
(* principal on the cyclic group of every such element, so on every          *)
(* parabolic subgroup (for the trivial module it vanishes there: the         *)
(* parabolic homomorphisms period_parabolic_homs). The parabolic classes of  *)
(* H^1(Gamma_H(N), vm), vm a module of GL2(Z/m), are the classes of the      *)
(* parabolic crossed homomorphisms; every crossed homomorphism of such a     *)
(* class is parabolic, and a homomorphism of GL2(Z/m)-modules maps parabolic *)
(* classes to parabolic classes.                                             *)
(* ========================================================================= *)

let mlshr_parabolic_crossed = new_definition
 `mlshr_parabolic_crossed (G:(int^2^2)group) (M:B group#(A->B->B))
                          (act:int^2^2->B->B) (f:int^2^2->B) <=>
        !g. g IN group_carrier G /\
            ring_matrix_trace integer_ring g pow 2 = &4
            ==> ?v. v IN group_carrier(FST M) /\
                    f g = group_div (FST M) (act g v) v`;;

(* A homomorphism of G-modules maps parabolic crossed homomorphisms to       *)
(* parabolic ones: f g = g.v - v gives u(f g) = g.u(v) - u(v).               *)
let MLSHR_PARABOLIC_CROSSED_POSTCOMPOSE = prove
 (`!r (G:(int^2^2)group) (M:B group#(A->B->B)) (N:C group#(A->C->C))
    (act:int^2^2->B->B) (act':int^2^2->C->C) (u:B->C) f.
        group_module r G M act /\
        group_module_homomorphism r G (M,N) (act,act') u /\
        mlshr_parabolic_crossed G M act f
        ==> mlshr_parabolic_crossed G N act'
              (RESTRICTION (group_carrier G) (\s. u (f s)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mlshr_parabolic_crossed] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "pf"))) THEN
  X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
  REMOVE_THEN "pf" (MP_TAC o SPEC `g:int^2^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(u:B->C) v` THEN
  SUBGOAL_THEN
   `(act:int^2^2->B->B) g v IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(el 1 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES th) in
    ASM_SIMP_TAC[RESTRICTION; el 0 cs; el 4 cs; el 6 cs]));;

(* ========================================================================= *)
(* 4. SHAPIRO'S MAP AND THE PARABOLIC CLASSES. For a torus set (xs,a,x0) of  *)
(* a modulus m prime to N, the map of MLSHAP_TORUS_SET_SHAPIRO (the class of *)
(* a crossed homomorphism f goes to y |-> f (conj_lower m y) x0 on           *)
(* Gamma_0(N m^2)) matches the parabolic classes of H^1(Gamma_0(N), k[xs])   *)
(* with the parabolic homomorphisms period_parabolic_homs of Gamma_0(N m^2). *)
(* One direction: a value g.v - v vanishes at a point fixed by g. The other: *)
(* the criterion of section 2, since a conjugate of a power of an element of *)
(* trace +-2 has trace +-2, and those that fix x0 are the conj_lower m y.    *)
(* ========================================================================= *)

(* cohcarrier_conj_lower does not change the trace.                          *)
let MLSHR_TRACE_CONJ_LOWER = prove
 (`!d (y:int^2^2).
        ring_matrix_trace integer_ring (cohcarrier_conj_lower d y) =
        ring_matrix_trace integer_ring y`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; COHCARRIER_CONJ_LOWER_MAT2] THEN
  SIMP_TAC[RING_MATRIX_TRACE_MAT2; INTEGER_RING; IN_UNIV]);;

let mlshr_torus_tm =
 `!N m (xs:P->bool) a x0 (k:A ring) f.
     ~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\ mgs_torus_set m xs a x0 /\
     f IN crossed_homomorphisms grp
           (vm:(P->A)group#(A->(P->A)->(P->A))) ind
     ==> (period_parabolic_hom g3 (FST(ring_module k))
            (RESTRICTION g3 (\y. f (cohcarrier_conj_lower m y) x0)) <=>
          mlshr_parabolic_crossed grp vm ind f)`;;

let mlshr_torus_ins =
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))` in
  let gam_t = mk_comb(`cohcarrier_gamma_h N`,topn_t) in
  let grp_t = mk_comb(
    `subgroup_generated (special_linear_group integer_ring):
     (int^2^2->bool)->(int^2^2)group`,gam_t) in
  vsubst
   [grp_t,`grp:(int^2^2)group`;
    gam_t,`gam:int^2^2->bool`;
    `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`,
    `vm:(P->A)group#(A->(P->A)->(P->A))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)
     :int^2^2->(P->A)->(P->A)`,`ind:int^2^2->(P->A)->(P->A)`;
    `cohcarrier_gamma_h (N * m EXP 2)
       (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))`,
    `g3:int^2^2->bool`;
    `cohcarrier_gamma_h ((N * m) * m)
       (cohcarrier_pre_h (N * m) m
         (group_carrier(unit_group(integer_mod_ring (N * m)))))`,
    `g3':int^2^2->bool`;
    `\(gg:int^2^2) (x:P).
        (a:int^2^2->P->P)
          (ring_matrix_map (ring_of_int (integer_mod_ring m)) gg) x`,
    `act:int^2^2->P->P`];;

let MLSHR_TORUS_PARABOLIC_CROSSED = prove
 ((let vs,bod = strip_forall mlshr_torus_tm in
   list_mk_forall(vs,mlshr_torus_ins bod)),
  let ins = mlshr_torus_ins in
  let topn_t = `group_carrier(unit_group(integer_mod_ring N))`
  and grp_t = ins `grp:(int^2^2)group`
  and act_t = ins `act:int^2^2->P->P`
  and ind_t = ins `ind:int^2^2->(P->A)->(P->A)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sltr") (CONJUNCTS_THEN2 (LABEL_TAC "stab")
     (K ALL_TAC))))) THEN
  SUBGOAL_THEN `FINITE (xs:P->bool)` ASSUME_TAC THENL
   [UNDISCH_TAC `mgs_torus_set m (xs:P->bool) a x0` THEN
    SIMP_TAC[mgs_torus_set];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; topn_t; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                 `k:A ring`] MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "actf")
   (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`N:num`; topn_t; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
                 `x0:P`; `k:A ring`; `1`] MLSHP_GSET_HECKE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ; COPRIME_1]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr" o REWRITE_RULE[IN_INTER] o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN
   (ins `(!t:int^2^2. t IN group_carrier grp ==> t IN gam) /\
         (!t:int^2^2. t IN gam ==> t IN group_carrier grp) /\
         (!t:int^2^2. t IN group_carrier grp
              ==> t IN group_carrier(special_linear_group integer_ring))`)
  (CONJUNCTS_THEN2 (LABEL_TAC "car1") (CONJUNCTS_THEN2 (LABEL_TAC "car2")
     (LABEL_TAC "gsl"))) THENL
   [SUBGOAL_THEN (ins `(gam:int^2^2->bool) subgroup_of
                       special_linear_group integer_ring`)
    ASSUME_TAC THENL
     [MATCH_MP_TAC COHCARRIER_GAMMA_H_SUBGROUP THEN
      REWRITE_TAC[CARRIER_SUBGROUP_OF];
      ALL_TAC] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(N * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `N * m EXP 2 = (N * m) * m /\
    group_carrier(unit_group(integer_mod_ring ((N * m) * m))) =
    cohcarrier_pre_h (N * m) m
      (group_carrier(unit_group(integer_mod_ring (N * m))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MLSHAP_PRE_H_TOP] THEN REWRITE_TAC[EXP_2; MULT_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `IMAGE (cohcarrier_conj_lower m) g3' =
         {t | t IN gam /\
              (a:int^2^2->P->P)
                (ring_matrix_map (ring_of_int (integer_mod_ring m)) t) x0 =
              x0}`)
  (LABEL_TAC "img") THENL
   [USE_THEN "stab" SUBST1_TAC THEN
    MATCH_MP_TAC COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[period_parabolic_hom; mlshr_parabolic_crossed] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "hyp") THENL
   [X_GEN_TAC `g:int^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; grp_t; `xs:P->bool`; act_t; `x0:P`; ind_t;
                   `f:int^2^2->P->A`; `g:int^2^2`]
      MLSHR_PERM_PRINCIPAL_AT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `y:P` THEN DISCH_TAC THEN
      USE_THEN "tr" (fun th ->
        X_CHOOSE_THEN `s:int^2^2` STRIP_ASSUME_TAC
         (MATCH_MP th (ASSUME `(y:P) IN xs`))) THEN
      EXISTS_TAC `s:int^2^2` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "car2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `t:int^2^2`] THEN
    ABBREV_TAC
     (ins `h = group_mul grp (group_inv grp t)
                 (group_mul grp (group_pow grp (g:int^2^2) n) t)`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (ins `(h:int^2^2) IN group_carrier grp`) ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_POW];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_trace integer_ring (h:int^2^2) pow 2 = &4`
    ASSUME_TAC THENL
     [EXPAND_TAC "h" THEN
      REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                  GROUP_POW_SUBGROUP_GENERATED] THEN
      USE_THEN "gsl" (fun th ->
        ASSUME_TAC(MATCH_MP th
          (ASSUME (ins `(t:int^2^2) IN group_carrier grp`))) THEN
        ASSUME_TAC(MATCH_MP th
          (ASSUME (ins `(g:int^2^2) IN group_carrier grp`)))) THEN
      ASM_SIMP_TAC[RING_MATRIX_TRACE_SL2_CONJUGATE;
                   RING_MATRIX_TRACE_SL2_POW_PARABOLIC];
      ALL_TAC] THEN
    SUBGOAL_THEN (ins `(h:int^2^2) IN gam`) ASSUME_TAC THENL
     [USE_THEN "car1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "img" (fun th ->
      MP_TAC(SPEC `h:int^2^2` (GEN_REWRITE_RULE I [EXTENSION] th))) THEN
    ASM_REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
     (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    REMOVE_THEN "hyp" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MLSHR_TRACE_CONJ_LOWER]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[RESTRICTION; ring_module; RING_ADDITIVE_GROUP]];
    X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ABBREV_TAC `h = cohcarrier_conj_lower m y` THEN
    SUBGOAL_THEN
     (ins `(h:int^2^2) IN gam /\
           (a:int^2^2->P->P)
             (ring_matrix_map (ring_of_int (integer_mod_ring m)) h) x0 = x0`)
    STRIP_ASSUME_TAC THENL
     [REMOVE_THEN "img" (fun th ->
        MP_TAC(SPEC `h:int^2^2` (GEN_REWRITE_RULE I [EXTENSION] th))) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "h" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN (ins `(h:int^2^2) IN group_carrier grp`) ASSUME_TAC THENL
     [USE_THEN "car2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REMOVE_THEN "hyp" (MP_TAC o SPEC `h:int^2^2`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "h" THEN
      REWRITE_TAC[MLSHR_TRACE_CONJ_LOWER] THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:P->A` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL
     [`k:A ring`; grp_t; `xs:P->bool`; act_t; `x0:P`; ind_t;
      ins `RESTRICTION (group_carrier grp)
            (\g:int^2^2.
                group_mul (FST(vm:(P->A)group#(A->(P->A)->(P->A))))
                          (ind g (v:P->A)) (group_inv (FST vm) v))`;
      `h:int^2^2`] MLSHAP_PERM_PRINCIPAL_EVAL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
      EXISTS_TAC `v:P->A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RESTRICTION; group_div; ring_module; RING_ADDITIVE_GROUP]]);;

(* ========================================================================= *)
(* 5. THE LEVEL MAP i_d IN SHAPIRO FORM. Levels N and N e, d a divisor of e, *)
(* m prime to N e, (xs,a,x0) a torus set of the modulus m. If f is a crossed *)
(* homomorphism of Gamma_0(N) into k[xs], then                               *)
(*    mlshr_ideg_twist (N e) m d a xs f = (g |-> D^-1 . f (conj_lower d g))  *)
(* with D = diag(d,1) modulo m is a crossed homomorphism of Gamma_0(N e)     *)
(* (modulo m, conj_lower d g is D g D^-1), and the map of Shapiro's lemma    *)
(* takes it to i_d of the image of f (D fixes x0). The construction commutes *)
(* with every endomorphism of the module k[xs] of GL2(Z/m).                  *)
(* ========================================================================= *)

(* The level relation at the full unit groups for a divisor d of e (the      *)
(* statement of MLRCOMB_LEVEL_LE_TOP_DIVIDES of the file                     *)
(* FLT/ml_aut_raisecomb.ml, which this file does not load; from              *)
(* AUXLEVEL_LEVEL_LE_TOP).                                                   *)
let MLSHR_LEVEL_LE_TOP = prove
 (`!N e d. ~(N = 0) /\ d divides e
           ==> cohcarrier_level_le N (N * e)
                 (group_carrier(unit_group(integer_mod_ring N)))
                 (group_carrier(unit_group(integer_mod_ring (N * e)))) d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `e:num`; `1`] AUXLEVEL_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[cohcarrier_level_le] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[DIV_MULT]);;

(* Modulo m, diag(d,1) g = (conj_lower d g) diag(d,1).                       *)
let MLSHR_RED_CONJ_LOWER = prove
 (`!m d (g:int^2^2).
        ~(d = 0) /\ g IN congruence_subgroup_0 d
        ==> group_mul (general_linear_group (integer_mod_ring m))
              (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d))
              (ring_matrix_map (ring_of_int (integer_mod_ring m)) g) =
            group_mul (general_linear_group (integer_mod_ring m))
              (ring_matrix_map (ring_of_int (integer_mod_ring m))
                (cohcarrier_conj_lower d g))
              (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&d:int) divides (g:int^2^2)$2$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 d` THEN
    SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `d:num`; `cohcarrier_conj_lower d g`]
    MLSHP_RED_CONJ_UPPER) THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_UPPER_CONJ_LOWER] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[cohcarrier_gamma0_upper; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_IN_SL2] THEN
  REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
  SPEC_TAC(`(g:int^2^2)$1$2`,`b:int`) THEN CONV_TAC INTEGER_RULE);;

let mlshr_ideg_twist = new_definition
 `mlshr_ideg_twist N m d (a:int^2^2->P->P) (xs:P->bool) (f:int^2^2->P->A) =
        RESTRICTION
         (cohcarrier_gamma_h N (group_carrier(unit_group(integer_mod_ring N))))
         (\g. mgs_fun_act m a xs
               (group_inv (general_linear_group (integer_mod_ring m))
                 (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d)))
               (f (cohcarrier_conj_lower d g)))`;;

(* The setting of this section, and the facts that its proofs share.         *)
let mlshr_ideg_hyps =
 `~(N = 0) /\ ~(e = 0) /\ ~(m = 0) /\ d divides e /\ coprime(m,N * e) /\
  mgs_torus_set m (xs:P->bool) a x0`;;

let mlshr_ideg_ins =
  let gam_t n = rand(concl(BETA_CONV(mk_comb(
    `\n. cohcarrier_gamma_h n (group_carrier(unit_group(integer_mod_ring n)))`,
    n)))) in
  let grp_t n = mk_comb(
    `subgroup_generated (special_linear_group integer_ring):
     (int^2^2->bool)->(int^2^2)group`,gam_t n) in
  vsubst
   [grp_t `N:num`,`grp1:(int^2^2)group`;
    grp_t `N * e:num`,`grp2:(int^2^2)group`;
    gam_t `N:num`,`gam1:int^2^2->bool`;
    gam_t `N * e:num`,`gam2:int^2^2->bool`;
    gam_t `N * m EXP 2`,`g31:int^2^2->bool`;
    gam_t `(N * e) * m EXP 2`,`g32:int^2^2->bool`;
    `product_module (xs:P->bool) (\x:P. ring_module (k:A ring))`,
    `vm:(P->A)group#(A->(P->A)->(P->A))`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs)
     :int^2^2->(P->A)->(P->A)`,`ind:int^2^2->(P->A)->(P->A)`;
    `general_linear_group (integer_mod_ring m):(int^2^2)group`,
    `gl:(int^2^2)group`;
    `cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d)`,
    `dd:int^2^2`];;

let MLSHR_IDEG_FACTS = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`; `k:A ring`],
      mlshr_ideg_ins
       (mk_imp(mlshr_ideg_hyps,
       `~(d = 0) /\ ~(N * e = 0) /\ coprime(d,m) /\
        (dd:int^2^2) IN group_carrier gl /\
        (a:int^2^2->P->P) dd x0 = x0 /\ x0 IN xs /\
        group_carrier grp1 = gam1 /\ group_carrier grp2 = gam2 /\
        (!g. g IN gam2
             ==> g IN congruence_subgroup_0 d /\
                 cohcarrier_conj_lower d g IN gam1) /\
        (!y. y IN g32
             ==> cohcarrier_conj_lower m y IN gam2 /\
                 cohcarrier_conj_lower d y IN g31) /\
        group_module (k:A ring) gl (vm:(P->A)group#(A->(P->A)->(P->A)))
                     (mgs_fun_act m a xs) /\
        group_module k grp1 vm ind /\ group_module k grp2 vm ind`))),
  let ins = mlshr_ideg_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0) /\ ~(N * e = 0) /\ coprime(d,m) /\ m divides m EXP 2`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO];
      UNDISCH_TAC `coprime(m,N * e)` THEN UNDISCH_TAC `d divides e` THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N * e`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 1 cs) THEN
    ASSUME_TAC(MATCH_MP (el 4 cs) (ASSUME `coprime(d,m)`))) THEN
  SUBGOAL_THEN (ins `(dd:int^2^2) IN group_carrier gl`) ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
    MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                 `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `k:A ring`]
    MLSHP_GSET_FACTS) THEN
  MP_TAC(ISPECL [`N * e`;
                 `group_carrier(unit_group(integer_mod_ring (N * e)))`;
                 `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `k:A ring`]
    MLSHP_GSET_FACTS) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 2 (CONJUNCTS th)) THEN ASSUME_TAC(el 3 (CONJUNCTS th))) THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN (ins `group_carrier (grp1:(int^2^2)group) = gam1 /\
         group_carrier (grp2:(int^2^2)group) = gam2`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MLCOEFF_GAMMA_H_CARRIER THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `e:num`; `d:num`] MLSHR_LEVEL_LE_TOP) THEN
  MP_TAC(SPECL [`N * m EXP 2`; `e:num`; `d:num`] MLSHR_LEVEL_LE_TOP) THEN
  MP_TAC(SPECL [`N * e`; `m EXP 2`; `m:num`] MLSHR_LEVEL_LE_TOP) THEN
  SUBGOAL_THEN `(N * m EXP 2) * e = (N * e) * m EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  DISCH_THEN(LABEL_TAC "le3") THEN DISCH_THEN(LABEL_TAC "le2") THEN
  DISCH_THEN(LABEL_TAC "le1") THEN
  SUBGOAL_THEN
   (ins `!g. g IN gam2
             ==> g IN congruence_subgroup_0 d /\
                 cohcarrier_conj_lower d g IN gam1`)
  ASSUME_TAC THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "le1" (MP_TAC o MATCH_MP
        COHCARRIER_LEVEL_LE_GAMMA_H_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
      MAP_EVERY EXISTS_TAC
       [`N * e`; `group_carrier(unit_group(integer_mod_ring (N * e)))`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `!y. y IN g32
             ==> cohcarrier_conj_lower m y IN gam2 /\
                 cohcarrier_conj_lower d y IN g31`)
  ASSUME_TAC THENL
   [X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC COHCARRIER_LEVEL_LE_CONJ_LOWER_IN THEN
    MAP_EVERY EXISTS_TAC
     [`(N * e) * m EXP 2`;
      `group_carrier(unit_group(integer_mod_ring ((N * e) * m EXP 2)))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The twisted pull-back is a crossed homomorphism of Gamma_0(N e), and the  *)
(* map of Shapiro's lemma takes it to i_d of the image of f.                 *)
let MLSHR_IDEG_TWIST = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`; `k:A ring`; `f:int^2^2->P->A`],
      mlshr_ideg_ins
       (mk_imp(mk_conj(mlshr_ideg_hyps,
       `(f:int^2^2->P->A) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind`),
       `mlshr_ideg_twist (N * e) m d (a:int^2^2->P->P) xs
                         (f:int^2^2->P->A) IN
        crossed_homomorphisms grp2 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind /\
        RESTRICTION g32
         (\y. mlshr_ideg_twist (N * e) m d a xs f
                (cohcarrier_conj_lower m y) x0) =
        cohcarrier_i_deg ((N * e) * m EXP 2)
          (group_carrier(unit_group(integer_mod_ring ((N * e) * m EXP 2))))
          d (RESTRICTION g31 (\y. f (cohcarrier_conj_lower m y) x0))`))),
  let ins = mlshr_ideg_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 2 cs; el 3 cs; el 4 cs; el 5 cs] THEN
    LABEL_TAC "car1" (el 6 cs) THEN LABEL_TAC "car2" (el 7 cs) THEN
    LABEL_TAC "low" (el 8 cs) THEN LABEL_TAC "y32" (el 9 cs) THEN
    LABEL_TAC "gmgl" (el 10 cs) THEN LABEL_TAC "gm1" (el 11 cs)) THEN
  SUBGOAL_THEN (ins
   `(!s. s IN gam1
         ==> (f:int^2^2->P->A) s IN
             group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A))))) /\
    (!s t. s IN gam1 /\ t IN gam1
           ==> f (group_mul (special_linear_group integer_ring) s t) =
               group_mul (FST vm) (f s) (ind s (f t)))`)
  (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "fmul")) THENL
   [UNDISCH_TAC (ins
     `(f:int^2^2->P->A) IN
      crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                            ind`) THEN
    ASM_REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                    CONJUNCT2 SUBGROUP_GENERATED] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "gmgl" (fun th ->
    let cs = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    LABEL_TAC "rin" (el 1 cs) THEN LABEL_TAC "rmul" (el 3 cs) THEN
    LABEL_TAC "radd" (el 4 cs)) THEN
  USE_THEN "gm1" (fun th -> USE_THEN "car1" (fun ca ->
    LABEL_TAC "iin" (REWRITE_RULE[ca]
     (el 1 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))))) THEN
  SUBGOAL_THEN (ins `group_inv gl (dd:int^2^2) IN group_carrier gl`)
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "car2" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[mlshr_ideg_twist; RESTRICTION_IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      USE_THEN "rin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "fin" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:int^2^2`; `h:int^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (ins `group_mul (special_linear_group integer_ring) (g:int^2^2) h IN
           gam2`)
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [ins `grp2:(int^2^2)group`; `g:int^2^2`; `h:int^2^2`]
        GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "low" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(g:int^2^2) IN gam2`))) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(h:int^2^2) IN gam2`)))) THEN
    ASM_SIMP_TAC[COHCARRIER_CONJ_LOWER_MUL] THEN AP_TERM_TAC THEN
    REWRITE_TAC[ml_red_act] THEN
    SUBGOAL_THEN
     (ins `ring_matrix_map (ring_of_int (integer_mod_ring m)) (g:int^2^2) IN
           group_carrier gl /\
           ring_matrix_map (ring_of_int (integer_mod_ring m))
             (cohcarrier_conj_lower d g) IN group_carrier gl`)
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MLSHAP_RED_IN_GL THENL
       [UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 d` THEN
        SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
        MATCH_MP_TAC COHCARRIER_CONJ_LOWER_IN_SL2 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "rmul" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`m:num`; `d:num`; `g:int^2^2`] MLSHR_RED_CONJ_LOWER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC (ins `dv:int^2^2 = dd`) THEN
    ABBREV_TAC
     `rg:int^2^2 = ring_matrix_map (ring_of_int (integer_mod_ring m)) g` THEN
    ABBREV_TAC
     `rc:int^2^2 = ring_matrix_map (ring_of_int (integer_mod_ring m))
                     (cohcarrier_conj_lower d g)` THEN
    GROUP_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_i_deg; RESTRICTION_EXTENSION; o_THM] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "y32" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN g32`)))) THEN
  ASM_REWRITE_TAC[RESTRICTION; mlshr_ideg_twist; mgs_fun_act;
                  MLSHAP_GL_INV] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN
  REWRITE_TAC[GSYM COHCARRIER_IOTA_DEG_COMP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_ACCEPT_TAC MULT_SYM);;

(* The construction commutes with the endomorphisms of the module k[xs] of   *)
(* GL2(Z/m).                                                                 *)
let MLSHR_IDEG_TWIST_NATURAL = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`; `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`],
      mlshr_ideg_ins
       (mk_imp(mk_conj(mlshr_ideg_hyps,
       `(f:int^2^2->P->A) IN
        crossed_homomorphisms grp1 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind /\
        group_module_homomorphism (k:A ring) gl (vm,vm)
          (mgs_fun_act m (a:int^2^2->P->P) xs,mgs_fun_act m a xs) u`),
       `!g. g IN gam2
            ==> (u:(P->A)->(P->A))
                  (mlshr_ideg_twist (N * e) m d (a:int^2^2->P->P) xs f g) =
                mlshr_ideg_twist (N * e) m d a xs
                  (RESTRICTION (group_carrier grp1)
                     (\s. u ((f:int^2^2->P->A) s))) g`))),
  let ins = mlshr_ideg_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 3 cs) THEN LABEL_TAC "car1" (el 6 cs) THEN
    LABEL_TAC "low" (el 8 cs)) THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "low" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(g:int^2^2) IN gam2`)))) THEN
  ASM_REWRITE_TAC[mlshr_ideg_twist; RESTRICTION] THEN
  FIRST_ASSUM(fun th ->
    MATCH_MP_TAC(el 6 (CONJUNCTS
      (MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES th)))) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN
  MATCH_MP_TAC CROSSED_HOMOMORPHISMS_IN_CARRIER THEN
  MAP_EVERY EXISTS_TAC
   [ins `grp1:(int^2^2)group`; ins `ind:int^2^2->(P->A)->(P->A)`] THEN
  ASM_REWRITE_TAC[]);;

(* The same facts at one level (e = d = 1): the base point, the carrier, the *)
(* conjugation by diag(m,1), and the two module structures.                  *)
let MLSHR_TORUS_FACTS = prove
 (list_mk_forall
     ([`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
       `k:A ring`],
      mlshr_ideg_ins
       (mk_imp(
       `~(N = 0) /\ ~(m = 0) /\ coprime(m,N) /\
        mgs_torus_set m (xs:P->bool) a x0`,
       `(x0:P) IN xs /\ group_carrier grp1 = gam1 /\
        (!y. y IN g31 ==> cohcarrier_conj_lower m y IN gam1) /\
        group_module (k:A ring) gl (vm:(P->A)group#(A->(P->A)->(P->A)))
                     (mgs_fun_act m (a:int^2^2->P->P) xs) /\
        group_module k grp1 vm ind`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `1`; `1`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; DIVIDES_REFL; ARITH_EQ]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = map (REWRITE_RULE[MULT_CLAUSES]) (CONJUNCTS th) in
    REWRITE_TAC[el 5 cs; el 6 cs; el 10 cs; el 11 cs] THEN
    X_GEN_TAC `y:int^2^2` THEN
    DISCH_THEN(fun yth -> ACCEPT_TAC(CONJUNCT1(MATCH_MP (el 9 cs) yth)))));;

(* ========================================================================= *)
(* 6. THE TRANSFER OF A CROSSED HOMOMORPHISM, IN SHAPIRO FORM. G acts on xs, *)
(* s2 is a subgroup of finite index that is still transitive on xs, rr a     *)
(* section of the right cosets of s2 with values in the stabilizer of x0.    *)
(* For a crossed homomorphism fc of s2 with values in the functions on xs,   *)
(*   mlshr_cor G s2 rr M act fc = (y |-> sum over the cosets q of            *)
(*                                       rr(q)^-1 . fc(rr(q) y rr(q y)^-1))  *)
(* is a crossed homomorphism of G (the corestriction of fc), and its value   *)
(* at x0 on the stabilizer of x0 is the transfer sum of the values of fc at  *)
(* x0: Shapiro's lemma takes the corestriction to the transfer. The          *)
(* construction commutes with every endomorphism of the G-module.            *)
(* ========================================================================= *)

let mlshr_cor = new_definition
 `mlshr_cor (G:K group) s2 (rr:(K->bool)->K) (M:B group#(A->B->B))
            (act:K->B->B) (fc:K->B) =
        RESTRICTION (group_carrier G)
         (\y. group_sum (FST M)
               {right_coset G s2 x | x | x IN group_carrier G}
               (\q. act (group_inv G (rr q))
                        (fc (group_mul G (group_mul G (rr q) y)
                              (group_inv G
                                (rr (hcoh_cls G s2
                                       (group_mul G (rr q) y))))))))`;;

let MLSHR_PERM_COR = prove
 (`!(k:A ring) (G:K group) (xs:Y->bool) (a:K->Y->Y) x0
    (act:K->(Y->A)->(Y->A)) s2.
        group_action G xs a /\ x0 IN xs /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        (!y. y IN xs ==> ?s. s IN s2 /\ a s x0 = y)
        ==> ?rr. (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
                      ==> rr q IN q /\ rr q IN group_carrier G /\
                          a (rr q) x0 = x0) /\
                 !fc. (!s. s IN s2
                           ==> fc s IN
                               group_carrier(FST(product_module xs
                                 (\y:Y. ring_module k)))) /\
                      (!s t. s IN s2 /\ t IN s2
                             ==> fc (group_mul G s t) =
                                 group_mul (FST(product_module xs
                                             (\y:Y. ring_module k)))
                                   (act s (fc t)) (fc s))
                      ==> mlshr_cor G s2 rr
                            (product_module xs (\y:Y. ring_module k)) act
                            fc IN
                          crossed_homomorphisms G
                            (product_module xs (\y:Y. ring_module k)) act /\
                          !gg. gg IN group_carrier G /\ a gg x0 = x0
                               ==> mlshr_cor G s2 rr
                                     (product_module xs (\y:Y. ring_module k))
                                     act fc gg x0 =
                                   group_sum (FST(ring_module k))
                                    {left_coset G x
                                       ({t | t IN group_carrier G /\
                                             a t x0 = x0} INTER s2) | x |
                                     x IN {t | t IN group_carrier G /\
                                               a t x0 = x0}}
                                    (\xc. fc (group_transfer_element G gg xc)
                                             x0)`,
  let sgt = `\(q:K->bool) (z:K).
               group_mul G (group_mul G ((rr:(K->bool)->K) q) z)
                (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) z))))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "act") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tr")))))) THEN
  SUBGOAL_THEN
   `group_module k G (product_module xs (\y:Y. ring_module k))
                 (act:K->(Y->A)->(Y->A))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLSHAP_PERM_GROUP_MODULE THEN EXISTS_TAC `a:K->Y->Y` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "actin"
    (el 1 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) THEN
  SUBGOAL_THEN
   `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} subgroup_of G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`; `x0:Y`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN
    ASM_REWRITE_TAC[group_stabilizer];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2 SUBSET group_carrier (G:K group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier G
        ==> ?y. y IN s2 /\
                group_mul G y x IN
                {t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0}`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:K->Y->Y) x x0 IN xs` ASSUME_TAC THENL
     [ASM_SMT_TAC[group_action]; ALL_TAC] THEN
    USE_THEN "tr" (MP_TAC o SPEC `(a:K->Y->Y) x x0`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:K` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(s:K) IN group_carrier G /\ group_inv G s IN s2 /\
      group_inv G s IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET; GROUP_INV]; ALL_TAC] THEN
    EXISTS_TAC `group_inv G (s:K)` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; GROUP_MUL] THEN
    MP_TAC(ISPECL [`G:K group`; `xs:Y->bool`; `a:K->Y->Y`;
                   `group_inv G (s:K)`; `x:K`; `x0:Y`] GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      concl th = `(a:K->Y->Y) s x0 = a x x0`)) THEN
    MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:Y->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `group_carrier (G:K group)`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0}`; `s2:K->bool`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} INTER s2`]
   MLSHAP_COSET_SECTION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBSET_RESTRICT]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(K->bool)->K`
    (CONJUNCTS_THEN2 (LABEL_TAC "rr") (LABEL_TAC "rx"))) THEN
  EXISTS_TAC `rr:(K->bool)->K` THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> (rr:(K->bool)->K) q IN q /\ rr q IN group_carrier G /\
            (a:K->Y->Y) (rr q) x0 = x0`
  (LABEL_TAC "rq") THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rr" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "rq" ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> (rr:(K->bool)->K) q IN group_carrier G`
  (LABEL_TAC "rin") THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rq" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q z. q IN {right_coset G s2 x | x | x IN group_carrier G} /\
          z IN group_carrier G
          ==> group_mul G (group_mul G ((rr:(K->bool)->K) q) z)
                (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) z)))) IN
              s2`
  (LABEL_TAC "slip") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLSHAP_SECTION_SLIP THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rq" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `fc:K->Y->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fc1") (LABEL_TAC "fc2")) THEN
  REWRITE_TAC[mlshr_cor] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:K group`; `s2:K->bool`;
    `product_module (xs:Y->bool) (\y:Y. ring_module (k:A ring))`;
    `act:K->(Y->A)->(Y->A)`; `rr:(K->bool)->K`; sgt; `fc:K->Y->A`]
   MLSHAP_SECTION_COCYCLE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    ABBREV_TAC(mk_eq(mk_var("f'",type_of(rand(rator(concl th)))),
                     rand(rator(concl th))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "fdef" o BETA_RULE o MATCH_MP (prove
   (`!s (f:K->B) f'. RESTRICTION s f = f' ==> !x. x IN s ==> f' x = f x`,
    REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SIMP_TAC[RESTRICTION]))) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `gg:K` THEN STRIP_TAC THEN
  USE_THEN "fdef" (fun th ->
    REWRITE_TAC[MATCH_MP th (ASSUME `(gg:K) IN group_carrier G`)]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MLSHAP_PRODUCT_SUM_EVAL o
    lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
    USE_THEN "actin" MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN USE_THEN "rin" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "fc1" MATCH_MP_TAC THEN USE_THEN "slip" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`G:K group`; `group_carrier (G:K group)`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0}`; `s2:K->bool`;
    `{t | t IN group_carrier G /\ (a:K->Y->Y) t x0 = x0} INTER s2`;
    `rr:(K->bool)->K`; `FST(ring_module (k:A ring))`;
    `\w:K. (fc:K->Y->A) w (x0:Y)`; `gg:K`]
   MLSHAP_COSET_SECTION_SUM) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; SUBSET_RESTRICT]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; ring_module; ABELIAN_RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[group_transfer_element; GSYM th]) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[hcoh_cls] THEN
  USE_THEN "slip" (MP_TAC o SPECL [`q:K->bool`; `gg:K`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[hcoh_cls]] THEN
  ABBREV_TAC
   `u = group_mul G (group_mul G ((rr:(K->bool)->K) q) gg)
          (group_inv G (rr (right_coset G s2 (group_mul G (rr q) gg))))` THEN
  DISCH_TAC THEN
  USE_THEN "rq" (MP_TAC o SPEC `q:K->bool`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "act" (fun th ->
    REWRITE_TAC[MATCH_MP th
     (MATCH_MP GROUP_INV
       (ASSUME `(rr:(K->bool)->K) q IN group_carrier G`))]) THEN
  ASM_SIMP_TAC[RESTRICTION; GROUP_INV_INV]);;

(* The corestriction commutes with the endomorphisms of the G-module.        *)
let MLSHR_COR_NATURAL = prove
 (`!r (G:K group) s2 (rr:(K->bool)->K) (M:B group#(A->B->B)) (act:K->B->B)
    (u:B->B) fc y.
        group_module r G M act /\ s2 subgroup_of G /\
        FINITE {right_coset G s2 x | x | x IN group_carrier G} /\
        (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
             ==> rr q IN q /\ rr q IN group_carrier G) /\
        group_module_homomorphism r G (M,M) (act,act) u /\
        (!s. s IN s2 ==> fc s IN group_carrier(FST M)) /\
        y IN group_carrier G
        ==> u (mlshr_cor G s2 rr M act fc y) =
            mlshr_cor G s2 rr M act (\s. u (fc s)) y`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[mlshr_cor; RESTRICTION] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "ain"
    (el 1 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) THEN
  FIRST_ASSUM(fun th ->
    let cs = CONJUNCTS(MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES th) in
    LABEL_TAC "u0" (el 0 cs) THEN LABEL_TAC "umul" (el 2 cs) THEN
    LABEL_TAC "uact" (el 6 cs)) THEN
  SUBGOAL_THEN
   `!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
        ==> group_inv G ((rr:(K->bool)->K) q) IN group_carrier G /\
            (fc:K->B)
             (group_mul G (group_mul G (rr q) y)
               (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) y))))) IN
            group_carrier(FST(M:B group#(A->B->B)))`
  (LABEL_TAC "terms") THENL
   [X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_INV THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC MLSHAP_SECTION_SLIP THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`FST(M:B group#(A->B->B))`; `FST(M:B group#(A->B->B))`; `u:B->B`;
    `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`;
    `\q:K->bool. (act:K->B->B) (group_inv G (rr q))
        (fc (group_mul G (group_mul G (rr q) y)
              (group_inv G (rr (hcoh_cls G s2 (group_mul G (rr q) y))))))`]
   GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "u0" ACCEPT_TAC;
      USE_THEN "umul" ACCEPT_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{right_coset G s2 x | x | x IN group_carrier (G:K group)}`
      THEN ASM_REWRITE_TAC[SUBSET_RESTRICT];
      X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
      USE_THEN "ain" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN USE_THEN "uact" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* 7. THE LEVEL MAP j_d IN SHAPIRO FORM. In the setting of section 5 let s2  *)
(* be the image of Gamma_0(N e) under conj_lower d, a subgroup of finite     *)
(* index of Gamma_0(N) that is still transitive on xs. For a crossed         *)
(* homomorphism f of Gamma_0(N e) into k[xs], s |-> D . f (conj_upper d s)   *)
(* is a crossed homomorphism of s2, and the map of Shapiro's lemma takes its *)
(* corestriction to Gamma_0(N) to j_d of the image of f: under the           *)
(* isomorphism conj_lower m the stabilizer of x0 in s2 is the image of       *)
(* Gamma_0(N e m^2) under conj_lower d, and the transfer sums correspond.    *)
(* ========================================================================= *)

(* The image of Gamma_0(L m^2) under conj_lower m is the stabilizer of x0 in *)
(* Gamma_0(L), and conj_lower m is an isomorphism onto it.                   *)
let MLSHR_TORUS_STABILIZER_IMAGE = prove
 (`!L m (xs:P->bool) (a:int^2^2->P->P) x0.
     ~(L = 0) /\ ~(m = 0) /\ coprime(m,L) /\ mgs_torus_set m xs a x0
     ==> IMAGE (cohcarrier_conj_lower m)
           (cohcarrier_gamma_h (L * m EXP 2)
             (group_carrier(unit_group(integer_mod_ring (L * m EXP 2))))) =
         {t | t IN cohcarrier_gamma_h L
                     (group_carrier(unit_group(integer_mod_ring L))) /\
              a (ring_matrix_map (ring_of_int (integer_mod_ring m)) t) x0 =
              x0} /\
         group_isomorphism
          (subgroup_generated (special_linear_group integer_ring)
             (cohcarrier_gamma_h (L * m EXP 2)
               (group_carrier(unit_group(integer_mod_ring (L * m EXP 2))))),
           subgroup_generated (special_linear_group integer_ring)
             {t | t IN cohcarrier_gamma_h L
                         (group_carrier(unit_group(integer_mod_ring L))) /\
                  a (ring_matrix_map (ring_of_int (integer_mod_ring m)) t)
                    x0 = x0})
          (cohcarrier_conj_lower m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o el 3 o CONJUNCTS) THEN
  SUBGOAL_THEN `~(L * m = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `L * m EXP 2 = (L * m) * m /\
    group_carrier(unit_group(integer_mod_ring ((L * m) * m))) =
    cohcarrier_pre_h (L * m) m
      (group_carrier(unit_group(integer_mod_ring (L * m))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SIMP_TAC[MLSHAP_PRE_H_TOP] THEN REWRITE_TAC[EXP_2; MULT_ASSOC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COHCARRIER_IOTA_DEG_RANGE_PRE_H_Q THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLSHAP_CONJ_LOWER_ISOMORPHISM THEN
    ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]]);;

(* Modulo m, conj_lower d g is the conjugate of g by D = diag(d,1), which    *)
(* fixes x0: so (conj_lower d g) x0 = D (g x0).                              *)
let MLSHR_DIAG_CONJ_POINT = prove
 (`!m d (xs:P->bool) (a:int^2^2->P->P) x0 (g:int^2^2).
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        x0 IN xs /\ ~(d = 0) /\ coprime(d,m) /\
        g IN congruence_subgroup_0 d /\
        a (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d)) x0 = x0
        ==> a (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d))
              (a (ring_matrix_map (ring_of_int (integer_mod_ring m)) g) x0) =
            a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                (cohcarrier_conj_lower d g)) x0 /\
            a (ring_matrix_map (ring_of_int (integer_mod_ring m)) g) x0 IN
            xs`,
  let gl_t = `general_linear_group (integer_mod_ring m):(int^2^2)group` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `dv = cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d)` THEN
  SUBGOAL_THEN
   `(dv:int^2^2) IN group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [EXPAND_TAC "dv" THEN MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
    MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `d:num`; `g:int^2^2`] MLSHR_RED_CONJ_LOWER) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m)) (g:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m)) /\
    ring_matrix_map (ring_of_int (integer_mod_ring m))
      (cohcarrier_conj_lower d g) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MLSHAP_RED_IN_GL THENL
     [UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 d` THEN
      SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
      MATCH_MP_TAC COHCARRIER_CONJ_LOWER_IN_SL2 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `rg = ring_matrix_map (ring_of_int (integer_mod_ring m)) (g:int^2^2)` THEN
  ABBREV_TAC
   `rc = ring_matrix_map (ring_of_int (integer_mod_ring m))
           (cohcarrier_conj_lower d g)` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_action]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "clo") (CONJUNCTS_THEN2 (K ALL_TAC)
   (LABEL_TAC "amul"))) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  TRANS_TAC EQ_TRANS
   (mk_comb(mk_comb(`a:int^2^2->P->P`,
      list_mk_comb(`group_mul:(int^2^2)group->int^2^2->int^2^2->int^2^2`,
                   [gl_t; `dv:int^2^2`; `rg:int^2^2`])),`x0:P`)) THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN USE_THEN "amul" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN USE_THEN "amul" (fun th -> ASM_SIMP_TAC[th])]);;

(* So conj_lower d g fixes x0 exactly when g does.                           *)
let MLSHR_DIAG_CONJ_FIX = prove
 (`!m d (xs:P->bool) (a:int^2^2->P->P) x0 (g:int^2^2).
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        x0 IN xs /\ ~(d = 0) /\ coprime(d,m) /\
        g IN congruence_subgroup_0 d /\
        a (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d)) x0 = x0
        ==> (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                 (cohcarrier_conj_lower d g)) x0 = x0 <=>
             a (ring_matrix_map (ring_of_int (integer_mod_ring m)) g) x0 =
             x0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MLSHR_DIAG_CONJ_POINT) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  ABBREV_TAC
   `dv = cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d)` THEN
  ABBREV_TAC
   `z:P = (a:int^2^2->P->P)
            (ring_matrix_map (ring_of_int (integer_mod_ring m))
              (g:int^2^2)) x0` THEN
  SUBGOAL_THEN
   `(dv:int^2^2) IN group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [EXPAND_TAC "dv" THEN MATCH_MP_TAC MLSHAP_DIAG_ELEM_IN_GL THEN
    MATCH_MP_TAC MLSHAP_RING_OF_NUM_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring m):(int^2^2)group`; `xs:P->bool`;
    `a:int^2^2->P->P`; `dv:int^2^2`] GROUP_ACTION_LINV) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `z:P` th) THEN MP_TAC(SPEC `x0:P` th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* The facts of the subgroup s2 = conj_lower d (Gamma_0(N e)) of Gamma_0(N). *)
let mlshr_jdeg_ins =
  let s2_t = mlshr_ideg_ins
   `IMAGE (cohcarrier_conj_lower d) (gam2:int^2^2->bool)` in
  fun tm -> mlshr_ideg_ins (vsubst [s2_t,`s2:int^2^2->bool`] tm);;

let MLSHR_JDEG_FACTS = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`],
      mlshr_jdeg_ins
       (mk_imp(mlshr_ideg_hyps,
       `(s2:int^2^2->bool) subgroup_of grp1 /\
        FINITE {right_coset grp1 s2 x | x | x IN group_carrier grp1} /\
        (!g. g IN gam2
             ==> cohcarrier_conj_lower d g IN gam1 /\
                 cohcarrier_conj_upper d (cohcarrier_conj_lower d g) = g /\
                 group_mul gl dd
                   (ring_matrix_map (ring_of_int (integer_mod_ring m)) g) =
                 group_mul gl
                   (ring_matrix_map (ring_of_int (integer_mod_ring m))
                     (cohcarrier_conj_lower d g)) dd /\
                 ((a:int^2^2->P->P)
                    (ring_matrix_map (ring_of_int (integer_mod_ring m))
                      (cohcarrier_conj_lower d g)) x0 = x0 <=>
                  a (ring_matrix_map (ring_of_int (integer_mod_ring m)) g)
                    x0 = x0)) /\
        (!g h. g IN gam2 /\ h IN gam2
               ==> group_mul (special_linear_group integer_ring) g h IN
                   gam2 /\
                   group_mul (special_linear_group integer_ring)
                     (cohcarrier_conj_lower d g) (cohcarrier_conj_lower d h) =
                   cohcarrier_conj_lower d
                     (group_mul (special_linear_group integer_ring) g h)) /\
        (!y. y IN xs
             ==> ?s. s IN s2 /\
                     a (ring_matrix_map (ring_of_int (integer_mod_ring m)) s)
                       x0 = y)`))),
  let ins = mlshr_jdeg_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `integer_ring`]
    MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs;
                          el 5 cs] THEN
    LABEL_TAC "car1" (el 6 cs) THEN LABEL_TAC "car2" (el 7 cs) THEN
    LABEL_TAC "low" (el 8 cs)) THEN
  MP_TAC(ISPECL [`N * e`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`N * e`; `group_carrier(unit_group(integer_mod_ring (N * e)))`; `m:num`;
    `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `integer_ring`; `1`]
   MLSHP_GSET_HECKE_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; ARITH_EQ; COPRIME_1]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tr2" o REWRITE_RULE[IN_INTER] o el 2 o CONJUNCTS) THEN
  MP_TAC(SPECL [`N:num`; `e:num`; `d:num`] MLSHR_LEVEL_LE_TOP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "le1") THEN
  MP_TAC(ISPECL
   [`N:num`; `N * e`; `group_carrier(unit_group(integer_mod_ring N))`;
    `group_carrier(unit_group(integer_mod_ring (N * e)))`; `d:num`]
   COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN
   (ins `FINITE {right_coset grp1 (s2:int^2^2->bool) x | x | x IN gam1}`)
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [ins `grp1:(int^2^2)group`; ins `s2:int^2^2->bool`]
      CARD_EQ_LEFT_RIGHT_COSETS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP CARD_FINITE_CONG) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `!g. g IN gam2
             ==> cohcarrier_conj_lower d g IN gam1 /\
                 cohcarrier_conj_upper d (cohcarrier_conj_lower d g) = g /\
                 group_mul gl dd
                   (ring_matrix_map (ring_of_int (integer_mod_ring m)) g) =
                 group_mul gl
                   (ring_matrix_map (ring_of_int (integer_mod_ring m))
                     (cohcarrier_conj_lower d g)) dd /\
                 ((a:int^2^2->P->P)
                    (ring_matrix_map (ring_of_int (integer_mod_ring m))
                      (cohcarrier_conj_lower d g)) x0 = x0 <=>
                  a (ring_matrix_map (ring_of_int (integer_mod_ring m)) g)
                    x0 = x0)`)
  (LABEL_TAC "g2") THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "low" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(g:int^2^2) IN gam2`)))) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COHCARRIER_CONJ_UPPER_CONJ_LOWER THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 d` THEN
      SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MLSHR_RED_CONJ_LOWER THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLSHR_DIAG_CONJ_FIX THEN EXISTS_TAC `xs:P->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `!g h. g IN gam2 /\ h IN gam2
               ==> group_mul (special_linear_group integer_ring) g h IN
                   gam2 /\
                   group_mul (special_linear_group integer_ring)
                     (cohcarrier_conj_lower d g) (cohcarrier_conj_lower d h) =
                   cohcarrier_conj_lower d
                     (group_mul (special_linear_group integer_ring) g h)`)
  (LABEL_TAC "mul2") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [ins `grp2:(int^2^2)group`; `g:int^2^2`; `h:int^2^2`]
        GROUP_MUL) THEN
      ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHCARRIER_CONJ_LOWER_MUL THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `!y. y IN xs
             ==> ?s. s IN s2 /\
                     (a:int^2^2->P->P)
                       (ring_matrix_map (ring_of_int (integer_mod_ring m)) s)
                       x0 = y`)
  ASSUME_TAC THENL
   [X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    SUBGOAL_THEN (ins `(a:int^2^2->P->P) (group_inv gl dd) y IN xs`)
    ASSUME_TAC THENL
     [UNDISCH_TAC (ins `group_action gl (xs:P->bool) (a:int^2^2->P->P)`) THEN
      REWRITE_TAC[group_action] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    USE_THEN "tr2" (fun th ->
      X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC
       (MATCH_MP th
         (ASSUME (ins `(a:int^2^2->P->P) (group_inv gl dd) y IN xs`)))) THEN
    EXISTS_TAC `cohcarrier_conj_lower d g` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "low" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(g:int^2^2) IN gam2`)))) THEN
    MP_TAC(ISPECL [`m:num`; `d:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                   `g:int^2^2`] MLSHR_DIAG_CONJ_POINT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_ACTION_RINV THEN EXISTS_TAC `xs:P->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let MLSHR_CONJ_LOWER_SWAP = prove
 (`!d m (y:int^2^2).
        cohcarrier_conj_lower m (cohcarrier_conj_lower d y) =
        cohcarrier_conj_lower d (cohcarrier_conj_lower m y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM COHCARRIER_IOTA_DEG_COMP] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM);;

(* The stabilizer st1 of x0 in Gamma_0(N), the group Gamma_0(N m^2) and the  *)
(* image h of Gamma_0(N e m^2) under conj_lower d: conj_lower m carries the  *)
(* pair (Gamma_0(N m^2), h) to the pair (st1, st1 INTER s2).                 *)
let mlshr_jdeg_ins2 =
  let st1_t = mlshr_jdeg_ins
   `{t | t IN (gam1:int^2^2->bool) /\
         (a:int^2^2->P->P)
           (ring_matrix_map (ring_of_int (integer_mod_ring m)) t) x0 = x0}`
  and sl_t = `special_linear_group integer_ring:(int^2^2)group` in
  fun tm -> mlshr_jdeg_ins
    (vsubst [st1_t,`st1:int^2^2->bool`; sl_t,`sl:(int^2^2)group`] tm);;

let mlshr_jdeg_facts2_tm =
 `(st1:int^2^2->bool) subgroup_of sl /\
  IMAGE (cohcarrier_conj_lower m) g31 = st1 /\
  group_isomorphism (subgroup_generated sl g31,subgroup_generated sl st1)
                    (cohcarrier_conj_lower m) /\
  IMAGE (cohcarrier_conj_lower m) (IMAGE (cohcarrier_conj_lower d) g32) =
  st1 INTER s2 /\
  IMAGE (cohcarrier_conj_lower d) g32 subgroup_of subgroup_generated sl g31 /\
  FINITE {left_coset (subgroup_generated sl g31) x
            (IMAGE (cohcarrier_conj_lower d) g32) | x | x IN g31} /\
  (!y X. y IN g31 /\
         X IN {left_coset (subgroup_generated sl g31) x
                 (IMAGE (cohcarrier_conj_lower d) g32) | x | x IN g31}
         ==> cohcarrier_conj_upper d
               (group_transfer_element (subgroup_generated sl g31) y X) IN
             g32 /\
             group_transfer_element (subgroup_generated sl g31) y X IN
             IMAGE (cohcarrier_conj_lower d) g32)`;;

let MLSHR_JDEG_FACTS2 = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`],
      mlshr_jdeg_ins2
       (mk_imp(mlshr_ideg_hyps,mlshr_jdeg_facts2_tm))),
  let ins = mlshr_jdeg_ins2 in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `integer_ring`]
    MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 5 cs] THEN
    LABEL_TAC "y32" (el 9 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`] MLSHR_JDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "g2" o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `coprime(m,N)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(m,N * e)` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN ASSUME_TAC(el 2 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                 `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
                 `integer_ring`] MLSHP_GSET_SHAPIRO) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 1 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`N:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_TORUS_STABILIZER_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im1") (LABEL_TAC "iso1")) THEN
  MP_TAC(ISPECL [`N * e`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHR_TORUS_STABILIZER_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "im2" o CONJUNCT1) THEN
  MP_TAC(SPECL [`N * m EXP 2`; `e:num`; `d:num`] MLSHR_LEVEL_LE_TOP) THEN
  SUBGOAL_THEN `(N * m EXP 2) * e = (N * e) * m EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "le2") THEN
  MP_TAC(ISPECL
   [`N * m EXP 2`; `(N * e) * m EXP 2`;
    `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`;
    `group_carrier(unit_group(integer_mod_ring ((N * e) * m EXP 2)))`;
    `d:num`] COHCARRIER_IOTA_DEG_RANGE_FINITE_INDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hsub") (LABEL_TAC "hfin")) THEN
  MP_TAC(ISPECL
   [`N * m EXP 2`;
    `group_carrier(unit_group(integer_mod_ring (N * m EXP 2)))`;
    `(N * e) * m EXP 2`;
    `group_carrier(unit_group(integer_mod_ring ((N * e) * m EXP 2)))`;
    `d:num`] COHCARRIER_J_DEG_COSETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF; MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "jcos" o CONJUNCT2) THEN
  SUBGOAL_THEN
   (ins `group_carrier (subgroup_generated sl (g31:int^2^2->bool)) = g31`)
  (LABEL_TAC "car31") THENL
   [MATCH_MP_TAC MLCOEFF_GAMMA_H_CARRIER THEN
    REWRITE_TAC[CARRIER_SUBGROUP_OF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `IMAGE (cohcarrier_conj_lower m)
               (IMAGE (cohcarrier_conj_lower d) g32) =
         (st1:int^2^2->bool) INTER s2`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
      X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
      USE_THEN "y32" (fun th ->
        STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(y:int^2^2) IN g32`))))
      THEN CONJ_TAC THENL
       [USE_THEN "im1" (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC LAND_CONV [MLSHR_CONJ_LOWER_SWAP] THEN
        MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_INTER] THEN
      ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
      REWRITE_TAC[FORALL_IN_IMAGE] THEN
      X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "g2" (fun th ->
        REWRITE_TAC[el 3 (CONJUNCTS(MATCH_MP th
          (ASSUME (ins `(g:int^2^2) IN gam2`))))]) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       (ins `(g:int^2^2) IN IMAGE (cohcarrier_conj_lower m) g32`)
      MP_TAC THENL
       [USE_THEN "im2" SUBST1_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:int^2^2`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
      GEN_REWRITE_TAC LAND_CONV [MLSHR_CONJ_LOWER_SWAP] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (ins
   `!y X. y IN g31 /\
          X IN {left_coset (subgroup_generated sl g31) x
                  (IMAGE (cohcarrier_conj_lower d) g32) | x | x IN g31}
          ==> cohcarrier_conj_upper d
                (group_transfer_element (subgroup_generated sl g31) y X) IN
              g32 /\
              group_transfer_element (subgroup_generated sl g31) y X IN
              IMAGE (cohcarrier_conj_lower d) g32`)
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "jcos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [ins `subgroup_generated sl (g31:int^2^2->bool)`;
        ins `IMAGE (cohcarrier_conj_lower d) g32`; `y:int^2^2`;
        `X:int^2^2->bool`] GROUP_TRANSFER_ELEMENT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let mlshr_jdeg_twist = new_definition
 `mlshr_jdeg_twist m d (a:int^2^2->P->P) (xs:P->bool) (f:int^2^2->P->A) =
        \s. mgs_fun_act m a xs
              (cuspidal_diag_elem m (ring_of_num (integer_mod_ring m) d))
              (f (cohcarrier_conj_upper d s))`;;

(* THE THEOREM OF THIS SECTION. There is a section rr of the right cosets of *)
(* s2 in Gamma_0(N) such that for every crossed homomorphism f of            *)
(* Gamma_0(N e) the corestriction of s |-> D . f (conj_upper d s) is a       *)
(* crossed homomorphism of Gamma_0(N) whose image under the map of Shapiro's *)
(* lemma is j_d of the image of f.                                           *)
let mlshr_jdeg_cor_tm =
 `?rr. (!q. q IN {right_coset grp1 (s2:int^2^2->bool) x | x |
                  x IN group_carrier grp1}
            ==> rr q IN q /\ rr q IN group_carrier grp1) /\
       !f. (f:int^2^2->P->A) IN
           crossed_homomorphisms grp2 (vm:(P->A)group#(A->(P->A)->(P->A)))
                                 ind
           ==> mlshr_cor grp1 s2 rr vm ind
                 (mlshr_jdeg_twist m d (a:int^2^2->P->P) xs f) IN
               crossed_homomorphisms grp1 vm ind /\
               (!s. s IN s2
                    ==> mlshr_jdeg_twist m d a xs f s IN
                        group_carrier(FST vm)) /\
               RESTRICTION g31
                (\y. mlshr_cor grp1 s2 rr vm ind
                       (mlshr_jdeg_twist m d a xs f)
                       (cohcarrier_conj_lower m y) x0) =
               cohcarrier_j_deg (N * m EXP 2)
                (group_carrier(unit_group(integer_mod_ring (N * m EXP 2))))
                ((N * e) * m EXP 2)
                (group_carrier(unit_group
                  (integer_mod_ring ((N * e) * m EXP 2))))
                d (ring_module (k:A ring))
                (RESTRICTION g32 (\y. f (cohcarrier_conj_lower m y) x0))`;;

let mlshr_jdeg_setup_tac =
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs;
                          el 5 cs] THEN
    LABEL_TAC "car1" (el 6 cs) THEN LABEL_TAC "car2" (el 7 cs) THEN
    LABEL_TAC "low" (el 8 cs) THEN LABEL_TAC "y32" (el 9 cs) THEN
    LABEL_TAC "gmgl" (el 10 cs) THEN LABEL_TAC "gm1" (el 11 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`] MLSHR_JDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "s2sub" (el 0 cs) THEN LABEL_TAC "s2fin" (el 1 cs) THEN
    LABEL_TAC "g2" (el 2 cs) THEN LABEL_TAC "mul2" (el 3 cs) THEN
    LABEL_TAC "s2tr" (el 4 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`] MLSHR_JDEG_FACTS2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "st1sub" (el 0 cs) THEN LABEL_TAC "im1" (el 1 cs) THEN
    LABEL_TAC "iso1" (el 2 cs) THEN LABEL_TAC "im12" (el 3 cs) THEN
    LABEL_TAC "hsub" (el 4 cs) THEN LABEL_TAC "hfin" (el 5 cs) THEN
    LABEL_TAC "te" (el 6 cs)) THEN
  MP_TAC(ISPECL [`N * e`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MLSHP_TORUS_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 0 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
                 `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `k:A ring`]
    MLSHP_GSET_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "ga1" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "actf" (el 1 (CONJUNCTS th)));;

let MLSHR_JDEG_COR = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`; `k:A ring`],
      mlshr_jdeg_ins2
       (mk_imp(mlshr_ideg_hyps,mlshr_jdeg_cor_tm))),
  let ins = mlshr_jdeg_ins2 in
  let grp1_t = ins `grp1:(int^2^2)group`
  and act_t = `\(gg:int^2^2) (x:P).
                 (a:int^2^2->P->P)
                   (ring_matrix_map (ring_of_int (integer_mod_ring m)) gg) x`
  and ind_t = ins `ind:int^2^2->(P->A)->(P->A)`
  and s2_t = ins `s2:int^2^2->bool`
  and dd_t = ins `dd:int^2^2`
  and tw_t = `mlshr_jdeg_twist m d (a:int^2^2->P->P) xs (f:int^2^2->P->A)`
  and rg_t = `ring_matrix_map (ring_of_int (integer_mod_ring m))
                              (g:int^2^2)`
  and rc_t = `ring_matrix_map (ring_of_int (integer_mod_ring m))
                              (cohcarrier_conj_lower d g)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN mlshr_jdeg_setup_tac THEN
  MP_TAC(ISPECL [`k:A ring`; grp1_t; `xs:P->bool`; act_t; `x0:P`; ind_t;
                 s2_t] MLSHR_PERM_COR) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rr:(int^2^2->bool)->int^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "rq") (LABEL_TAC "cor"))) THEN
  EXISTS_TAC `rr:(int^2^2->bool)->int^2^2` THEN
  CONJ_TAC THENL
   [GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "rq" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:int^2^2->P->A` THEN DISCH_TAC THEN
  SUBGOAL_THEN (ins
   `(!s. s IN gam2
         ==> (f:int^2^2->P->A) s IN
             group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A))))) /\
    (!s t. s IN gam2 /\ t IN gam2
           ==> f (group_mul sl s t) =
               group_mul (FST vm) (f s) (ind s (f t)))`)
  (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "fmul")) THENL
   [UNDISCH_TAC (ins
     `(f:int^2^2->P->A) IN
      crossed_homomorphisms grp2 (vm:(P->A)group#(A->(P->A)->(P->A)))
                            ind`) THEN
    USE_THEN "car2" (fun th ->
      REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM;
                  CONJUNCT2 SUBGROUP_GENERATED; th]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "gmgl" (fun th ->
    let cs = CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th) in
    LABEL_TAC "rin" (el 1 cs) THEN LABEL_TAC "rmul" (el 3 cs) THEN
    LABEL_TAC "radd" (el 4 cs)) THEN
  USE_THEN "gmgl" (ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP) THEN
  USE_THEN "gm1" (fun th -> USE_THEN "car1" (fun ca ->
    LABEL_TAC "iin" (REWRITE_RULE[ca]
     (el 1 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))))) THEN
  SUBGOAL_THEN (ins
   `!g. g IN gam2
        ==> mlshr_jdeg_twist m d (a:int^2^2->P->P) xs (f:int^2^2->P->A)
              (cohcarrier_conj_lower d g) =
            mgs_fun_act m a xs dd (f g) /\
            mgs_fun_act m a xs dd (f g) IN
            group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A))))`)
  (LABEL_TAC "tw") THENL
   [X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "g2" (fun th ->
      REWRITE_TAC[mlshr_jdeg_twist; el 1 (CONJUNCTS(MATCH_MP th
        (ASSUME (ins `(g:int^2^2) IN gam2`))))]) THEN
    USE_THEN "rin" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "cor" (fun th ->
    SUBGOAL_THEN (lhand(concl(SPEC tw_t th)))
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (LABEL_TAC "c2"))) THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                CONJUNCT2 SUBGROUP_GENERATED] THEN
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `h:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "mul2" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th
       (CONJ (ASSUME (ins `(g:int^2^2) IN gam2`))
             (ASSUME (ins `(h:int^2^2) IN gam2`))))) THEN
    USE_THEN "low" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME (ins `(g:int^2^2) IN gam2`)))) THEN
    SUBGOAL_THEN
     (ins `ring_matrix_map (ring_of_int (integer_mod_ring m)) (g:int^2^2) IN
           group_carrier gl /\
           ring_matrix_map (ring_of_int (integer_mod_ring m))
             (cohcarrier_conj_lower d g) IN group_carrier gl`)
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC MLSHAP_RED_IN_GL THENL
       [UNDISCH_TAC `(g:int^2^2) IN congruence_subgroup_0 d` THEN
        SIMP_TAC[congruence_subgroup_0; IN_ELIM_THM];
        MATCH_MP_TAC COHCARRIER_CONJ_LOWER_IN_SL2 THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "actf" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ml_red_act] THEN
    SUBGOAL_THEN
     (ins `mgs_fun_act m (a:int^2^2->P->P) xs dd
             (mgs_fun_act m a xs
               (ring_matrix_map (ring_of_int (integer_mod_ring m))
                                (g:int^2^2))
               ((f:int^2^2->P->A) h)) =
           mgs_fun_act m a xs
             (ring_matrix_map (ring_of_int (integer_mod_ring m))
                              (cohcarrier_conj_lower d g))
             (mgs_fun_act m a xs dd (f h))`)
    SUBST1_TAC THENL
     [REMOVE_THEN "rmul" (fun th ->
        MP_TAC(ISPECL [dd_t; rg_t; `(f:int^2^2->P->A) h`] th) THEN
        MP_TAC(ISPECL [rc_t; dd_t; `(f:int^2^2->P->A) h`] th)) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "g2" (fun th ->
        ACCEPT_TAC(el 2 (CONJUNCTS(MATCH_MP th
          (ASSUME (ins `(g:int^2^2) IN gam2`))))));
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [ABELIAN_GROUP_MUL_AC] th)))
    THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "cor" (MP_TAC o SPEC tw_t) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; USE_THEN "c2" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ev")) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "c1" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[cohcarrier_j_deg; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   (ins `cohcarrier_conj_lower m y IN gam1 /\
         (a:int^2^2->P->P)
           (ring_matrix_map (ring_of_int (integer_mod_ring m))
             (cohcarrier_conj_lower m y)) x0 = x0`)
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN (ins `cohcarrier_conj_lower m y IN (st1:int^2^2->bool)`)
    MP_TAC THENL
     [USE_THEN "im1" (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  USE_THEN "ev" (MP_TAC o SPEC `cohcarrier_conj_lower m y`) THEN
  ANTS_TAC THENL
   [USE_THEN "car1" (fun th -> ASM_REWRITE_TAC[th]); ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "car1" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `abelian_group(FST(ring_module (k:A ring)))` ASSUME_TAC THENL
   [REWRITE_TAC[ring_module; ABELIAN_RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `group_carrier (subgroup_generated sl (g31:int^2^2->bool)) = g31 /\
         group_carrier (subgroup_generated sl (st1:int^2^2->bool)) = st1`)
  (CONJUNCTS_THEN2 (LABEL_TAC "car31") (LABEL_TAC "carst")) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MLCOEFF_GAMMA_H_CARRIER THEN
      REWRITE_TAC[CARRIER_SUBGROUP_OF];
      MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
      USE_THEN "st1sub" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `(s2:int^2^2->bool) subgroup_of sl /\
         ((st1:int^2^2->bool) INTER s2) subgroup_of sl`)
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
      EXISTS_TAC (ins `gam1:int^2^2->bool`) THEN USE_THEN "s2sub" ACCEPT_TAC;
      DISCH_TAC THEN MATCH_MP_TAC SUBGROUP_OF_INTER THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "st1sub" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN (ins `(a:int^2^2->P->P) (group_inv gl dd) x0 = x0`)
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
     [SYM(ASSUME (ins `(a:int^2^2->P->P) dd x0 = x0`))] THEN
    MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. mlshr_jdeg_twist m d (a:int^2^2->P->P) xs (f:int^2^2->P->A) t x0 =
        f (cohcarrier_conj_upper d t) x0`
  (LABEL_TAC "twx") THENL
   [GEN_TAC THEN REWRITE_TAC[mlshr_jdeg_twist; mgs_fun_act; MLSHAP_GL_INV] THEN
    ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `!t. t IN s2
             ==> mlshr_jdeg_twist m d (a:int^2^2->P->P) xs
                   (f:int^2^2->P->A) t x0 IN ring_carrier (k:A ring)`)
  (LABEL_TAC "tv") THENL
   [X_GEN_TAC `t:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "c1" (fun th ->
      MP_TAC(MATCH_MP th (ASSUME (ins `(t:int^2^2) IN s2`)))) THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module;
                RING_ADDITIVE_GROUP; IN_CARTESIAN_PRODUCT] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (ins `group_homomorphism
          (subgroup_generated (subgroup_generated sl st1)
             ((st1:int^2^2->bool) INTER s2),
           FST(ring_module (k:A ring)))
          (\t. mlshr_jdeg_twist m d (a:int^2^2->P->P) xs
                 (f:int^2^2->P->A) t x0)`)
  ASSUME_TAC THENL
   [REMOVE_THEN "twx" (K ALL_TAC) THEN
    SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT; INTER_SUBSET] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 CONJUNCT2 SUBGROUP_GENERATED] THEN
    REWRITE_TAC[ring_module; RING_ADDITIVE_GROUP; IN_INTER; IN_ELIM_THM] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "tv" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:int^2^2`; `t':int^2^2`] THEN STRIP_TAC THEN
    USE_THEN "c2" (fun th ->
      MP_TAC(MATCH_MP th
       (CONJ (ASSUME (ins `(t:int^2^2) IN s2`))
             (ASSUME (ins `(t':int^2^2) IN s2`))))) THEN
    REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     (ins `(a:int^2^2->P->P)
             (ring_matrix_map (ring_of_int (integer_mod_ring m))
               (group_inv grp1 t)) x0 = x0`)
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [grp1_t; `xs:P->bool`; act_t; `t:int^2^2`; `x0:P`]
        GROUP_ACTION_LINV) THEN
      REWRITE_TAC[] THEN USE_THEN "car1" (fun th -> ASM_REWRITE_TAC[th]);
      ALL_TAC] THEN
    USE_THEN "actf" (fun th -> USE_THEN "car1" (fun ca ->
      REWRITE_TAC[MATCH_MP (REWRITE_RULE[ca] th)
        (ASSUME (ins `(t:int^2^2) IN gam1`))])) THEN
    REWRITE_TAC[product_module; PRODUCT_GROUP; ring_module;
                RING_ADDITIVE_GROUP] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [ins `subgroup_generated sl (g31:int^2^2->bool)`;
    ins `subgroup_generated sl (st1:int^2^2->bool)`;
    `FST(ring_module (k:A ring))`; `cohcarrier_conj_lower m`;
    ins `IMAGE (cohcarrier_conj_lower d) g32`;
    ins `(st1:int^2^2->bool) INTER s2`;
    mk_abs(`t:int^2^2`,mk_comb(mk_comb(tw_t,`t:int^2^2`),`x0:P`));
    `y:int^2^2`] MLSHAP_TRANSFER_SUM_ISOMORPHISM) THEN
  REWRITE_TAC[] THEN
  USE_THEN "car31" (fun th -> USE_THEN "carst" (fun th' ->
    REWRITE_TAC[th; th'])) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED;
              MLSHAP_TRANSFER_ELEMENT_SUBGROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `X:int^2^2->bool` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "te" (fun th ->
    MP_TAC(SPECL [`y:int^2^2`; `X:int^2^2->bool`]
     (REWRITE_RULE[LEFT_COSET_SUBGROUP_GENERATED;
                   MLSHAP_TRANSFER_ELEMENT_SUBGROUP] th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC (ins `t = group_transfer_element sl (y:int^2^2) X`) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "twx" (fun th -> REWRITE_TAC[th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MLSHAP_CONJ_LOWER_UPPER THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN (ins `(t:int^2^2) IN g31`) MP_TAC THENL
     [USE_THEN "hsub" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [subgroup_of]) THEN
      USE_THEN "car31" (fun th -> REWRITE_TAC[th; SUBSET]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; congruence_subgroup_0;
                  IN_ELIM_THM; GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW;
                  INT_POW_2] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      SPEC_TAC(`(t:int^2^2)$2$1`,`c:int`) THEN CONV_TAC INTEGER_RULE];
    UNDISCH_TAC (ins `(t:int^2^2) IN IMAGE (cohcarrier_conj_lower d) g32`)
    THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:int^2^2` (SUBST1_TAC o CONJUNCT1)) THEN
    REWRITE_TAC[cohcarrier_conj_lower; RING_MAT2_COMPONENT] THEN
    SPEC_TAC(`(z:int^2^2)$1$2`,`b:int`) THEN CONV_TAC INTEGER_RULE]);;

(* The corestriction only sees the values on s2.                             *)
let MLSHR_COR_EQ = prove
 (`!(G:K group) s2 (rr:(K->bool)->K) (M:B group#(A->B->B)) (act:K->B->B)
    (fc:K->B) fc' y.
        s2 subgroup_of G /\
        (!q. q IN {right_coset G s2 x | x | x IN group_carrier G}
             ==> rr q IN q /\ rr q IN group_carrier G) /\
        (!s. s IN s2 ==> fc s = fc' s) /\
        y IN group_carrier G
        ==> mlshr_cor G s2 rr M act fc y = mlshr_cor G s2 rr M act fc' y`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[mlshr_cor; RESTRICTION] THEN
  MATCH_MP_TAC GROUP_SUM_EQ THEN X_GEN_TAC `q:K->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC MLSHAP_SECTION_SLIP THEN ASM_REWRITE_TAC[]);;

(* The values of the twist on s2, and its naturality: an endomorphism u of   *)
(* the module of GL2(Z/m) commutes with D.                                   *)
let MLSHR_JDEG_TWIST_NATURAL = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`; `k:A ring`; `u:(P->A)->(P->A)`; `f:int^2^2->P->A`],
      mlshr_jdeg_ins
       (mk_imp(mk_conj(mlshr_ideg_hyps,
       `(f:int^2^2->P->A) IN
        crossed_homomorphisms grp2 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind /\
        group_module_homomorphism (k:A ring) gl (vm,vm)
          (mgs_fun_act m (a:int^2^2->P->P) xs,mgs_fun_act m a xs) u`),
       `!s. s IN s2
            ==> mlshr_jdeg_twist m d (a:int^2^2->P->P) xs
                  (f:int^2^2->P->A) s IN
                group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A)))) /\
                (u:(P->A)->(P->A)) (mlshr_jdeg_twist m d a xs f s) =
                mlshr_jdeg_twist m d a xs
                  (RESTRICTION (group_carrier grp2) (\s. u (f s))) s`))),
  let ins = mlshr_jdeg_ins in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 3 cs) THEN LABEL_TAC "car2" (el 7 cs) THEN
    LABEL_TAC "gmgl" (el 10 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`] MLSHR_JDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "g2" o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "g2" (fun th ->
    ASSUME_TAC(el 1 (CONJUNCTS(MATCH_MP th
      (ASSUME (ins `(g:int^2^2) IN gam2`)))))) THEN
  SUBGOAL_THEN
   (ins `(f:int^2^2->P->A) g IN
         group_carrier(FST(vm:(P->A)group#(A->(P->A)->(P->A))))`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC CROSSED_HOMOMORPHISMS_IN_CARRIER THEN
    MAP_EVERY EXISTS_TAC
     [ins `grp2:(int^2^2)group`; ins `ind:int^2^2->(P->A)->(P->A)`] THEN
    USE_THEN "car2" (fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  USE_THEN "car2" (fun th ->
    ASM_REWRITE_TAC[mlshr_jdeg_twist; RESTRICTION; th]) THEN
  CONJ_TAC THENL
   [USE_THEN "gmgl" (fun th ->
      MATCH_MP_TAC(el 1 (CONJUNCTS(MATCH_MP GROUP_MODULE_ACTION th)))) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(el 6 (CONJUNCTS
        (MATCH_MP GROUP_MODULE_HOMOMORPHISM_CLAUSES th)))) THEN
    ASM_REWRITE_TAC[]]);;

(* Hence the construction of MLSHR_JDEG_COR commutes with the endomorphisms  *)
(* of the module k[xs] of GL2(Z/m).                                          *)
let MLSHR_JDEG_COR_NATURAL = prove
 (list_mk_forall
     ([`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
       `x0:P`; `k:A ring`; `u:(P->A)->(P->A)`;
       `rr:(int^2^2->bool)->int^2^2`; `f:int^2^2->P->A`; `y:int^2^2`],
      mlshr_jdeg_ins
       (mk_imp(mk_conj(mlshr_ideg_hyps,
       `(f:int^2^2->P->A) IN
        crossed_homomorphisms grp2 (vm:(P->A)group#(A->(P->A)->(P->A)))
                              ind /\
        group_module_homomorphism (k:A ring) gl (vm,vm)
          (mgs_fun_act m (a:int^2^2->P->P) xs,mgs_fun_act m a xs) u /\
        (!q. q IN {right_coset grp1 (s2:int^2^2->bool) x | x |
                   x IN group_carrier grp1}
             ==> (rr:(int^2^2->bool)->int^2^2) q IN q /\
                 rr q IN group_carrier grp1) /\
        (y:int^2^2) IN gam1`),
       `(u:(P->A)->(P->A))
          (mlshr_cor grp1 s2 rr (vm:(P->A)group#(A->(P->A)->(P->A))) ind
             (mlshr_jdeg_twist m d (a:int^2^2->P->P) xs (f:int^2^2->P->A))
             y) =
        mlshr_cor grp1 s2 rr vm ind
          (mlshr_jdeg_twist m d a xs
             (RESTRICTION (group_carrier grp2) (\s. u (f s)))) y`))),
  let ins = mlshr_jdeg_ins in
  let twf_t = `mlshr_jdeg_twist m d (a:int^2^2->P->P) xs (f:int^2^2->P->A)`
  and twu_t = ins
   `mlshr_jdeg_twist m d (a:int^2^2->P->P) xs
      (RESTRICTION (group_carrier grp2)
         (\s. (u:(P->A)->(P->A)) ((f:int^2^2->P->A) s)))` in
  let utw_t = mk_abs(`s:int^2^2`,
    mk_comb(`u:(P->A)->(P->A)`,mk_comb(twf_t,`s:int^2^2`))) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`] MLSHR_IDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    LABEL_TAC "car1" (el 6 cs) THEN LABEL_TAC "gm1" (el 11 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`] MLSHR_JDEG_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 1 cs)) THEN
  MP_TAC(ISPECL [`N:num`; `e:num`; `d:num`; `m:num`; `xs:P->bool`;
                 `a:int^2^2->P->P`; `x0:P`; `k:A ring`; `u:(P->A)->(P->A)`;
                 `f:int^2^2->P->A`] MLSHR_JDEG_TWIST_NATURAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "tw") THEN
  REMOVE_THEN "car1" (fun th ->
    SUBGOAL_THEN (ins `(y:int^2^2) IN group_carrier grp1`) ASSUME_TAC THENL
     [ASM_REWRITE_TAC[th]; ALL_TAC]) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N:num`; `group_carrier(unit_group(integer_mod_ring N))`;
    `m:num`; ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
    ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->A)->(P->A)`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->A)->(P->A)`;
    `u:(P->A)->(P->A)`] MLCOEFF_GROUP_MODULE_HOMOMORPHISM) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; ins `grp1:(int^2^2)group`; ins `s2:int^2^2->bool`;
    `rr:(int^2^2->bool)->int^2^2`;
    ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
    ins `ind:int^2^2->(P->A)->(P->A)`; `u:(P->A)->(P->A)`; twf_t;
    `y:int^2^2`] MLSHR_COR_NATURAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "tw" (fun th ->
      ACCEPT_TAC(CONJUNCT1(MATCH_MP th (ASSUME (ins `(s:int^2^2) IN s2`)))));
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [ins `grp1:(int^2^2)group`; ins `s2:int^2^2->bool`;
    `rr:(int^2^2->bool)->int^2^2`;
    ins `vm:(P->A)group#(A->(P->A)->(P->A))`;
    ins `ind:int^2^2->(P->A)->(P->A)`; utw_t; twu_t; `y:int^2^2`]
   MLSHR_COR_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    USE_THEN "tw" (fun th ->
      ACCEPT_TAC(CONJUNCT2(MATCH_MP th (ASSUME (ins `(s:int^2^2) IN s2`)))));
    DISCH_THEN ACCEPT_TAC]);;

(* ========================================================================= *)
(* 8. THE SUM OVER AN ORBIT AND THE TRANSFER. Let a group G act transitively *)
(* on a finite set xs, x0 a point with the stabilizer st, and let f assign   *)
(* to the elements of G functions on xs with the rule of a crossed           *)
(* homomorphism, f(s t)(y) = f(s)(y) + f(t)(s^-1 y). Then                    *)
(*     the sum over xs of f(g) = the transfer from st to G of s |-> f(s)(x0) *)
(* at g: with r(X) the chosen element of a left coset X of st, the transfer  *)
(* element h = r(gX)^-1 g r(X) satisfies                                     *)
(*     f(h)(x0) = f(g)(r(gX) x0) + f(r(X))(r(X) x0) - f(r(gX))(r(gX) x0),    *)
(* and the last two terms cancel in the sum over the cosets.                 *)
(* ========================================================================= *)

(* The lemma for a function f with the pointwise rule of a crossed           *)
(* homomorphism (so that it also serves an orbit of a subgroup); the cosets  *)
(* of the stabilizer are finite in number, as the points are.                *)
let MLSHR_ORBIT_SUM_TRANSFER_POINTWISE = prove
 (`!(k:A ring) (G:K group) (xs:P->bool) (a:K->P->P) (x0:P) (f:K->P->A).
      FINITE xs /\ group_action G xs a /\ x0 IN xs /\
      (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
      (!s y. s IN group_carrier G /\ y IN xs ==> f s y IN ring_carrier k) /\
      (!s t y. s IN group_carrier G /\ t IN group_carrier G /\ y IN xs
               ==> f (group_mul G s t) y =
                   ring_add k (f s y) (f t (a (group_inv G s) y)))
      ==> FINITE {left_coset G x {t | t IN group_carrier G /\ a t x0 = x0} |
                  x | x IN group_carrier G} /\
          !g. g IN group_carrier G
              ==> ring_sum k xs (f g) =
                  group_sum (FST(ring_module k))
                    {left_coset G x {t | t IN group_carrier G /\ a t x0 = x0} |
                     x | x IN group_carrier G}
                    (\xc. f (group_transfer_element G g xc) x0)`,
  let act_tac =
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_action])
  in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tr")
     (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "coc")))))) THEN
  ABBREV_TAC `st = {t | t IN group_carrier G /\ (a:K->P->P) t x0 = x0}` THEN
  ABBREV_TAC
   `cs = {left_coset G x (st:K->bool) | x | x IN group_carrier G}` THEN
  SUBGOAL_THEN `(st:K->bool) subgroup_of G` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:K group`; `xs:P->bool`; `a:K->P->P`; `x0:P`]
      SUBGROUP_OF_GROUP_STABILIZER) THEN
    ASM_REWRITE_TAC[group_stabilizer];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN
   `!t. t IN st <=> t IN group_carrier G /\ (a:K->P->P) t x0 = x0`
  ASSUME_TAC THENL
   [EXPAND_TAC "st" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN group_carrier G ==> left_coset G x st IN cs`
  (LABEL_TAC "csin") THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* The chosen element of a coset, and the transfer elements.               *)
  SUBGOAL_THEN
   `!X. X IN cs
        ==> (@y:K. y IN X) IN group_carrier G /\
            left_coset G (@y. y IN X) st = X`
  (LABEL_TAC "rep") THENL
   [EXPAND_TAC "cs" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `st:K->bool`; `x:K`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g X. g IN group_carrier G /\ X IN cs
          ==> left_coset G g X IN cs /\
              group_transfer_element G g X IN group_carrier G /\
              (a:K->P->P) (group_transfer_element G g X) x0 = x0 /\
              group_mul G (@y. y IN left_coset G g X)
                          (group_transfer_element G g X) =
              group_mul G g (@y:K. y IN X)`
  (LABEL_TAC "te") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `st:K->bool`; `g:K`; `X:K->bool`]
      GROUP_TRANSFER_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* The point of a coset.                                                   *)
  SUBGOAL_THEN `!X. X IN cs ==> (a:K->P->P) (@y. y IN X) x0 IN xs`
  (LABEL_TAC "ptin") THENL
   [REPEAT STRIP_TAC THEN act_tac THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!g X. g IN group_carrier G /\ X IN cs
          ==> (a:K->P->P) (@y. y IN left_coset G g X) x0 =
              a g (a (@y. y IN X) x0)`
  (LABEL_TAC "ptg") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "te" (MP_TAC o SPECL [`g:K`; `X:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "rep" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "rep" (MP_TAC o SPEC `left_coset G g (X:K->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`G:K group`; `xs:P->bool`; `a:K->P->P`;
                   `@y:K. y IN left_coset G g X`;
                   `group_transfer_element G g (X:K->bool)`; `x0:P`]
      GROUP_ACTION_MUL) THEN
    MP_TAC(ISPECL [`G:K group`; `xs:P->bool`; `a:K->P->P`; `g:K`;
                   `@y:K. y IN X`; `x0:P`] GROUP_ACTION_MUL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* The cosets correspond to the points.                                    *)
  SUBGOAL_THEN
   `!X Y. X IN cs /\ Y IN cs /\
          (a:K->P->P) (@y. y IN X) x0 = a (@y. y IN Y) x0
          ==> X = Y`
  (LABEL_TAC "ptinj") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "rep" (MP_TAC o SPEC `Y:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `r = @y:K. y IN X` THEN ABBREV_TAC `s = @y:K. y IN Y` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`G:K group`; `st:K->bool`; `r:K`; `s:K`]
      LEFT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    MP_TAC(ISPECL [`G:K group`; `xs:P->bool`; `a:K->P->P`;
                   `group_inv G (r:K)`; `s:K`; `x0:P`] GROUP_ACTION_MUL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_THEN `(a:K->P->P) r x0 = a s x0` (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\X. (a:K->P->P) (@y. y IN X) x0) cs = xs`
  (LABEL_TAC "ptim") THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "ptin" ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `y:P` THEN DISCH_TAC THEN
    USE_THEN "tr" (MP_TAC o SPEC `y:P`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:K`
      (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
    EXISTS_TAC `left_coset G (t:K) st` THEN
    USE_THEN "csin" (fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`G:K group`; `st:K->bool`; `t:K`]
      LEFT_COSET_REPRESENTATIVE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `r = @y:K. y IN left_coset G t st` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `st:K->bool`; `r:K`; `t:K`]
      IN_LEFT_COSET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`G:K group`; `xs:P->bool`; `a:K->P->P`;
                   `group_inv G (t:K)`; `r:K`; `x0:P`] GROUP_ACTION_MUL) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    MATCH_MP_TAC GROUP_ACTION_RINV THEN EXISTS_TAC `xs:P->bool` THEN
    ASM_REWRITE_TAC[] THEN act_tac THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (cs:(K->bool)->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\X. (a:K->P->P) (@y. y IN X) x0`;
                   `cs:(K->bool)->bool`] FINITE_IMAGE_INJ_EQ) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [USE_THEN "ptinj" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ptim" (fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* The sum, for a fixed g.                                                 *)
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN REWRITE_TAC[ring_module; FST] THEN
  ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP] THEN
  SUBGOAL_THEN
   `!X. X IN cs
        ==> (@y:K. y IN X) IN group_carrier G /\
            (a:K->P->P) (@y. y IN X) x0 IN xs /\
            a g (a (@y. y IN X) x0) IN xs /\
            (@y. y IN left_coset G g X) IN group_carrier G /\
            a (@y. y IN left_coset G g X) x0 IN xs /\
            group_transfer_element G g X IN group_carrier G`
  (LABEL_TAC "pts") THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    USE_THEN "te" (MP_TAC o SPECL [`g:K`; `X:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[] THEN act_tac THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The sum over xs as a sum over the cosets.                               *)
  SUBGOAL_THEN
   `ring_sum k xs ((f:K->P->A) g) =
    ring_sum k cs (\X. f g (a g ((a:K->P->P) (@y. y IN X) x0)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `\X. (a:K->P->P) (@y. y IN X) x0`;
      `(f:K->P->A) g o (a:K->P->P) g`; `cs:(K->bool)->bool`]
     RING_SUM_IMAGE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL [USE_THEN "ptinj" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ptim" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(a:K->P->P) g`; `(f:K->P->A) g`; `xs:P->bool`]
     RING_SUM_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`G:K group`; `xs:P->bool`; `a:K->P->P`; `g:K`; `x:P`]
        GROUP_ACTION_LINV) THEN
      MP_TAC(ISPECL [`G:K group`; `xs:P->bool`; `a:K->P->P`; `g:K`; `y:P`]
        GROUP_ACTION_LINV) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE ((a:K->P->P) g) xs = xs` SUBST1_TAC THENL
     [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        act_tac THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; IN_IMAGE] THEN
        X_GEN_TAC `y:P` THEN DISCH_TAC THEN
        EXISTS_TAC `(a:K->P->P) (group_inv G g) y` THEN CONJ_TAC THENL
         [CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_ACTION_RINV THEN
          EXISTS_TAC `xs:P->bool` THEN ASM_REWRITE_TAC[];
          act_tac THEN ASM_SIMP_TAC[GROUP_INV]]];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  (* The rule of f at g r(X) = r(gX) h, at the point of gX.                  *)
  SUBGOAL_THEN
   `!X. X IN cs
        ==> ring_add k ((f:K->P->A) (group_transfer_element G g X) x0)
                       (f (@y. y IN left_coset G g X)
                          ((a:K->P->P) (@y. y IN left_coset G g X) x0)) =
            ring_add k (f g (a g (a (@y. y IN X) x0)))
                       (f (@y. y IN X) (a (@y. y IN X) x0))`
  (LABEL_TAC "term") THENL
   [X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN
    USE_THEN "te" (MP_TAC o SPECL [`g:K`; `X:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "pts" (MP_TAC o SPEC `X:K->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "ptg" (MP_TAC o SPECL [`g:K`; `X:K->bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ABBREV_TAC `r = @y:K. y IN X` THEN
    ABBREV_TAC `r' = @y:K. y IN left_coset G g X` THEN
    ABBREV_TAC `h = group_transfer_element G g (X:K->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `p = (a:K->P->P) g (a r x0)` THEN
    SUBGOAL_THEN
     `(a:K->P->P) (group_inv G g) p = a r x0 /\ a (group_inv G r') p = x0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "p" THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
        EXISTS_TAC `xs:P->bool` THEN ASM_REWRITE_TAC[];
        UNDISCH_THEN `(a:K->P->P) r' x0 = p` (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC GROUP_ACTION_LINV THEN EXISTS_TAC `xs:P->bool` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REMOVE_THEN "coc" (fun th ->
      MP_TAC(SPECL [`r':K`; `h:K`; `p:P`] th) THEN
      MP_TAC(SPECL [`g:K`; `r:K`; `p:P`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* The translation by g permutes the cosets.                               *)
  SUBGOAL_THEN
   `!X Y. X IN cs /\ Y IN cs /\
          left_coset (G:K group) g X = left_coset G g Y
          ==> X = Y`
  (LABEL_TAC "cinj") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ptinj" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(a:K->P->P) g (a (@y. y IN X) x0) = a g (a (@y. y IN Y) x0)`
    ASSUME_TAC THENL
     [REMOVE_THEN "ptg" (fun th ->
        MP_TAC(SPECL [`g:K`; `X:K->bool`] th) THEN
        MP_TAC(SPECL [`g:K`; `Y:K->bool`] th)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(a:K->P->P) (group_inv G g) (a g (a (@y. y IN X) x0)) =
      a (@y. y IN X) x0 /\
      a (group_inv G g) (a g (a (@y. y IN Y) x0)) = a (@y. y IN Y) x0`
    (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THENL
     [CONJ_TAC THEN MATCH_MP_TAC GROUP_ACTION_LINV THEN
      EXISTS_TAC `xs:P->bool` THEN ASM_SIMP_TAC[];
      AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum k cs
     (\X. (f:K->P->A) (@y. y IN left_coset G g X)
            ((a:K->P->P) (@y. y IN left_coset G g X) x0)) =
    ring_sum k cs (\X. f (@y. y IN X) (a (@y. y IN X) x0))`
  (LABEL_TAC "shift") THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `left_coset (G:K group) g`;
      `\X. (f:K->P->A) (@y. y IN X) ((a:K->P->P) (@y. y IN X) x0)`;
      `cs:(K->bool)->bool`] RING_SUM_IMAGE) THEN
    ANTS_TAC THENL [USE_THEN "cinj" ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (left_coset (G:K group) g) cs = cs` SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "cinj" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  (* The sum of the rule over the cosets.                                    *)
  (let tA = `\X:K->bool. (f:K->P->A) (group_transfer_element G g X) (x0:P)`
   and tB = `\X:K->bool. (f:K->P->A) (@y. y IN left_coset G g X)
                           ((a:K->P->P) (@y. y IN left_coset G g X) x0)`
   and tC = `\X:K->bool. (f:K->P->A) g (a g ((a:K->P->P) (@y. y IN X) x0))`
   and tD = `\X:K->bool. (f:K->P->A) (@y. y IN X)
                           ((a:K->P->P) (@y. y IN X) x0)` in
   let sum t = mk_comb(`ring_sum (k:A ring) (cs:(K->bool)->bool)`,t) in
   MP_TAC(BETA_RULE(ISPECL [`k:A ring`; tA; tB; `cs:(K->bool)->bool`]
     RING_SUM_ADD)) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
     DISCH_THEN(LABEL_TAC "eAB")] THEN
   MP_TAC(BETA_RULE(ISPECL [`k:A ring`; tC; tD; `cs:(K->bool)->bool`]
     RING_SUM_ADD)) THEN
   ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[];
     DISCH_THEN(LABEL_TAC "eCD")] THEN
   MP_TAC(ISPECL [`k:A ring`; sum tC; sum tA; sum tD] RING_ADD_RCANCEL) THEN
   REWRITE_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   USE_THEN "eCD" (SUBST1_TAC o SYM) THEN
   USE_THEN "shift" (fun th ->
     GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [SYM th]) THEN
   USE_THEN "eAB" (SUBST1_TAC o SYM) THEN
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ THEN
   X_GEN_TAC `X:K->bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
   USE_THEN "term" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

(* THE LEMMA for a crossed homomorphism with values in the functions on a    *)
(* finite set with a transitive action.                                      *)
let MLSHR_ORBIT_SUM_TRANSFER = prove
 (`!k:A ring. !G:G group. !xs:P->bool. !a:G->P->P. !x0:P.
   !act:G->(P->A)->(P->A). !fc:G->P->A. !g:G.
        group_action G xs a /\ FINITE xs /\ x0 IN xs /\
        (!y. y IN xs ==> ?t. t IN group_carrier G /\ a t x0 = y) /\
        (!gg f. gg IN group_carrier G
                ==> act gg f =
                    RESTRICTION xs (\y. f (a (group_inv G gg) y))) /\
        fc IN crossed_homomorphisms G
                (product_module xs (\y:P. ring_module k)) act /\
        g IN group_carrier G
        ==> ring_sum k xs (fc g) =
            group_sum (FST(ring_module k))
              {left_coset G x {t | t IN group_carrier G /\ a t x0 = x0} | x |
               x IN group_carrier G}
              (\xc. fc (group_transfer_element G g xc) x0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `G:G group`; `xs:P->bool`; `a:G->P->P`;
                 `act:G->(P->A)->(P->A)`; `fc:G->P->A`]
    MLSHR_PERM_CROSSED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `G:G group`; `xs:P->bool`; `a:G->P->P`; `x0:P`;
                 `fc:G->P->A`] MLSHR_ORBIT_SUM_TRANSFER_POINTWISE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN FIRST_ASSUM ACCEPT_TAC]);;

the_interface := ml_aut_shapiro_recipes_saved_interface;;
type_invention_error := ml_aut_shapiro_recipes_saved_tie;;
