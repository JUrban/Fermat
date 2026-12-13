(* ========================================================================= *)
(* The curve with transcendental j over K(j): the Galois group of an         *)
(* algebraic closure acts transitively on the points of exact order M (M     *)
(* invertible in the algebraically closed field K).                          *)
(*                                                                           *)
(* The M-torsion has a basis P1, P2 on which one automorphism acts as        *)
(* eps (1 1; 0 1) (the monodromy at the cusp, FLT/mg_mod_generic.ml).        *)
(* In the coordinates of this basis the orbit of P1 is a set of integer      *)
(* vectors modulo M stable under the matrices of the Galois group, so the    *)
(* orbit argument of FLT/mg_mod_transvection.ml applies as soon as any       *)
(* point of order M can be carried into the cyclic group of any other one.   *)
(*                                                                           *)
(* Numeral priorities: complex, real, num, int from the top, pinned after    *)
(* the needs line; the interface is restored at the end.                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "FLT/mg_mod_generic.ml";;
prioritize_int();; prioritize_real();;
prioritize_complex();; prioritize_num();;
type_invention_error := false;;
needs "FLT/modcurve_phigen.ml";;
type_invention_error := false;;
needs "FLT/modcurve_tateslots.ml";;
type_invention_error := false;;
needs "FLT/xhdrdiamondfrob.ml";;
type_invention_error := false;;
needs "FLT/mg_dia_field_x0.ml";;
type_invention_error := false;;
needs "FLT/mg_cyclic_roots_end.ml";;
type_invention_error := false;;
needs "FLT/mg_modpoly_irreducible_ratfunc.ml";;

let mg_mod_transitive_saved_interface = !the_interface;;
let mg_mod_transitive_saved_tie = !type_invention_error;;
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integer combinations of two elements p, q of an abelian group; when p     *)
(* and q are killed by M, are independent modulo M and the elements          *)
(* killed by M number M^2, every element killed by M is a combination,       *)
(* uniquely modulo M.                                                        *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_ZPOW_COMBINATIONS = prove
 (`!G (p:A) q.
      abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G
      ==> (!x y. group_mul G (group_zpow G p x) (group_zpow G q y) IN
                 group_carrier G) /\
          (!x y x' y'.
              group_mul G
               (group_mul G (group_zpow G p x) (group_zpow G q y))
               (group_mul G (group_zpow G p x') (group_zpow G q y')) =
              group_mul G (group_zpow G p (x + x'))
                          (group_zpow G q (y + y'))) /\
          (!x y n.
              group_zpow G
               (group_mul G (group_zpow G p x) (group_zpow G q y)) n =
              group_mul G (group_zpow G p (x * n))
                          (group_zpow G q (y * n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL; GROUP_ZPOW];
    ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
    MATCH_MP_TAC ABELIAN_GROUP_MUL_MUL_SWAP THEN
    ASM_SIMP_TAC[GROUP_ZPOW];
    ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_ZPOW_MUL]]);;

let ABELIAN_GROUP_TORSION_BASIS = prove
 (`!G (p:A) q M.
      abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G /\
      ~(M = 0) /\
      group_pow G p M = group_id G /\ group_pow G q M = group_id G /\
      (!a b. group_mul G (group_zpow G p a) (group_zpow G q b) = group_id G
             ==> (&M:int) divides a /\ (&M:int) divides b) /\
      FINITE {x | x IN group_carrier G /\ group_pow G x M = group_id G} /\
      CARD {x | x IN group_carrier G /\ group_pow G x M = group_id G} =
      M EXP 2
      ==> (!x y x' y'.
             group_mul G (group_zpow G p x) (group_zpow G q y) =
             group_mul G (group_zpow G p x') (group_zpow G q y') <=>
             (x == x') (mod &M) /\ (y == y') (mod &M)) /\
          (!z. z IN group_carrier G /\ group_pow G z M = group_id G
               ==> ?x y. z = group_mul G (group_zpow G p x)
                                         (group_zpow G q y)) /\
          group_element_order G p = M /\ group_element_order G q = M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5;7;8]) THEN
    LABEL_TAC "ind" (el 6 l)) THEN
  MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`]
    ABELIAN_GROUP_ZPOW_COMBINATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin")
   (CONJUNCTS_THEN2 (LABEL_TAC "cadd") (LABEL_TAC "cpow"))) THEN
  SUBGOAL_THEN
   `!x x'. (x == x') (mod &M)
           ==> group_zpow G (p:A) x = group_zpow G p x' /\
               group_zpow G (q:A) x = group_zpow G q x'`
   (LABEL_TAC "shift") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
    DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
    SUBGOAL_THEN `x:int = x' + &M * d` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_ADD; GROUP_ZPOW_MUL; GROUP_ZPOW_POW;
                 GEN_ALL GROUP_ZPOW_ID; GROUP_MUL_RID; GROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y x' y'.
       group_mul G (group_zpow G (p:A) x) (group_zpow G q y) =
       group_mul G (group_zpow G p x') (group_zpow G q y') <=>
       (x == x') (mod &M) /\ (y == y') (mod &M)`
   (LABEL_TAC "ceq") THENL
   [REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `(&M:int) divides (x - x') /\ (&M:int) divides (y - y')`
      MP_TAC THENL [ALL_TAC; CONV_TAC INTEGER_RULE] THEN
      USE_THEN "ind" MATCH_MP_TAC THEN
      MP_TAC(ISPECL
       [`G:A group`;
        `group_mul G (group_zpow G (p:A) x') (group_zpow G q y')`;
        `group_mul G (group_zpow G (p:A) (x - x'))
                     (group_zpow G q (y - y'))`;
        `group_id G:A`] GROUP_MUL_LCANCEL) THEN
      ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[INT_ARITH `!a b:int. b + (a - b) = a`];
      DISCH_THEN(CONJUNCTS_THEN2
       (fun t1 -> USE_THEN "shift" (fun s ->
          SUBST1_TAC(CONJUNCT1(MATCH_MP s t1))))
       (fun t2 -> USE_THEN "shift" (fun s ->
          SUBST1_TAC(CONJUNCT2(MATCH_MP s t2))))) THEN
      REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_element_order G (p:A) = M /\ group_element_order G (q:A) = M`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REWRITE_TAC[GSYM DIVIDES_ANTISYM] THEN
    ASM_SIMP_TAC[GSYM GROUP_POW_EQ_ID] THEN REWRITE_TAC[num_divides] THENL
     [USE_THEN "ind" (MP_TAC o SPECL
       [`&(group_element_order G (p:A)):int`; `&0:int`]);
      USE_THEN "ind" (MP_TAC o SPECL
       [`&0:int`; `&(group_element_order G (q:A)):int`])] THEN
    (ANTS_TAC THENL
      [ASM_SIMP_TAC[GROUP_ZPOW_POW; GROUP_ZPOW_0; GROUP_POW_ELEMENT_ORDER;
                    GROUP_MUL_LID; GROUP_ID];
       SIMP_TAC[]]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tt = {x:A | x IN group_carrier G /\ group_pow G x M = group_id G}` THEN
  SUBGOAL_THEN
   `IMAGE (\(i,j). group_mul G (group_zpow G (p:A) (&i))
                               (group_zpow G q (&j)))
          ({i | i < M} CROSS {j | j < M}) = tt`
  MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "tt" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS;
                  IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
      SUBGOAL_THEN
       `group_id G:A =
        group_mul G (group_zpow G p (&0)) (group_zpow G q (&0))`
      SUBST1_TAC THENL
       [SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE;
      TRANS_TAC EQ_TRANS
       `CARD({i:num | i < M} CROSS {j:num | j < M})` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CARD_IMAGE_INJ THEN
        SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT] THEN
        ASM_REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ;
                        GSYM num_congruent] THEN
        MESON_TAC[CONG_IMP_EQ];
        SIMP_TAC[CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; EXP_2]]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SET_RULE
   `IMAGE (f:C->D) s = t ==> !z. z IN t ==> ?a. a IN s /\ z = f a`)) THEN
  EXPAND_TAC "tt" THEN
  REWRITE_TAC[IN_ELIM_THM; EXISTS_PAIR_THM; IN_CROSS] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The map on points of the identity and of the inverse of a permutation.    *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_I = prove
 (`!P:(A#A)option. ec_map I P = P`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; I_THM]);;

let EC_MAP_INVERSES = prove
 (`!(f:A->A) s P.
        f permutes s
        ==> ec_map f (ec_map (inverse f) P) = P /\
            ec_map (inverse f) (ec_map f P) = P`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map]);;

(* ------------------------------------------------------------------------- *)
(* The values of the univariate polynomial with a given coefficient          *)
(* sequence that vanishes beyond n.                                          *)
(* ------------------------------------------------------------------------- *)

let POLY_EXTEND_OF_COEFFS = prove
 (`!(r:A ring) (r':B ring) (h:A->B) x (f:num->A) n.
        ring_homomorphism (r,r') h /\ x IN ring_carrier r' /\
        (!d. f d IN ring_carrier r) /\ (!d. n < d ==> f d = ring_0 r)
        ==> poly_extend (r,r') h (\v:1. x) (\u:1->num. f (u one)) =
            ring_sum r' (0..n)
             (\i. ring_mul r' (h (f i)) (ring_pow r' x i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `f:num->A`; `n:num`] POLY_RING_OF_COEFFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r':B ring`; `h:A->B`; `\v:1. (x:B)`;
    `\u:1->num. (f:num->A) (u one)`; `n:num`]
   POLY_EXTEND_UNIVARIATE_LE) THEN
  ASM_REWRITE_TAC[]);;

let POLY_EVAL_OF_COEFFS = prove
 (`!(r:A ring) x (f:num->A) n.
        x IN ring_carrier r /\
        (!d. f d IN ring_carrier r) /\ (!d. n < d ==> f d = ring_0 r)
        ==> poly_eval r (\u:1->num. f (u one)) x =
            ring_sum r (0..n) (\i. ring_mul r (f i) (ring_pow r x i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[poly_eval; poly_evaluate] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `r:A ring`; `I:A->A`; `x:A`; `f:num->A`; `n:num`]
   POLY_EXTEND_OF_COEFFS) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_I; I_THM]);;

(* ------------------------------------------------------------------------- *)
(* The orbit argument for a set of automorphisms of an abelian group G whose *)
(* M-torsion has a basis p, q: when the set is closed under composition and  *)
(* inverses, contains a map acting on the basis as eps (1 1; 0 1), and can   *)
(* carry any element of order M into the cyclic group of any other one, it   *)
(* is transitive on the elements of order M.                                 *)
(* ------------------------------------------------------------------------- *)

let MGTR_TRANSITIVE_OF_LINES = prove
 (`!G (gal:(A->A)->bool) (p:A) q M.
      abelian_group G /\ p IN group_carrier G /\ q IN group_carrier G /\
      ~(M = 0) /\
      group_pow G p M = group_id G /\ group_pow G q M = group_id G /\
      (!a b. group_mul G (group_zpow G p a) (group_zpow G q b) = group_id G
             ==> (&M:int) divides a /\ (&M:int) divides b) /\
      FINITE {x | x IN group_carrier G /\ group_pow G x M = group_id G} /\
      CARD {x | x IN group_carrier G /\ group_pow G x M = group_id G} =
      M EXP 2 /\
      (!f. f IN gal ==> group_homomorphism (G,G) f) /\
      (?f. f IN gal /\ !x. x IN group_carrier G ==> f x = x) /\
      (!f f'. f IN gal /\ f' IN gal
              ==> ?h. h IN gal /\
                      !x. x IN group_carrier G ==> h x = f (f' x)) /\
      (!f. f IN gal
           ==> ?f'. f' IN gal /\
                    !x. x IN group_carrier G
                        ==> f (f' x) = x /\ f' (f x) = x) /\
      (?f eps. f IN gal /\ (eps = &1 \/ eps = -- &1) /\
               f p = group_zpow G p eps /\
               f q = group_zpow G (group_mul G p q) eps) /\
      (!x y. x IN group_carrier G /\ y IN group_carrier G /\
             group_element_order G x = M /\ group_element_order G y = M
             ==> ?f n. f IN gal /\ f x = group_zpow G y n)
      ==> !x y. x IN group_carrier G /\ y IN group_carrier G /\
                group_element_order G x = M /\ group_element_order G y = M
                ==> ?f. f IN gal /\ f x = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (map (fun i -> el i l) [0;1;2;3;4;5]) THEN
    MP_TAC(MATCH_MP ABELIAN_GROUP_TORSION_BASIS
     (end_itlist CONJ (map (fun i -> el i l) [0;1;2;3;4;5;6;7;8]))) THEN
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i l))
     ["hom",9; "one",10; "cmp",11; "inv",12; "mono",13; "lines",14]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ceq")
   (CONJUNCTS_THEN2 (LABEL_TAC "span") STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`G:A group`; `p:A`; `q:A`]
    ABELIAN_GROUP_ZPOW_COMBINATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cin")
   (CONJUNCTS_THEN2 (LABEL_TAC "cadd") (LABEL_TAC "cpow"))) THEN
  SUBGOAL_THEN
   `group_mul G (group_zpow G p (&1)) (group_zpow G q (&0)) = (p:A) /\
    group_mul G (group_zpow G p (&0)) (group_zpow G q (&1)) = (q:A)`
   (CONJUNCTS_THEN2 (LABEL_TAC "p10") (LABEL_TAC "q01")) THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_1; GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y. group_mul G (group_zpow G p x) (group_zpow G q y) = (p:A) <=>
           (x == &1) (mod &M) /\ (y == &0) (mod &M)) /\
    (!x y. group_mul G (group_zpow G p x) (group_zpow G q y) = (q:A) <=>
           (x == &0) (mod &M) /\ (y == &1) (mod &M))`
   (CONJUNCTS_THEN2 (LABEL_TAC "ceqp") (LABEL_TAC "ceqq")) THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [USE_THEN "p10" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]);
      USE_THEN "q01" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th])] THEN
    USE_THEN "ceq" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f a b c d x y.
        f IN gal /\
        f p = group_mul G (group_zpow G p a) (group_zpow G q c) /\
        f q = group_mul G (group_zpow G p b) (group_zpow G q d)
        ==> (f:A->A) (group_mul G (group_zpow G p x) (group_zpow G q y)) =
            group_mul G (group_zpow G p (a * x + b * y))
                        (group_zpow G q (c * x + d * y))`
   (LABEL_TAC "act") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "hom" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    MP_TAC(ISPECL
     [`G:A group`; `G:A group`; `f:A->A`; `p:A`; `q:A`; `x:int`; `y:int`]
     GROUP_HOMOMORPHISM_MUL_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "cpow" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "cadd" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:A->A.
        f IN gal
        ==> (?x y. f p = group_mul G (group_zpow G p x) (group_zpow G q y)) /\
            (?x y. f q = group_mul G (group_zpow G p x) (group_zpow G q y))`
   (LABEL_TAC "crd") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "hom" (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th)) THEN
    CONJ_TAC THEN USE_THEN "span" MATCH_MP_TAC THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&M:int`;
    `\a b c d. ?f:A->A.
        f IN gal /\
        f p = group_mul G (group_zpow G p a) (group_zpow G q c) /\
        f q = group_mul G (group_zpow G p b) (group_zpow G q d)`;
    `\x y. ?f:A->A.
        f IN gal /\
        f p = group_mul G (group_zpow G p x) (group_zpow G q y)`]
   MGTV_ORBIT_LEMMA) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_OF_NUM_EQ];
      USE_THEN "one" (X_CHOOSE_THEN `f1:A->A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `f1:A->A` THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "ceq" (fun c ->
        SUBST1_TAC(GEN_REWRITE_RULE I [GSYM c] th))) THEN
      REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `f1:A->A` STRIP_ASSUME_TAC) THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `f2:A->A` STRIP_ASSUME_TAC) THEN
      USE_THEN "cmp" (MP_TAC o SPECL [`f1:A->A`; `f2:A->A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:A->A` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `p:A`)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      USE_THEN "act" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REPEAT GEN_TAC THEN
      DISCH_THEN(X_CHOOSE_THEN `f1:A->A` STRIP_ASSUME_TAC) THEN
      USE_THEN "inv" (MP_TAC o SPEC `f1:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f2:A->A`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "f12"))) THEN
      USE_THEN "crd" (MP_TAC o SPEC `f2:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (X_CHOOSE_THEN `a':int` (X_CHOOSE_TAC `c':int`))
       (X_CHOOSE_THEN `b':int` (X_CHOOSE_TAC `d':int`))) THEN
      MAP_EVERY EXISTS_TAC [`a':int`; `b':int`; `c':int`; `d':int`] THEN
      CONJ_TAC THENL
       [EXISTS_TAC `f2:A->A` THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(!x y. (f1:A->A)
                (group_mul G (group_zpow G p x) (group_zpow G q y)) =
               group_mul G (group_zpow G p (a * x + b * y))
                           (group_zpow G q (c * x + d * y))) /\
        (!x y. (f2:A->A)
                (group_mul G (group_zpow G p x) (group_zpow G q y)) =
               group_mul G (group_zpow G p (a' * x + b' * y))
                           (group_zpow G q (c' * x + d' * y)))`
       (CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "a2")) THENL
       [CONJ_TAC THEN REPEAT GEN_TAC THEN USE_THEN "act" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      REMOVE_THEN "f12" (fun th ->
        MP_TAC(CONJ (SPEC `p:A` th) (SPEC `q:A` th))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "mono" (X_CHOOSE_THEN `f1:A->A` (X_CHOOSE_THEN `eps:int`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `eps:int` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `f1:A->A` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW_0; GROUP_MUL_RID;
                   GROUP_ZPOW] THEN
      CONV_TAC INTEGER_RULE;
      USE_THEN "lines" (MP_TAC o SPECL [`p:A`; `q:A`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `f1:A->A`
       (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC)) THEN
      USE_THEN "crd" (MP_TAC o SPEC `f1:A->A`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_TAC `d:int`)) THEN
      MAP_EVERY EXISTS_TAC [`n:int`; `b:int`; `d:int`] THEN
      EXISTS_TAC `f1:A->A` THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ZPOW];
        FIRST_ASSUM ACCEPT_TAC]];
    DISCH_THEN(LABEL_TAC "orb")] THEN
  SUBGOAL_THEN
   `!z:A. z IN group_carrier G /\ group_element_order G z = M
          ==> ?f:A->A. f IN gal /\ f p = z`
   (LABEL_TAC "reach") THENL
   [X_GEN_TAC `z:A` THEN STRIP_TAC THEN
    USE_THEN "span" (MP_TAC o SPEC `z:A`) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `z:A`] GROUP_POW_ELEMENT_ORDER) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
      SUBST_ALL_TAC)) THEN
    USE_THEN "lines" (MP_TAC o SPECL
     [`p:A`;
      `group_mul G (group_zpow G (p:A) x) (group_zpow G q y)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `f1:A->A`
     (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC)) THEN
    USE_THEN "crd" (MP_TAC o SPEC `f1:A->A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:int` (X_CHOOSE_TAC `d:int`)) THEN
    USE_THEN "orb" (MP_TAC o SPECL
     [`x * n:int`; `b:int`; `y * n:int`; `d:int`; `n:int`; `x:int`;
      `y:int`]) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; CONV_TAC INTEGER_RULE] THEN
    EXISTS_TAC `f1:A->A` THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cpow" (fun th -> REWRITE_TAC[GSYM th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  USE_THEN "reach" (MP_TAC o SPEC `x:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:A->A` STRIP_ASSUME_TAC) THEN
  USE_THEN "reach" (MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:A->A` STRIP_ASSUME_TAC) THEN
  USE_THEN "inv" (MP_TAC o SPEC `f1:A->A`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f3:A->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `p:A`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "cmp" (MP_TAC o SPECL [`f2:A->A`; `f3:A->A`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:A->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:A`)) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The modular polynomial of level N, read with coefficients in kf = k0(j)   *)
(* for j transcendental over k0 (N invertible in k0), is irreducible: the    *)
(* statement over the rational function field carried along X |-> j.         *)
(* ------------------------------------------------------------------------- *)

let MGTR_MODULAR_POLYNOMIAL_IRREDUCIBLE = prove
 (`!(k0:A ring) N (c:num->num->int) m (kf:B ring) (i1:A->B) jv.
        field k0 /\ ~(N = 0) /\ ~(ring_of_num k0 N = ring_0 k0) /\
        (!a b. m < a \/ m < b ==> c a b = &0) /\
        (!b. c (dedekind_psi N) b = if b = 0 then &1 else &0) /\
        (!a b. dedekind_psi N < a ==> c a b = &0) /\
        laurent_zpoly2 rational_field c m (modular_jq rational_field)
          (laurent_qexpand rational_field N (modular_jq rational_field)) =
        ring_0 (laurent_field rational_field) /\
        field kf /\ ring_homomorphism (k0,kf) i1 /\
        transcendental_over (k0,kf) i1 jv /\
        subfield_generated kf (jv INSERT IMAGE i1 (ring_carrier k0)) = kf
        ==> ring_irreducible (poly_ring kf (:1))
             (\v:1->num.
                ring_sum kf (0..m)
                 (\b. ring_mul kf (ring_of_int kf (c (v one) b))
                                  (ring_pow kf jv b)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(jv:B) IN ring_carrier kf` ASSUME_TAC THENL
   [ASM_MESON_TAC[transcendental_over]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `N:num`; `c:num->num->int`; `m:num`]
    MODULAR_POLYNOMIAL_DATA_IRREDUCIBLE_MAP_RATFUNC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k0:A ring`; `kf:B ring`; `i1:A->B`; `jv:B`]
    RATFUNC_SUBFIELD_ISOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[field_extension] THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ASM_REWRITE_TAC[o_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `gi:(((1->num)->A)#((1->num)->A)->bool)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "gc") (LABEL_TAC "gx")))) THEN
  ASSUME_TAC(el 6 (CONJUNCTS
   (MATCH_MP RATFUNC_BASICS (ASSUME `field (k0:A ring)`)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`fraction_ring (poly_ring (k0:A ring) (:1))`; `kf:B ring`;
    `gi:(((1->num)->A)#((1->num)->A)->bool)->B`; `(:1)`]
   RING_ISOMORPHISM_POLY_RINGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] RING_IRREDUCIBLE_ISOMORPHIC_IMAGE_EQ)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\v:1->num.
       ring_fractionate (poly_ring (k0:A ring) (:1))
        {y | ring_regular (poly_ring k0 (:1)) y}
        (\u:1->num. ring_of_int k0 (c (v one) (u one)))`) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_irreducible]) THEN
    SIMP_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `v:1->num` THEN
  SUBGOAL_THEN
   `(\u:1->num. ring_of_int (k0:A ring) (c ((v:1->num) one) (u one))) IN
    ring_carrier (poly_ring k0 (:1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k0:A ring`; `\b:num. ring_of_int (k0:A ring) (c ((v:1->num) one) b)`;
      `m:num`] POLY_RING_OF_COEFFS) THEN
    ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism (poly_ring (k0:A ring) (:1),kf:B ring)
     (gi o ring_fractionate (poly_ring k0 (:1))
            {y | ring_regular (poly_ring k0 (:1)) y}) /\
    (!i:1. gi (ring_fractionate (poly_ring k0 (:1))
                {y | ring_regular (poly_ring k0 (:1)) y}
                (poly_var k0 i)) = jv)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `fraction_ring (poly_ring (k0:A ring) (:1))` THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `i:1` THEN SUBST1_TAC(ISPEC `i:1` one) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `kf:B ring`; `(:1)`; `i1:A->B`; `\w:1. (jv:B)`;
    `(gi:(((1->num)->A)#((1->num)->A)->bool)->B) o
     ring_fractionate (poly_ring (k0:A ring) (:1))
      {y | ring_regular (poly_ring k0 (:1)) y}`;
    `\u:1->num. ring_of_int (k0:A ring) (c ((v:1->num) one) (u one))`]
   POLY_EXTEND_UNIQUE) THEN
  ASM_REWRITE_TAC[o_THM; IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `kf:B ring`; `i1:A->B`; `jv:B`;
    `\b:num. ring_of_int (k0:A ring) (c ((v:1->num) one) b)`; `m:num`]
   POLY_EXTEND_OF_COEFFS) THEN
  ASM_SIMP_TAC[RING_OF_INT; RING_OF_INT_0] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
   (ASSUME `ring_homomorphism (k0:A ring,kf:B ring) i1`)]);;

(* ------------------------------------------------------------------------- *)
(* The curve over an algebraic closure om of kf: the group of points, its    *)
(* M-torsion (M invertible), and the action of the Galois group on it.       *)
(* ------------------------------------------------------------------------- *)

let MGTR_CURVE_BASICS = prove
 (`!(kf:B ring) (om:C ring) (i2:B->C) a1 a2 a3 a4 a6 M.
        field kf /\ algebraic_extension (kf,om) i2 /\
        algebraically_closed_field om /\
        a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
        a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
        a6 IN ring_carrier kf /\
        ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
        ~(ring_of_num kf M = ring_0 kf)
        ==> field om /\ ring_homomorphism (kf,om) i2 /\
            abelian_group (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) /\
            group_carrier (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) =
            ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
            group_id (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) = NONE /\
            FINITE {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                        group_pow
                         (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                         P M = NONE} /\
            CARD {P | P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                      group_pow
                       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                       P M = NONE} = M EXP 2 /\
            (!sg. sg IN group_carrier (galois_group (kf,om) i2)
                  ==> group_monomorphism
                       (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6),
                        ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                       (ec_map sg))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field (om:C ring) /\ ring_monomorphism (kf:B ring,om) i2 /\
    ring_homomorphism (kf,om) i2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; algebraic_extension;
                  field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(i2:B->C) a1 IN ring_carrier om /\ i2 a2 IN ring_carrier om /\
    i2 a3 IN ring_carrier om /\ i2 a4 IN ring_carrier om /\
    i2 a6 IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ec_disc (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) = ring_0 om) /\
    ~(ring_of_num om M = ring_0 om)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DISC_MONOMORPHISM] THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
    `(i2:B->C) a4`; `(i2:B->C) a6`] EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC
   (CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) =
    ec_curve (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)`
   (LABEL_TAC "pc") THENL
   [ASM_SMT_TAC[EC_GROUP; EC_GROUP_CURVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {P | P IN ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
                group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                          P M = NONE} /\
    CARD {P | P IN ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
              group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                        P M = NONE} = M EXP 2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{P | P IN ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
           group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                     P M = NONE} =
      {p | ec_curve (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) p /\
           group_pow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                     p M = NONE}`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN REWRITE_TAC[IN];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`om:C ring`; `(i2:B->C) a1`; `(i2:B->C) a2`; `(i2:B->C) a3`;
      `(i2:B->C) a4`; `(i2:B->C) a6`; `M:num`] EC_TORSION_CARD) THEN
    ASM_REWRITE_TAC[GSYM RING_OF_NUM_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!sg. sg IN group_carrier (galois_group (kf:B ring,om:C ring) i2)
         ==> group_monomorphism
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6),
               ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
              (ec_map sg)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sg:C->C` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_MONOMORPHISM) THEN
    FIRST_ASSUM(fun th ->
      let fx = MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] GALOIS_GROUP_FIXES) th in
      MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP fx (ASSUME t)))
       [`(a1:B) IN ring_carrier kf`; `(a2:B) IN ring_carrier kf`;
        `(a3:B) IN ring_carrier kf`; `(a4:B) IN ring_carrier kf`;
        `(a6:B) IN ring_carrier kf`]) THEN
    MP_TAC(ISPECL
     [`om:C ring`; `om:C ring`; `sg:C->C`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`]
     EC_MAP_GROUP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_monomorphism] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`om:C ring`; `om:C ring`; `sg:C->C`; `(i2:B->C) a1`; `(i2:B->C) a2`;
      `(i2:B->C) a3`; `(i2:B->C) a4`; `(i2:B->C) a6`] EC_MAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "pc" (K ALL_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABELIAN_EC_GROUP THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Any point of order M can be carried into the cyclic group of any other    *)
(* one: the cyclic subgroups of order M correspond to the roots of the       *)
(* modular polynomial at j, which is irreducible over kf, so the Galois      *)
(* group permutes them transitively.                                         *)
(* ------------------------------------------------------------------------- *)

let MGTR_GALOIS_LINES = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> !P Q.
             P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             Q IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             group_element_order
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
             group_element_order
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) Q = M
             ==> ?sg n.
                   sg IN group_carrier (galois_group (kf,om) i2) /\
                   ec_map sg P =
                   group_zpow (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6))
                              Q n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kf:B ring) M = ring_0 kf)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `kf:B ring`; `i1:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN DISCH_TAC THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `M:num`] MGTR_CURVE_BASICS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `gro = ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
  ABBREV_TAC `jv = ec_jinv (kf:B ring,a1,a2,a3,a4,a6)` THEN
  DISCH_THEN(fun t ->
    let l = CONJUNCTS t in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "mono" (last l)) THEN
  SUBGOAL_THEN
   `(jv:B) IN ring_carrier kf /\ (i2:B->C) jv IN ring_carrier om`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[transcendental_over; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPEC `M:num` MODULAR_POLYNOMIAL_DATA_NONEMPTY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->num->int`
   (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `c:num->num->int`; `m:num`; `kf:B ring`;
    `i1:A->B`; `jv:B`] MGTR_MODULAR_POLYNOMIAL_IRREDUCIBLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `pk = \v:1->num.
            ring_sum kf (0..m)
             (\b. ring_mul kf (ring_of_int kf (c (v one) b))
                              (ring_pow (kf:B ring) jv b))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier om
        ==> poly_eval om ((i2:B->C) o (pk:(1->num)->B)) y =
            ring_sum om (0..m)
             (\a. ring_mul om
                   (ring_sum om (0..m)
                     (\b. ring_mul om (ring_of_int om (c a b))
                                      (ring_pow om (i2 jv) b)))
                   (ring_pow om y a))`
   (LABEL_TAC "ev") THENL
   [X_GEN_TAC `y:C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(i2:B->C) o (pk:(1->num)->B) =
      \u:1->num.
         (\a. ring_sum om (0..m)
               (\b. ring_mul om (ring_of_int om (c a b))
                                (ring_pow om ((i2:B->C) jv) b))) (u one)`
    SUBST1_TAC THENL
     [EXPAND_TAC "pk" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      X_GEN_TAC `u:1->num` THEN
      MP_TAC(ISPECL
       [`kf:B ring`; `om:C ring`; `i2:B->C`; `0..m`;
        `\b:num. ring_of_int (kf:B ring) (c ((u:1->num) one) b)`;
        `\b:num. ring_pow (kf:B ring) jv b`] RING_HOMOMORPHISM_SUM_MUL) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG; RING_OF_INT; RING_POW] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC
       [MATCH_MP RING_HOMOMORPHISM_POW
         (ASSUME `ring_homomorphism (kf:B ring,om:C ring) i2`);
        MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
         (ASSUME `ring_homomorphism (kf:B ring,om:C ring) i2`)];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`om:C ring`; `y:C`;
      `\a:num. ring_sum om (0..m)
                (\b. ring_mul om (ring_of_int om (c a b))
                                 (ring_pow om ((i2:B->C) jv) b))`;
      `m:num`] POLY_EVAL_OF_COEFFS) THEN
    ASM_REWRITE_TAC[RING_SUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `d:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN
    X_GEN_TAC `b:num` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_OF_INT_0; RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `normal_extension (kf:B ring,om:C ring) i2` ASSUME_TAC THENL
   [MATCH_MP_TAC ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!R. R IN ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
        group_element_order gro R = M
        ==> group_carrier (subgroup_generated gro {R}) subgroup_of gro /\
            cyclic_group
             (subgroup_generated gro
               (group_carrier (subgroup_generated gro {R}))) /\
            FINITE (group_carrier (subgroup_generated gro {R})) /\
            CARD (group_carrier (subgroup_generated gro {R})) = M`
   (LABEL_TAC "cycg") THENL
   [X_GEN_TAC `R:(C#C)option` THEN STRIP_TAC THEN
    REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED; CYCLIC_GROUP_GENERATED;
                SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`gro:((C#C)option)group`; `R:(C#C)option`]
      CARD_CYCLIC_SUBGROUP_ORDER) THEN
    MP_TAC(ISPECL [`gro:((C#C)option)group`; `R:(C#C)option`]
      FINITE_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `c:num->num->int`; `m:num`; `kf:B ring`;
    `om:C ring`; `i1:A->B`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`] EXISTS_EQUIV_CYCLIC_SUBGROUP_ISROOT_MODULAR_POLYNOMIAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cyc:((C#C)option->bool)->bool`; `isroot:C->bool`;
    `th:((C#C)option->bool)->C`] THEN
  DISCH_THEN(fun t ->
    let l = CONJUNCTS t in
    MAP_EVERY (fun (s,i) -> LABEL_TAC s (el i l))
     ["cyc",0; "isr",1; "thr",2; "thi",3; "ths",4; "the",5]) THEN
  SUBGOAL_THEN
   `!R. R IN ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
        group_element_order gro R = M
        ==> (cyc:((C#C)option->bool)->bool)
             (group_carrier (subgroup_generated gro {R}))`
   (LABEL_TAC "cycr") THENL
   [REMOVE_THEN "cyc" (fun t -> REWRITE_TAC[t]) THEN
    USE_THEN "cycg" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!hs. (cyc:((C#C)option->bool)->bool) hs
         ==> (th hs:C) IN ring_carrier om /\
             poly_eval om ((i2:B->C) o (pk:(1->num)->B)) (th hs) =
             ring_0 om`
   (LABEL_TAC "rt") THENL
   [X_GEN_TAC `hs:(C#C)option->bool` THEN DISCH_TAC THEN
    USE_THEN "thr" (MP_TAC o SPEC `hs:(C#C)option->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "isr" (fun t -> REWRITE_TAC[t]) THEN STRIP_TAC THEN
    REMOVE_THEN "ev" (MP_TAC o SPEC
     `(th:((C#C)option->bool)->C) hs`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
   ["cyc"; "cycg"; "isr"; "thr"; "ths"; "ev"] THEN
  MAP_EVERY X_GEN_TAC [`P:(C#C)option`; `Q:(C#C)option`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(cyc:((C#C)option->bool)->bool)
     (group_carrier (subgroup_generated gro {P:(C#C)option})) /\
    cyc (group_carrier (subgroup_generated gro {Q:(C#C)option}))`
   (CONJUNCTS_THEN (fun t ->
      ASSUME_TAC t THEN
      USE_THEN "rt" (fun r -> STRIP_ASSUME_TAC(MATCH_MP r t)))) THENL
   [CONJ_TAC THEN USE_THEN "cycr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`i2:B->C`; `kf:B ring`; `om:C ring`; `pk:(1->num)->B`;
    `(th:((C#C)option->bool)->C)
      (group_carrier (subgroup_generated gro {P:(C#C)option}))`;
    `(th:((C#C)option->bool)->C)
      (group_carrier (subgroup_generated gro {Q:(C#C)option}))`]
   GALOIS_GROUP_TRANSITIVE_ON_ROOTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:C->C` STRIP_ASSUME_TAC) THEN
  USE_THEN "mono" (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP t)) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_monomorphism]) THEN
  SUBGOAL_THEN
   `ec_map (sg:C->C) P IN
    ec_points (om,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
    group_element_order gro (ec_map sg P) = M`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `P:(C#C)option` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`ec_map (sg:C->C)`; `gro:((C#C)option)group`;
        `gro:((C#C)option)group`; `P:(C#C)option`]
       GROUP_ELEMENT_ORDER_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (sg:C->C))
          (group_carrier (subgroup_generated gro {P:(C#C)option})) =
    group_carrier (subgroup_generated gro {ec_map sg P})`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`gro:((C#C)option)group`; `gro:((C#C)option)group`;
      `ec_map (sg:C->C)`; `{P:(C#C)option}`]
     SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN
    ASM_REWRITE_TAC[SING_SUBSET; IMAGE_CLAUSES] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ec_map (sg:C->C))
          (group_carrier (subgroup_generated gro {P:(C#C)option})) =
    group_carrier (subgroup_generated gro {Q:(C#C)option})`
  MP_TAC THENL
   [USE_THEN "thi" MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "cycr" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      REMOVE_THEN "the" (MP_TAC o SPECL
       [`sg:C->C`;
        `group_carrier (subgroup_generated gro {P:(C#C)option})`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:(C#C)option` o MATCH_MP (SET_RULE
   `IMAGE (f:C->D) s = t ==> !x. x IN s ==> f x IN t`)) THEN
  MP_TAC(ISPECL [`gro:((C#C)option)group`; `P:(C#C)option`]
    CARRIER_SUBGROUP_GENERATED_BY_SING) THEN
  MP_TAC(ISPECL [`gro:((C#C)option)group`; `Q:(C#C)option`]
    CARRIER_SUBGROUP_GENERATED_BY_SING) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_UNIV] THEN ANTS_TAC THENL
   [EXISTS_TAC `&1:int` THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC GROUP_ZPOW_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
  MAP_EVERY EXISTS_TAC [`sg:C->C`; `n:int`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group of om over kf = k0(j) is transitive on the points of     *)
(* exact order M of the curve with transcendental j.                         *)
(* ------------------------------------------------------------------------- *)

let EXISTS_ALGEQUIV_MAP_EQ_OF_ORDER_EQ_OF_TRANSC_J = prove
 (`!(k0:A ring) M (kf:B ring) (om:C ring) (i1:A->B) (i2:B->C)
    a1 a2 a3 a4 a6.
       algebraically_closed_field k0 /\ ~(M = 0) /\
       ~(ring_of_num k0 M = ring_0 k0) /\
       field kf /\ ring_homomorphism (k0,kf) i1 /\
       algebraic_extension (kf,om) i2 /\ algebraically_closed_field om /\
       a1 IN ring_carrier kf /\ a2 IN ring_carrier kf /\
       a3 IN ring_carrier kf /\ a4 IN ring_carrier kf /\
       a6 IN ring_carrier kf /\
       ~(ec_disc (kf,a1,a2,a3,a4,a6) = ring_0 kf) /\
       transcendental_over (k0,kf) i1 (ec_jinv (kf,a1,a2,a3,a4,a6)) /\
       subfield_generated kf
        (ec_jinv (kf,a1,a2,a3,a4,a6) INSERT IMAGE i1 (ring_carrier k0)) = kf
       ==> !P P'.
             P IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             P' IN ec_points (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6) /\
             group_element_order
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P = M /\
             group_element_order
              (ec_group (om,i2 a1,i2 a2,i2 a3,i2 a4,i2 a6)) P' = M
             ==> ?sg. sg IN group_carrier (galois_group (kf,om) i2) /\
                      P' = ec_map sg P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (k0:A ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num (kf:B ring) M = ring_0 kf)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `kf:B ring`; `i1:A->B`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING] THEN DISCH_TAC THEN
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_OF_NUM;
                  RING_HOMOMORPHISM_RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`] MGTR_GALOIS_LINES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k0:A ring`; `M:num`; `kf:B ring`; `om:C ring`; `i1:A->B`; `i2:B->C`;
    `a1:B`; `a2:B`; `a3:B`; `a4:B`; `a6:B`]
   EXISTS_ALGEQUIV_MAP_EQ_SMUL_AND_MAP_EQ_SMUL_ADD_OF_TRANSC_J) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`kf:B ring`; `om:C ring`; `i2:B->C`; `a1:B`; `a2:B`; `a3:B`; `a4:B`;
    `a6:B`; `M:num`] MGTR_CURVE_BASICS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `gro = ec_group (om:C ring,(i2:B->C) a1,i2 a2,i2 a3,i2 a4,i2 a6)` THEN
  DISCH_THEN(fun t ->
    let l = CONJUNCTS t in
    MAP_EVERY ASSUME_TAC (butlast l) THEN LABEL_TAC "mono" (last l)) THEN
  DISCH_THEN(X_CHOOSE_THEN `P1:(C#C)option`
   (X_CHOOSE_THEN `P2:(C#C)option` (X_CHOOSE_THEN `sg0:C->C`
     (X_CHOOSE_THEN `eps:int`
       (fun t -> MAP_EVERY ASSUME_TAC (CONJUNCTS t)))))) THEN
  DISCH_THEN(LABEL_TAC "lines") THEN
  MP_TAC(ISPECL
   [`gro:((C#C)option)group`;
    `IMAGE (ec_map:(C->C)->(C#C)option->(C#C)option)
           (group_carrier (galois_group (kf:B ring,om:C ring) i2))`;
    `P1:(C#C)option`; `P2:(C#C)option`; `M:num`]
   MGTR_TRANSITIVE_OF_LINES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `s1:C->C` THEN
      DISCH_TAC THEN
      USE_THEN "mono" (fun t -> FIRST_ASSUM(MP_TAC o MATCH_MP t)) THEN
      SIMP_TAC[group_monomorphism];
      EXISTS_TAC `ec_map (I:C->C)` THEN REWRITE_TAC[EC_MAP_I] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN REWRITE_TAC[GALOIS_GROUP_I];
      REWRITE_TAC[FORALL_IN_IMAGE_2] THEN
      MAP_EVERY X_GEN_TAC [`s1:C->C`; `s2:C->C`] THEN STRIP_TAC THEN
      EXISTS_TAC `ec_map ((s1:C->C) o (s2:C->C))` THEN
      REWRITE_TAC[EC_MAP_COMPOSE] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `s1:C->C` THEN
      DISCH_TAC THEN EXISTS_TAC `ec_map (inverse (s1:C->C))` THEN
      REWRITE_TAC[MATCH_MP EC_MAP_INVERSES
       (MATCH_MP GALOIS_GROUP_PERMUTES (ASSUME
         `(s1:C->C) IN
          group_carrier (galois_group (kf:B ring,om:C ring) i2)`))] THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN MATCH_MP_TAC GALOIS_GROUP_INVERSE THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY EXISTS_TAC [`ec_map (sg0:C->C)`; `eps:int`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:(C#C)option`; `y:(C#C)option`] THEN
      DISCH_TAC THEN
      USE_THEN "lines" (MP_TAC o SPECL
       [`x:(C#C)option`; `y:(C#C)option`]) THEN
      ANTS_TAC THENL [POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `s1:C->C`
       (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`ec_map (s1:C->C)`; `n:int`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "tr")] THEN
  MAP_EVERY X_GEN_TAC [`P:(C#C)option`; `P':(C#C)option`] THEN STRIP_TAC THEN
  USE_THEN "tr" (MP_TAC o SPECL [`P:(C#C)option`; `P':(C#C)option`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXISTS_IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interface and the type invention flag of the caller again.            *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_mod_transitive_saved_interface;;
type_invention_error := mg_mod_transitive_saved_tie;;
