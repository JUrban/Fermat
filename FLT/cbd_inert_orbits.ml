(* ========================================================================= *)
(* cbd_inert_orbits.ml -- matching at inert unramified places for GL2        *)
(* (Langlands-Tunnell): the dictionary between GL2(K)/U and the tree of      *)
(* lattices, and (twisted) orbital integrals of bi-invariant functions as    *)
(* normalized sums over orbits.                                              *)
(*                                                                           *)
(* Notation: (R,K,h,p) a discrete valuation ring R with field of fractions   *)
(* K through h and an irreducible p; G = GL2(K); U = the image of GL2(R);    *)
(* v0 the standard vertex of the tree of homothety classes of lattices;      *)
(* t(m,r) = diag(p^m,p^r); Z = the scalar matrices p^m. For a subgroup H of  *)
(* a group and a point x: St(x) = {t in H | x^-1 t x in U}.                  *)
(*                                                                           *)
(* The dictionary (the tree: lattice_tree.ml, bruhat_tits*.ml,               *)
(* lattice_orbital.ml):                                                      *)
(*  GL2_STANDARD_VERTEX_STABILIZER  x v0 = v0 <=> x = p^m y with y in U.     *)
(*    ("=>" from DVR_MAT2_NORMAL_FORM and BRUHAT_TITS_DISTANCE_STANDARD_     *)
(*    ACTION_NORMAL: the normal form exponent e of x has 0 = vdet x - 2 e.)  *)
(*  GL2_CARTAN_CELL_DISTANCE  for m <= r: y in U t(m,r) U <=> vdet y = m + r *)
(*    and the distance from v0 to y v0 is r - m. (U fixes v0 and acts by     *)
(*    isometries; the distance for t(m,r) is that of diag(1,p^(r-m)); the    *)
(*    converse from GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW.)                *)
(*  GL2_TWISTED_CARTAN_CELL_DISTANCE  the same for x^-1 d f(x), f an         *)
(*    integral automorphism fixing p, with the distance from x v0 to its     *)
(*    image under the twisted action of d.                                   *)
(*                                                                           *)
(* Orbit sums (generic; twistedsum.ml gives the sum over representatives     *)
(* modulo the whole twisted centralizer H):                                  *)
(*  TWISTED_ORBITAL_INTEGRAL_ORBIT_SUM  for a subgroup Z of H meeting every  *)
(*    conjugate of U trivially and a finite set P of representatives of the  *)
(*    support modulo Z on the left and U on the right, the twisted orbital   *)
(*    integral is (sum over P) / ((number of cosets of Z St(x0) in H) *      *)
(*    nu(St(x0))), for any x0. Proof: the points of P in H y U correspond    *)
(*    to the cosets of Z St(y) in H (CBDO_ORBIT_COSET_COUNT); the product    *)
(*    index * measure does not depend on the point (CBDO_COVOLUME_POINTS:    *)
(*    the tower law CARD_GROUP_COSETS_TOWER for Z (St meet St') inside       *)
(*    Z St, and nu(St) = [St : St meet St'] nu(St meet St')).                *)
(*  GL2_TWISTED_ORBITAL_INTEGRAL_VERTEX_SUM, GL2_ORBITAL_INTEGRAL_VERTEX_SUM *)
(*    the instance Z = p^Z, P = representatives of the vertices of the       *)
(*    support, x0 = 1, the sum regrouped by Cartan cells; the index is       *)
(*    finite because H maps a finite nonempty set of vertices to itself.     *)
(*  UNRAMIFIED_TWISTED_CENTRALIZER, UNRAMIFIED_TWISTED_COUPLED_MEASURE       *)
(*    for an unramified cyclic extension (R',K') of (R,K) and d with norm    *)
(*    the image of a regular c: the twisted centralizer of d is the image    *)
(*    of the centralizer of c, with the same index and the same measures     *)
(*    of the stabilizers under twisted_coupled.                              *)
(*                                                                           *)
(* The first section holds general lemmas.                                   *)
(* ========================================================================= *)

let cbd_inert_orbits_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/localgl2hecke.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;
type_invention_error := false;;
needs "FLT/lattice_unit_orbital.ml";;
type_invention_error := false;;
needs "FLT/twistedorbital.ml";;
type_invention_error := false;;
needs "FLT/twistedsum.ml";;
type_invention_error := false;;
needs "FLT/cbd_inert_defs.ml";;
type_invention_error := true;;

let cbd_inert_orbits_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Two tactics.                                                              *)
(* ------------------------------------------------------------------------- *)

(* Discharge the antecedent of an implication in the goal by a tactic that   *)
(* must prove it (ASM_REWRITE_TAC would rewrite an instance of an assumption *)
(* to T as a whole).                                                         *)

let CBDO_ANTS_TAC tac = ANTS_TAC THENL [tac THEN NO_TAC; ALL_TAC];;

(* ASM_SIMP_TAC with the unquantified assumptions only (quantified ones with *)
(* a variable on the left of the conclusion make it slow, commutativity laws *)
(* make it loop).                                                            *)

let CBDO_ASM_SIMP_TAC thl =
  ASSUM_LIST(fun asl ->
    SIMP_TAC(thl @ filter (not o is_forall o concl) asl));;

(* ------------------------------------------------------------------------- *)
(* General lemmas (1): matrices over a ring.                                 *)
(* ------------------------------------------------------------------------- *)

(* Integer powers of the diagonal matrices diag(x,1) and diag(1,x).          *)

let CBDO_GL2_DIAG_ZPOW = prove
 (`!(K:A ring) (x:A) (m:int).
        ring_unit K x
        ==> group_zpow (general_linear_group K)
              (ring_mat2 x (ring_0 K) (ring_0 K) (ring_1 K)) m =
            ring_mat2 (group_zpow (unit_group K) x m)
                      (ring_0 K) (ring_0 K) (ring_1 K) /\
            group_zpow (general_linear_group K)
              (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) x) m =
            ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K)
                      (group_zpow (unit_group K) x m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`unit_group (K:A ring)`; `general_linear_group (K:A ring):(A^2^2)group`;
    `\c:A. (ring_mat2 c (ring_0 K) (ring_0 K) (ring_1 K):A^2^2)`]
   GROUP_HOMOMORPHISM_ZPOW) THEN
  MP_TAC(ISPECL
   [`unit_group (K:A ring)`; `general_linear_group (K:A ring):(A^2^2)group`;
    `\c:A. (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) c:A^2^2)`]
   GROUP_HOMOMORPHISM_ZPOW) THEN
  MATCH_MP_TAC(TAUT
   `(p1 /\ p2) /\ (q1 /\ q2 ==> r)
    ==> (p2 ==> q2) ==> (p1 ==> q1) ==> r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP;
                IN_ELIM_THM; IN_GENERAL_LINEAR_GROUP_MAT2;
                el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ;
                 RING_UNIT_IN_CARRIER;
                 RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID; RING_MUL;
                 RING_SUB_RZERO];
    DISCH_THEN(CONJUNCTS_THEN(MP_TAC o SPECL [`x:A`; `m:int`])) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]]);;

(* The identity map on the entries.                                          *)

let CBDO_RING_MATRIX_MAP_I = prove
 (`ring_matrix_map (I:A->A) = (\m:A^N^M. m)`,
  REWRITE_TAC[FUN_EQ_THM; ring_matrix_map; I_THM] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA]);;

(* Iterates of a map on the entries.                                         *)

let CBDO_ITER_RING_MATRIX_MAP = prove
 (`!(s:A->A) n (m:A^N^M).
        ITER n (ring_matrix_map s) m = ring_matrix_map (ITER n s) m`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC[ITER] THEN
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; ITER]);;

(* A 2 x 2 matrix with entries in the image of R and determinant the image   *)
(* of a unit of R is the image of an element of GL2(R).                      *)

let CBDO_INTEGRAL_UNIT_DET_IMAGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (y:A^2^2) u.
        ring_monomorphism(R,K) h /\
        (!i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
               ==> y$i$j IN IMAGE h (ring_carrier R)) /\
        ring_unit R u /\ ring_matrix_det K y = h u
        ==> y IN IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group R))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_1_2_2; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:B` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)
                     (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC)))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  EXISTS_TAC `ring_mat2 (a:B) b c d` THEN
  SUBGOAL_THEN `(y:A^2^2) = ring_matrix_map (h:B->A) (ring_mat2 a b c d)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2];
    ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  SUBGOAL_THEN `ring_sub R (ring_mul R a d) (ring_mul R b c):B = u`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_UNIT_IN_CARRIER] THEN
  UNDISCH_TAC `ring_matrix_det K (y:A^2^2) = (h:B->A) u` THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    fst(dest_var(lhs(concl th))) = "y")) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `ring_mat2 (a:B) b c d`]
    RING_MATRIX_DET_MAP) THEN
  ASM_SIMP_TAC[RING_MATRIX_MAT2; RING_MATRIX_DET_MAT2]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas (2): cosets, double cosets and indices in groups.          *)
(* CBDO_ORBIT_COSET_COUNT is the orbit counting lemma: the (Z,U) double      *)
(* cosets inside H y U correspond to the cosets of Z (H meet y U y^-1) in    *)
(* the commutative subgroup H.                                               *)
(* ------------------------------------------------------------------------- *)

(* The set of the t with t c t^-1 = c is the centralizer of c.               *)

let CBDO_TWISTED_CENTRALIZER_ID = prove
 (`!(G:A group) c.
        c IN group_carrier G
        ==> {t | t IN group_carrier G /\
                 group_mul G (group_mul G t c) (group_inv G t) = c} =
            group_centralizer G {c}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_centralizer; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `t:A` THEN ASM_CASES_TAC `(t:A) IN group_carrier G` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN GROUP_TAC);;

(* For subgroups H, U and a point y, St(y) = {t in H | y^-1 t y in U} is a   *)
(* subgroup, contained in H.                                                 *)

let CBDO_STAB_SUBGROUP = prove
 (`!(G:A group) H U y.
        H subgroup_of G /\ U subgroup_of G /\ y IN group_carrier G
        ==> {t | t IN H /\
                 group_mul G (group_inv G y) (group_mul G t y) IN U}
            subgroup_of G /\
            {t | t IN H /\
                 group_mul G (group_inv G y) (group_mul G t y) IN U}
            SUBSET H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]))
  THEN REWRITE_TAC[subgroup_of; SUBSET; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_LINV];
    X_GEN_TAC `t:A` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G y) (group_mul G (group_inv G t) y):A =
      group_inv G (group_mul G (group_inv G y) (group_mul G t y))`
    SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`t:A`; `t':A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G /\ t' IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G y) (group_mul G (group_mul G t t') y):A =
      group_mul G (group_mul G (group_inv G y) (group_mul G t y))
                  (group_mul G (group_inv G y) (group_mul G t' y))`
    SUBST1_TAC THENL [GROUP_TAC; ASM_SIMP_TAC[]]]);;

(* Products Z S of subgroups of a commutative subgroup H are subgroups (of   *)
(* the group and of H as a group).                                           *)

let CBDO_ABELIAN_SETMUL_SUBGROUP = prove
 (`!(G:A group) H Z S.
        H subgroup_of G /\
        (!x z. x IN H /\ z IN H ==> group_mul G x z = group_mul G z x) /\
        Z subgroup_of G /\ Z SUBSET H /\ S subgroup_of G /\ S SUBSET H
        ==> abelian_group (subgroup_generated G H) /\
            group_carrier (subgroup_generated G H) = H /\
            Z subgroup_of (subgroup_generated G H) /\
            S subgroup_of (subgroup_generated G H) /\
            group_setmul G Z S subgroup_of (subgroup_generated G H) /\
            group_setmul G Z S subgroup_of G /\
            group_setmul G Z S SUBSET H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group (subgroup_generated G (H:A->bool))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABELIAN_GROUP_SUBGROUP_GENERATED_GEN THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier (subgroup_generated G (H:A->bool)) = H`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(Z:A->bool) subgroup_of (subgroup_generated G H) /\
    (S:A->bool) subgroup_of (subgroup_generated G H)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G (Z:A->bool) S subgroup_of (subgroup_generated G H)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `Z:A->bool`;
                   `S:A->bool`] SUBGROUP_SETMUL) THEN
    ASM_REWRITE_TAC[GROUP_SETMUL_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[]]);;

(* For t, t1 in a commutative subgroup H: t1 y lies in Z (t y) U if and only *)
(* if t^-1 t1 lies in Z St(y).                                               *)

let CBDO_DOUBLE_COSET_FIBRE = prove
 (`!(G:A group) H U Z y t t'.
        H subgroup_of G /\
        (!x z. x IN H /\ z IN H ==> group_mul G x z = group_mul G z x) /\
        U subgroup_of G /\ Z subgroup_of G /\ Z SUBSET H /\
        y IN group_carrier G /\ t IN H /\ t' IN H
        ==> ((?a u. a IN Z /\ u IN U /\
                    group_mul G t' y =
                    group_mul G (group_mul G a (group_mul G t y)) u) <=>
             group_mul G (group_inv G t) t' IN
             group_setmul G Z
               {s | s IN H /\
                    group_mul G (group_inv G y) (group_mul G s y) IN U})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `H SUBSET group_carrier (G:A group) /\ U SUBSET group_carrier G /\
    Z SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G /\ t' IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC))
    THEN
    SUBGOAL_THEN
     `(a:A) IN H /\ a IN group_carrier G /\ u IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`a:A`;
      `group_mul G (group_inv G t) (group_mul G (group_inv G a) t'):A`] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G t) (group_mul G (group_inv G a) t'):A IN H`
    ASSUME_TAC THENL [ASM_MESON_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `group_mul G (group_inv G y)
         (group_mul G
           (group_mul G (group_inv G t) (group_mul G (group_inv G a) t'))
           y):A = u`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNDISCH_TAC
       `group_mul G t' y:A =
        group_mul G (group_mul G a (group_mul G t y)) u` THEN
      GROUP_TAC;
      SUBGOAL_THEN
       `group_mul G a (group_inv G t):A = group_mul G (group_inv G t) a`
      MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[subgroup_of];
        ALL_TAC] THEN
      GROUP_TAC];
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC))
    THEN
    SUBGOAL_THEN
     `(a:A) IN H /\ a IN group_carrier G /\ s IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`a:A`; `group_mul G (group_inv G y) (group_mul G s y):A`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `t':A = group_mul G t (group_mul G a s)` SUBST1_TAC THENL
     [UNDISCH_TAC `group_mul G (group_inv G t) t':A = group_mul G a s` THEN
      GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G t a:A = group_mul G a t` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    GROUP_TAC]);;

(* The orbit counting lemma: if the finite set P meets every double coset Z  *)
(* x U in at most one point and every Z (t y) U with t in H in one, then the *)
(* number of cosets of Z St(y) in H is the number of points of P in H y U.   *)

let CBDO_ORBIT_COSET_COUNT = prove
 (`!(G:A group) H U Z P y.
        H subgroup_of G /\
        (!x z. x IN H /\ z IN H ==> group_mul G x z = group_mul G z x) /\
        U subgroup_of G /\ Z subgroup_of G /\ Z SUBSET H /\
        FINITE P /\ P SUBSET group_carrier G /\ y IN group_carrier G /\
        (!x x' a u. x IN P /\ x' IN P /\ a IN Z /\ u IN U /\
                    x' = group_mul G (group_mul G a x) u ==> x' = x) /\
        (!t. t IN H
             ==> ?x a u. x IN P /\ a IN Z /\ u IN U /\
                         group_mul G t y = group_mul G (group_mul G a x) u)
        ==> {left_coset G t
               (group_setmul G Z
                 {s | s IN H /\
                      group_mul G (group_inv G y) (group_mul G s y) IN U}) |
             t | t IN H} HAS_SIZE
            CARD {x | x IN P /\
                      ?t u. t IN H /\ u IN U /\
                            x = group_mul G (group_mul G t y) u}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `H SUBSET group_carrier (G:A group) /\ U SUBSET group_carrier G /\
    Z SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `U:A->bool`; `y:A`]
    CBDO_STAB_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `Z:A->bool`;
    `{s:A | s IN H /\
            group_mul G (group_inv G y) (group_mul G s y) IN U}`]
    CBDO_ABELIAN_SETMUL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV
    [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `fx:A->A` THEN DISCH_THEN(LABEL_TAC "fx") THEN
  FIRST_X_ASSUM(LABEL_TAC "ineq" o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 4)) THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  MATCH_MP_TAC(ISPEC `fx:A->A`
   (ONCE_REWRITE_RULE[SWAP_FORALL_THM] HAS_SIZE_IMAGE_SAME_FIBRES)) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:A`; `t':A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G /\ t' IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
    MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `U:A->bool`; `Z:A->bool`;
                   `y:A`; `t:A`; `t':A`] CBDO_DOUBLE_COSET_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "fx" (MP_TAC o SPEC `t':A`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a2:A` (X_CHOOSE_THEN `u2:A`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "fx" (MP_TAC o SPEC `t:A`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:A` (X_CHOOSE_THEN `u1:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `(a1:A) IN group_carrier G /\ a2 IN group_carrier G /\
      u1 IN group_carrier G /\ u2 IN group_carrier G /\
      (fx:A->A) t IN group_carrier G /\ fx t' IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `u:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `(a:A) IN group_carrier G /\ u IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN USE_THEN "ineq" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul G (group_inv G a2) (group_mul G a a1):A`;
        `group_mul G (group_mul G u1 u) (group_inv G u2):A`] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[subgroup_of];
        ASM_SMT_TAC[subgroup_of];
        SUBGOAL_THEN
         `group_mul G (group_mul G a2 ((fx:A->A) t')) u2 =
          group_mul G (group_mul G a
            (group_mul G (group_mul G a1 (fx t)) u1)) u`
        MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        GROUP_TAC];
      DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul G a2 (group_inv G a1):A`;
        `group_mul G (group_inv G u1) u2:A`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[subgroup_of];
        ASM_SMT_TAC[subgroup_of];
        ASM_REWRITE_TAC[] THEN GROUP_TAC]];
    SUBGOAL_THEN
     `IMAGE (fx:A->A) H =
      {x | x IN P /\
           ?t u. t IN H /\ u IN U /\
                 x = group_mul G (group_mul G t y) u}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `t:A`
          (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        USE_THEN "fx" (MP_TAC o SPEC `t:A`) THEN
        CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `u:A`
          STRIP_ASSUME_TAC)) THEN
        ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `(a:A) IN group_carrier G /\ u IN group_carrier G /\
          t IN group_carrier G /\ (fx:A->A) t IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC
         [`group_mul G (group_inv G a) t:A`; `group_inv G u:A`] THEN
        REPEAT CONJ_TAC THENL
         [ASM_SMT_TAC[subgroup_of; SUBSET];
          ASM_SMT_TAC[subgroup_of];
          UNDISCH_TAC
           `group_mul G t y:A =
            group_mul G (group_mul G a ((fx:A->A) t)) u` THEN
          GROUP_TAC];
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `t:A`
          (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC))) THEN
        EXISTS_TAC `t:A` THEN
        CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
        USE_THEN "fx" (MP_TAC o SPEC `t:A`) THEN
        CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
        DISCH_THEN(X_CHOOSE_THEN `a':A` (X_CHOOSE_THEN `u':A`
          STRIP_ASSUME_TAC)) THEN
        SUBGOAL_THEN
         `(a':A) IN group_carrier G /\ u' IN group_carrier G /\
          u IN group_carrier G /\ (fx:A->A) t IN group_carrier G`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
        USE_THEN "ineq" MATCH_MP_TAC THEN
        MAP_EVERY EXISTS_TAC [`a':A`; `group_mul G u' u:A`] THEN
        REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC;
          ASM_SMT_TAC[subgroup_of];
          FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
          FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            is_eq(concl th) && lhs(concl th) = `group_mul G t y:A`)) THEN
          GROUP_TAC]];
      REWRITE_TAC[HAS_SIZE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[]]]);;

(* For subgroups S3 <= S1 of a commutative subgroup H and Z meeting S1       *)
(* trivially: the index of Z S3 in Z S1 is the index of S3 in S1.            *)

let CBDO_INDEX_COMPLEMENT = prove
 (`!(G:A group) H Z S1 S3.
        H subgroup_of G /\
        (!x z. x IN H /\ z IN H ==> group_mul G x z = group_mul G z x) /\
        Z subgroup_of G /\ Z SUBSET H /\
        S1 subgroup_of G /\ S1 SUBSET H /\
        S3 subgroup_of G /\ S3 SUBSET S1 /\
        (!a. a IN Z /\ a IN S1 ==> a = group_id G) /\
        FINITE {left_coset G x S3 | x IN S1}
        ==> group_cosets
              (subgroup_generated (subgroup_generated G H)
                                  (group_setmul G Z S1))
              (group_setmul G Z S3) HAS_SIZE
            CARD {left_coset G x S3 | x IN S1}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(S3:A->bool) SUBSET H` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `H SUBSET group_carrier (G:A group) /\ Z SUBSET group_carrier G /\
    S1 SUBSET group_carrier G /\ S3 SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `Z:A->bool`; `S1:A->bool`]
    CBDO_ABELIAN_SETMUL_SUBGROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `Z:A->bool`; `S3:A->bool`]
    CBDO_ABELIAN_SETMUL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_cosets; RIGHT_COSET_SUBGROUP_GENERATED] THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN
   `{right_coset G (group_setmul G (Z:A->bool) S3) x | x |
     x IN group_setmul G Z S1} =
    IMAGE (\x. right_coset G (group_setmul G Z S3) x) S1`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `c:A->bool` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
      REWRITE_TAC[IN_GROUP_SETMUL] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `s:A`
        STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `s:A` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(a:A) IN group_carrier G /\ s IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[RIGHT_COSET_EQ; GROUP_MUL] THEN REWRITE_TAC[group_div] THEN
      SUBGOAL_THEN
       `group_mul G (group_mul G a s) (group_inv G s):A =
        group_mul G a (group_id G)`
      SUBST1_TAC THENL [GROUP_TAC; ALL_TAC] THEN
      REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `group_id G:A`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[subgroup_of];
      DISCH_THEN(X_CHOOSE_THEN `s:A` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))
      THEN EXISTS_TAC `s:A` THEN REWRITE_TAC[IN_GROUP_SETMUL] THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `s:A`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[subgroup_of];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_LID THEN
        ASM_MESON_TAC[SUBSET]]];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `\x:A. left_coset G x (S3:A->bool)`
   (ONCE_REWRITE_RULE[SWAP_FORALL_THM] HAS_SIZE_IMAGE_SAME_FIBRES)) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM SIMPLE_IMAGE; HAS_SIZE] THEN ASM_REWRITE_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `x':A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(x:A) IN H /\ x' IN H /\ x IN group_carrier G /\ x' IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[RIGHT_COSET_EQ; LEFT_COSET_EQ] THEN REWRITE_TAC[group_div] THEN
  SUBGOAL_THEN
   `group_mul G x (group_inv G x'):A =
    group_inv G (group_mul G (group_inv G x) x')`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `group_mul G x (group_inv G x'):A = group_mul G (group_inv G x') x`
    MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC[subgroup_of];
      GROUP_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G x) x':A IN S1 /\
    group_mul G (group_inv G x) x':A IN group_carrier G`
  MP_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`group_mul G (group_inv G x) x':A`,`w:A`) THEN
  X_GEN_TAC `w:A` THEN STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[IN_GROUP_SETMUL] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `s3:A`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(a:A) IN group_carrier G /\ s3 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `a:A = group_id G` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 1 &&
        is_eq(rand(snd(strip_forall(concl th)))))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `a:A = group_mul G (group_inv G w) (group_inv G s3)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `group_inv G w:A = group_mul G a s3` THEN GROUP_TAC;
        ASM_SMT_TAC[subgroup_of; SUBSET]];
      ALL_TAC] THEN
    SUBGOAL_THEN `w:A = group_inv G s3` SUBST1_TAC THENL
     [UNDISCH_TAC `group_inv G w:A = group_mul G (group_id G) s3` THEN
      GROUP_TAC;
      ASM_SMT_TAC[subgroup_of]];
    DISCH_TAC THEN REWRITE_TAC[IN_GROUP_SETMUL] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_inv G w:A`] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV] THEN ASM_SMT_TAC[subgroup_of]]);;

(* A monomorphism J of groups maps the cosets of Z S in H one to one onto    *)
(* the cosets of J(Z) J(S) in J(H).                                          *)

let CBDO_MONO_COSETS_IMAGE = prove
 (`!(G:A group) (G':B group) (J:A->B) H Z S.
        group_monomorphism (G,G') J /\ H SUBSET group_carrier G /\
        Z SUBSET group_carrier G /\ S SUBSET group_carrier G
        ==> {left_coset G' t (group_setmul G' (IMAGE J Z) (IMAGE J S)) |
             t | t IN IMAGE J H} =
            IMAGE (IMAGE J)
                  {left_coset G t (group_setmul G Z S) | t | t IN H} /\
            (FINITE {left_coset G t (group_setmul G Z S) | t | t IN H}
             ==> FINITE {left_coset G' t
                          (group_setmul G' (IMAGE J Z) (IMAGE J S)) |
                         t | t IN IMAGE J H} /\
                 CARD {left_coset G' t
                        (group_setmul G' (IMAGE J Z) (IMAGE J S)) |
                       t | t IN IMAGE J H} =
                 CARD {left_coset G t (group_setmul G Z S) | t | t IN H})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_monomorphism] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `group_setmul G' (IMAGE (J:A->B) Z) (IMAGE J S) =
    IMAGE J (group_setmul G Z S)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_GROUP_SETMUL; IN_IMAGE] THEN
    X_GEN_TAC `z:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:B` (X_CHOOSE_THEN `y:B`
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)
          ASSUME_TAC)))) THEN
      EXISTS_TAC `group_mul G (a:A) b` THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `w:A` (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)))) THEN
      MAP_EVERY EXISTS_TAC [`(J:A->B) a`; `(J:A->B) b`] THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G (Z:A->bool) S SUBSET group_carrier G`
  MP_TAC THENL
   [MATCH_MP_TAC GROUP_SETMUL THEN ASM_REWRITE_TAC[SUBSET]; ALL_TAC] THEN
  SPEC_TAC(`group_setmul G (Z:A->bool) S`,`N:A->bool`) THEN
  X_GEN_TAC `N:A->bool` THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[SIMPLE_IMAGE; GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
    X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; LEFT_COSET_AS_IMAGE; GSYM IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_EQ THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`J:A->B`; `group_carrier (G:A group)`]
      INJECTIVE_ON_IMAGE) THEN
    MATCH_MP_TAC(TAUT `q /\ (p ==> r) ==> (p <=> q) ==> r`) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `t:A` THEN DISCH_TAC THEN X_GEN_TAC `t':A` THEN DISCH_TAC THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC LEFT_COSET THEN
    ASM_SIMP_TAC[SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas (3): a sum over a finite set with an equivalence relation  *)
(* as a sum over representatives. Three ring identities (local).             *)
(* ------------------------------------------------------------------------- *)

(* A finite set with an equivalence relation has a set t of representatives, *)
(* and the sum of a class function is the sum over t weighted by the sizes   *)
(* of the classes.                                                           *)

let CBDO_VSUM_CLASS_REPRESENTATIVES = prove
 (`!(E:A->A->bool) (s:A->bool).
        FINITE s /\
        (!x. x IN s ==> E x x) /\
        (!x y. x IN s /\ y IN s /\ E x y ==> E y x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s /\ E x y /\ E y z ==> E x z)
        ==> ?t. t SUBSET s /\
                (!x y. x IN t /\ y IN t /\ E x y ==> x = y) /\
                (!x. x IN s ==> ?y. y IN t /\ E x y) /\
                (!f:A->real^N.
                    (!x y. x IN s /\ y IN s /\ E x y ==> f x = f y)
                    ==> vsum s f =
                        vsum t (\y. &(CARD {x | x IN s /\ E y x}) % f y))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `rep = \x:A. @z. z IN s /\ (E:A->A->bool) x z` THEN
  SUBGOAL_THEN `!x:A. x IN s ==> rep x IN s /\ (E:A->A->bool) x (rep x)`
  (LABEL_TAC "r1") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN BETA_TAC THEN
    CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN s /\ y IN s /\ E x y ==> rep x = (rep y:A)`
  (LABEL_TAC "r2") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "rep" THEN BETA_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (rep:A->A) s` THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    DISCH_TAC THEN USE_THEN "r2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXISTS_TAC `(rep:A->A) x` THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    X_GEN_TAC `f:A->real^N` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rep:A->A`; `f:A->real^N`; `s:A->bool`]
      VSUM_IMAGE_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `y0:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x:A | x IN s /\ rep x = rep y0} = {x | x IN s /\ E (rep y0:A) x}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
      ASM_CASES_TAC `(x:A) IN s` THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {x:A | x IN s /\ E ((rep:A->A) y0) x}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM VSUM_CONST] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* Three ring identities.                                                    *)

let CBDO_SCALAR_NORMALIZE = prove
 (`!(K:A ring) z zi a.
        z IN ring_carrier K /\ zi IN ring_carrier K /\ a IN ring_carrier K /\
        ring_mul K z zi = ring_1 K
        ==> ring_mul K (ring_pow K zi 2) (ring_mul K a (ring_mul K z z)) = a`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CBDO_RING_LEMMA_1 = prove
 (`!(K:A ring) x y z.
        x IN ring_carrier K /\ y IN ring_carrier K /\ z IN ring_carrier K
        ==> ring_mul K (ring_mul K x (ring_mul K (ring_1 K) z)) y =
            ring_mul K (ring_mul K x y) z`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let CBDO_UNIT_CANCEL = prove
 (`!(K:A ring) a b z zi.
        a IN ring_carrier K /\ b IN ring_carrier K /\ z IN ring_carrier K /\
        zi IN ring_carrier K /\ ring_mul K z zi = ring_1 K /\
        ring_mul K a z = ring_mul K b z
        ==> a = b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* Index and Haar measure: (number of cosets of Z St in H) * nu(St) is       *)
(* the same for all stabilizers St.                                          *)
(* ------------------------------------------------------------------------- *)

(* For compact subgroups S3 <= S1 of H, S3 open in H, and Z meeting S1       *)
(* trivially: the cosets of Z S3 and of Z S1 in H are finite together, and   *)
(* then index * measure is the same for both.                                *)

let CBDO_COVOLUME_SUBGROUP = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) H Z S1 S3.
        topological_group G top /\ H subgroup_of G /\
        (!x z. x IN H /\ z IN H ==> group_mul G x z = group_mul G z x) /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        Z subgroup_of G /\ Z SUBSET H /\
        S1 subgroup_of G /\ S1 SUBSET H /\ compact_in top S1 /\
        S3 subgroup_of G /\ S3 SUBSET S1 /\ compact_in top S3 /\
        open_in (subtopology top H) S3 /\
        (!a. a IN Z /\ a IN S1 ==> a = group_id G)
        ==> (FINITE {left_coset G t (group_setmul G Z S3) | t | t IN H} <=>
             FINITE {left_coset G t (group_setmul G Z S1) | t | t IN H}) /\
            (FINITE {left_coset G t (group_setmul G Z S1) | t | t IN H}
             ==> &(CARD {left_coset G t (group_setmul G Z S3) | t | t IN H}) *
                 measure_value nu S3 =
                 &(CARD {left_coset G t (group_setmul G Z S1) | t | t IN H}) *
                 measure_value nu S1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(S3:A->bool) SUBSET H` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `Z:A->bool`; `S1:A->bool`]
    CBDO_ABELIAN_SETMUL_SUBGROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `Z:A->bool`; `S3:A->bool`]
    CBDO_ABELIAN_SETMUL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {left_coset G x (S3:A->bool) | x IN S1}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (S1:A->bool)`;
                   `subtopology top (S1:A->bool)`; `S3:A->bool`]
      COMPACT_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP; COMPACT_SPACE_SUBTOPOLOGY;
                 SUBGROUP_OF_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                 LEFT_COSET_SUBGROUP_GENERATED] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `open_in (subtopology top H) (S3:A->bool)` THEN
    REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(S3:A->bool) SUBSET S1` THEN
    UNDISCH_TAC `(S1:A->bool) SUBSET H` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(S3:A->bool) IN measure_finite nu` ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (subgroup_generated G H) (subtopology top H)
                   (nu:A measure_space)` THEN
    REWRITE_TAC[haar_measure; radon_measure] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      (let c = snd(strip_forall(concl th)) in
       is_imp c && can (find_term (fun t -> is_const t &&
          fst(dest_const t) = "compact_in")) (lhand c)))) THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_value nu (S1:A->bool) =
    &(CARD {left_coset G x (S3:A->bool) | x IN S1}) * measure_value nu S3`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `nu:A measure_space`;
                   `S3:A->bool`; `S1:A->bool`]
      MEASURE_SUBGROUP_EQ_REL_INDEX_MUL_OF_LEFT_INVARIANT) THEN
    REWRITE_TAC[LEFT_COSET_SUBGROUP_GENERATED] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
      UNDISCH_TAC
       `haar_measure (subgroup_generated G H) (subtopology top H)
                     (nu:A measure_space)` THEN
      SIMP_TAC[haar_measure];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`;
                 `group_setmul G (Z:A->bool) S1`;
                 `group_setmul G (Z:A->bool) S3`] CARD_GROUP_COSETS_TOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_SETMUL_MONO THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `Z:A->bool`; `S1:A->bool`;
                 `S3:A->bool`] CBDO_INDEX_COMPLEMENT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!N:A->bool.
        N subgroup_of (subgroup_generated G H)
        ==> group_cosets (subgroup_generated G H) N =
            {left_coset G t N | t | t IN H}`
   (fun th -> ASM_SIMP_TAC[th])
  THENL
   [X_GEN_TAC `N:A->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`subgroup_generated G (H:A->bool)`; `N:A->bool`]
      GROUP_COSETS_LEFT_COSETS) THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP;
                 LEFT_COSET_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  SPEC_TAC(`measure_value nu (S3:A->bool)`,`m:real`) THEN
  SPEC_TAC(`&(CARD {left_coset G t (group_setmul G (Z:A->bool) S1) |
                    t | t IN H}):real`,`b:real`) THEN
  SPEC_TAC(`&(CARD {left_coset G x (S3:A->bool) | x IN S1}):real`,
           `a:real`) THEN
  CONV_TAC REAL_RING);;

(* The same for two compact open subgroups S1 and S0 of H (through their     *)
(* intersection).                                                            *)

let CBDO_COVOLUME_INDEPENDENT = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) H Z S1 S0.
        topological_group G top /\ hausdorff_space top /\ H subgroup_of G /\
        (!x z. x IN H /\ z IN H ==> group_mul G x z = group_mul G z x) /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        Z subgroup_of G /\ Z SUBSET H /\
        S1 subgroup_of G /\ S1 SUBSET H /\ compact_in top S1 /\
        open_in (subtopology top H) S1 /\
        (!a. a IN Z /\ a IN S1 ==> a = group_id G) /\
        S0 subgroup_of G /\ S0 SUBSET H /\ compact_in top S0 /\
        open_in (subtopology top H) S0 /\
        (!a. a IN Z /\ a IN S0 ==> a = group_id G) /\
        FINITE {left_coset G t (group_setmul G Z S1) | t | t IN H}
        ==> FINITE {left_coset G t (group_setmul G Z S0) | t | t IN H} /\
            &(CARD {left_coset G t (group_setmul G Z S0) | t | t IN H}) *
            measure_value nu S0 =
            &(CARD {left_coset G t (group_setmul G Z S1) | t | t IN H}) *
            measure_value nu S1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `Z:A->bool`; `S1:A->bool`;
                 `S1 INTER S0:A->bool`] CBDO_COVOLUME_SUBGROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `Z:A->bool`; `S0:A->bool`;
                 `S1 INTER S0:A->bool`] CBDO_COVOLUME_SUBGROUP) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_INTER; INTER_SUBSET; COMPACT_IN_INTER;
               OPEN_IN_INTER] THEN
  ASM_SMT_TAC[]);;

(* For U compact and open, St(y) is compact, open in H and of positive       *)
(* measure.                                                                  *)

let CBDO_STAB_TOPOLOGY = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) H U y.
        topological_group G top /\ H subgroup_of G /\ closed_in top H /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        U subgroup_of G /\ open_in top U /\ compact_in top U /\
        y IN group_carrier G
        ==> compact_in top
              {t | t IN H /\
                   group_mul G (group_inv G y) (group_mul G t y) IN U} /\
            open_in (subtopology top H)
              {t | t IN H /\
                   group_mul G (group_inv G y) (group_mul G t y) IN U} /\
            &0 < measure_value nu
              {t | t IN H /\
                   group_mul G (group_inv G y) (group_mul G t y) IN U}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_group]) THEN
  SUBGOAL_THEN
   `H SUBSET group_carrier (G:A group) /\ U SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `U:A->bool`; `y:A`]
    SUBGROUP_LEFT_COSET_SECTION_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `open_in top (left_coset G (y:A) U) /\
    compact_in top (left_coset G y U) /\ y IN left_coset G y U`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
      REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:A topology` THEN
      ASM_MESON_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
                    HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      ASM_SIMP_TAC[IN_LEFT_COSET_SELF]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `open_in top {s | s IN group_carrier G /\
                     group_mul G s (y:A) IN left_coset G y U} /\
    compact_in top {s | s IN group_carrier G /\
                        group_mul G s (y:A) IN left_coset G y U}`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`\s. group_mul G s (y:A)`; `top:A topology`;
                     `top:A topology`; `left_coset G (y:A) U`]
        OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS;
                    HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `left_coset G (y:A) U`;
                     `y:A`] COMPACT_IN_TOPOLOGICAL_GROUP_RIGHT_SECTION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `left_coset G (y:A) U`; `y:A`]
    HAAR_SECTION_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `{t | t IN H /\ group_mul G t (y:A) IN left_coset G y U} =
    H INTER {s | s IN group_carrier G /\
                 group_mul G s y IN left_coset G y U}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_INTER_COMPACT_IN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC OPEN_IN_SUBTOPOLOGY_INTER_OPEN THEN ASM_REWRITE_TAC[]]);;

(* The facts about St(y) in one statement, with: Z meets St(y) trivially.    *)

let CBDO_STAB_FACTS = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) H U Z y.
        topological_group G top /\ H subgroup_of G /\ closed_in top H /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        U subgroup_of G /\ open_in top U /\ compact_in top U /\
        (!a x. a IN Z /\ x IN group_carrier G /\
               group_mul G (group_inv G x) (group_mul G a x) IN U
               ==> a = group_id G) /\
        y IN group_carrier G
        ==> {t | t IN H /\
                 group_mul G (group_inv G y) (group_mul G t y) IN U}
            subgroup_of G /\
            {t | t IN H /\
                 group_mul G (group_inv G y) (group_mul G t y) IN U}
            SUBSET H /\
            compact_in top
             {t | t IN H /\
                  group_mul G (group_inv G y) (group_mul G t y) IN U} /\
            open_in (subtopology top H)
             {t | t IN H /\
                  group_mul G (group_inv G y) (group_mul G t y) IN U} /\
            &0 < measure_value nu
             {t | t IN H /\
                  group_mul G (group_inv G y) (group_mul G t y) IN U} /\
            (!a. a IN Z /\
                 a IN {t | t IN H /\
                           group_mul G (group_inv G y)
                             (group_mul G t y) IN U}
                 ==> a = group_id G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `U:A->bool`; `y:A`]
    CBDO_STAB_SUBGROUP) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `U:A->bool`; `y:A`] CBDO_STAB_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 2)) THEN
  EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[]);;

(* (The number of cosets of Z St(y) in H) * nu(St(y)) does not depend on y.  *)

let CBDO_COVOLUME_POINTS = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space) H U Z y x0.
        topological_group G top /\ hausdorff_space top /\
        H subgroup_of G /\ closed_in top H /\
        (!x z. x IN H /\ z IN H ==> group_mul G x z = group_mul G z x) /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        U subgroup_of G /\ open_in top U /\ compact_in top U /\
        Z subgroup_of G /\ Z SUBSET H /\
        (!a x. a IN Z /\ x IN group_carrier G /\
               group_mul G (group_inv G x) (group_mul G a x) IN U
               ==> a = group_id G) /\
        y IN group_carrier G /\ x0 IN group_carrier G /\
        FINITE {left_coset G t
                 (group_setmul G Z
                   {t | t IN H /\
                        group_mul G (group_inv G y) (group_mul G t y) IN U}) |
                t | t IN H}
        ==> FINITE {left_coset G t
                     (group_setmul G Z
                       {t | t IN H /\
                            group_mul G (group_inv G x0)
                              (group_mul G t x0) IN U}) |
                    t | t IN H} /\
            &(CARD {left_coset G t
                     (group_setmul G Z
                       {t | t IN H /\
                            group_mul G (group_inv G x0)
                              (group_mul G t x0) IN U}) |
                    t | t IN H}) *
            measure_value nu
              {t | t IN H /\
                   group_mul G (group_inv G x0) (group_mul G t x0) IN U} =
            &(CARD {left_coset G t
                     (group_setmul G Z
                       {t | t IN H /\
                            group_mul G (group_inv G y)
                              (group_mul G t y) IN U}) |
                    t | t IN H}) *
            measure_value nu
              {t | t IN H /\
                   group_mul G (group_inv G y) (group_mul G t y) IN U}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `U:A->bool`; `Z:A->bool`; `y:A`]
    CBDO_STAB_FACTS) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `nu:A measure_space`;
                 `H:A->bool`; `U:A->bool`; `Z:A->bool`; `x0:A`]
    CBDO_STAB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CBDO_COVOLUME_INDEPENDENT THEN
  EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[]);;

(* The value of the second of two coupled measures (twisted_coupled at the   *)
(* identity) on a subset of its carrier.                                     *)

let CBDO_COUPLED_VALUE = prove
 (`!(G':B group) (jm:A->B) (nu1:A measure_space) (nu2:B measure_space) Ts.
        (!x. x IN measure_carrier nu1 ==> jm x IN group_carrier G') /\
        measure_carrier nu2 SUBSET group_carrier G' /\
        twisted_coupled G' jm (group_id G') nu1 nu2 /\
        Ts SUBSET measure_carrier nu2
        ==> measure_value nu2 Ts =
            measure_value nu1 {x | x IN measure_carrier nu1 /\ jm x IN Ts}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[twisted_coupled] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM
    `measure_value:(B)measure_space->(B->bool)->real`) THEN
  DISCH_THEN(MP_TAC o C AP_THM `Ts:B->bool`) THEN
  MP_TAC(ISPECL [`jm:A->B`; `group_carrier (G':B group)`;
                 `nu1:A measure_space`] PUSHFORWARD_MEASURE) THEN
  MP_TAC(ISPECL
   [`\t:B. group_mul G' (group_inv G' (group_id G'))
                        (group_mul G' t (group_id G'))`;
    `group_carrier (G':B group)`; `nu2:B measure_space`]
   PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G'` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `(Ts:B->bool) SUBSET group_carrier G'` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN measure_carrier nu2 /\ x IN group_carrier G'`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID];
    STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G'` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `x:B` (concl th) && not(is_conj(concl th)) &&
      can (find_term (fun t -> t = `Ts:B->bool`)) (concl th))) THEN
    ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_MUL_RID; GROUP_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The generic theorem: a twisted orbital integral as a normalized sum       *)
(* over representatives modulo a discrete subgroup Z of the twisted          *)
(* centralizer.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The function x |-> psi(x^-1 d s(x)) is invariant under H on the left and  *)
(* under U on the right.                                                     *)

let CBDO_TWISTED_ORBIT_FN_INVARIANT = prove
 (`!(G:A group) (s:A->A) H U d (psi:A->real^N) t x u.
        group_homomorphism(G,G) s /\ H SUBSET group_carrier G /\
        U subgroup_of G /\ IMAGE s U SUBSET U /\ d IN group_carrier G /\
        (!y u1 u2. y IN group_carrier G /\ u1 IN U /\ u2 IN U
                   ==> psi(group_mul G (group_mul G u1 y) u2) = psi y) /\
        (!t. t IN H
             ==> group_mul G (group_mul G t d) (group_inv G (s t)) = d) /\
        t IN H /\ x IN group_carrier G /\ u IN U
        ==> psi(group_mul G
                 (group_inv G (group_mul G (group_mul G t x) u))
                 (group_mul G d (s (group_mul G (group_mul G t x) u)))) =
            psi(group_mul G (group_inv G x) (group_mul G d (s x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
  SUBGOAL_THEN
   `(t:A) IN group_carrier G /\ u IN group_carrier G /\
    (s:A->A) t IN group_carrier G /\ s x IN group_carrier G /\
    s u IN group_carrier G /\ s u IN U /\ group_inv G u IN U`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G (group_mul G (group_mul G t x) u))
      (group_mul G d
        (group_mul G (group_mul G ((s:A->A) t) (s x)) (s u))) =
    group_mul G
      (group_mul G (group_inv G u)
        (group_mul G (group_inv G x) (group_mul G d (s x))))
      (s u)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t:A` o check (fun th ->
      is_forall(concl th) &&
      length(fst(strip_forall(concl th))) = 1 &&
      is_imp(snd(strip_forall(concl th))) &&
      is_eq(rand(snd(strip_forall(concl th)))) &&
      rand(rand(snd(strip_forall(concl th)))) = `d:A`)) THEN
    ASM_REWRITE_TAC[] THEN GROUP_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]]);;

(* From representatives P modulo Z and U to representatives S modulo H and   *)
(* U: the sum over S weighted by 1 / nu(St(y)) is the sum over P divided by  *)
(* index * measure at x0.                                                    *)

let CBDO_ORBIT_SUM_REGROUP = prove
 (`!(G:A group) (top:A topology) (nu:A measure_space)
    (H:A->bool) (U:A->bool) (Z:A->bool) (P:A->bool) (x0:A) (w:A->real^N).
        topological_group G top /\ hausdorff_space top /\
        H subgroup_of G /\ closed_in top H /\
        (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
        haar_measure (subgroup_generated G H) (subtopology top H) nu /\
        U subgroup_of G /\ open_in top U /\ compact_in top U /\
        Z subgroup_of G /\ Z SUBSET H /\
        (!a x. a IN Z /\ x IN group_carrier G /\
               group_mul G (group_inv G x) (group_mul G a x) IN U
               ==> a = group_id G) /\
        FINITE P /\ P SUBSET group_carrier G /\
        (!x y a u. x IN P /\ y IN P /\ a IN Z /\ u IN U /\
                   y = group_mul G (group_mul G a x) u ==> y = x) /\
        (!t x u. t IN H /\ x IN group_carrier G /\ u IN U
                 ==> w(group_mul G (group_mul G t x) u) = w x) /\
        (!x. x IN group_carrier G /\ ~(w x = vec 0)
             ==> ?y a u. y IN P /\ a IN Z /\ u IN U /\
                         x = group_mul G (group_mul G a y) u) /\
        x0 IN group_carrier G
        ==> ?S. FINITE S /\ S SUBSET group_carrier G /\
                (!x y t v. x IN S /\ y IN S /\ t IN H /\ v IN U /\
                           y = group_mul G (group_mul G t x) v ==> y = x) /\
                (!x. x IN group_carrier G /\ ~(w x = vec 0)
                     ==> ?y t v. y IN S /\ t IN H /\ v IN U /\
                                 x = group_mul G (group_mul G t y) v) /\
                vsum S (\y. inv(measure_value nu
                             {t | t IN H /\
                                  group_mul G (group_inv G y)
                                    (group_mul G t y) IN U}) % w y) =
                inv(&(CARD {left_coset G t
                              (group_setmul G Z
                                {t | t IN H /\
                                     group_mul G (group_inv G x0)
                                       (group_mul G t x0) IN U}) |
                            t | t IN H}) *
                    measure_value nu
                      {t | t IN H /\
                           group_mul G (group_inv G x0)
                             (group_mul G t x0) IN U}) %
                vsum P w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `H SUBSET group_carrier (G:A group) /\ U SUBSET group_carrier G /\
    Z SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "winv" o check (fun th ->
    is_forall(concl th) &&
    (let vs,b = strip_forall(concl th) in
     length vs = 3 && is_imp b && is_eq(rand b) &&
     type_of(rand(rand b)) = `:real^N`))) THEN
  FIRST_X_ASSUM(LABEL_TAC "cover" o check (fun th ->
    is_forall(concl th) &&
    (let vs,b = strip_forall(concl th) in
     length vs = 1 && is_imp b && is_exists(rand b)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "ineq" o check (fun th ->
    is_forall(concl th) &&
    length(fst(strip_forall(concl th))) = 4)) THEN
  FIRST_X_ASSUM(LABEL_TAC "ztriv" o check (fun th ->
    is_forall(concl th) &&
    (let vs,b = strip_forall(concl th) in
     length vs = 2 && is_imp b && is_eq(rand b) &&
     rand(rand b) = `group_id G:A`))) THEN
  SUBGOAL_THEN
   `(!t x. t IN H /\ x IN group_carrier G
           ==> (w:A->real^N)(group_mul G t x) = w x)`
  (LABEL_TAC "winv1") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `group_id G:A IN U /\ (t:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
    USE_THEN "winv" (MP_TAC o SPECL [`t:A`; `x:A`; `group_id G:A`]) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    CBDO_ASM_SIMP_TAC[GROUP_MUL_RID; GROUP_MUL];
    ALL_TAC] THEN
  (* Representatives of the support of w on P modulo H and U. *)
  MP_TAC(ISPECL
   [`\(x:A) (z:A). ?t v. t IN H /\ v IN U /\
                         z = group_mul G (group_mul G t x) v`;
    `{x:A | x IN P /\ ~((w:A->real^N) x = vec 0)}`]
   (INST_TYPE [`:N`,`:N`] CBDO_VSUM_CLASS_REPRESENTATIVES)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      X_GEN_TAC `x:A` THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
      SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      CBDO_ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID] THEN
      ASM_SMT_TAC[subgroup_of];
      MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:A) IN group_carrier G /\ z IN group_carrier G /\
        t IN group_carrier G /\ v IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`group_inv G t:A`; `group_inv G v:A`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[subgroup_of];
        ASM_SMT_TAC[subgroup_of];
        UNDISCH_TAC `z:A = group_mul G (group_mul G t x) v` THEN
        GROUP_TAC];
      MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `t2:A` (X_CHOOSE_THEN `v2:A`
        STRIP_ASSUME_TAC)) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `t1:A` (X_CHOOSE_THEN `v1:A`
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN
       `(x:A) IN group_carrier G /\ t1 IN group_carrier G /\
        v1 IN group_carrier G /\ t2 IN group_carrier G /\
        v2 IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul G t2 t1:A`; `group_mul G v1 v2:A`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[subgroup_of];
        ASM_SMT_TAC[subgroup_of];
        ASM_REWRITE_TAC[] THEN GROUP_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A->bool` (CONJUNCTS_THEN2
   (LABEL_TAC "s_sub" o REWRITE_RULE[SUBSET; IN_ELIM_THM])
   (CONJUNCTS_THEN2 (LABEL_TAC "s_ineq") (CONJUNCTS_THEN2
     (LABEL_TAC "s_cover") (LABEL_TAC "s_sum"))))) THEN
  EXISTS_TAC `S:A->bool` THEN
  SUBGOAL_THEN
   `!y:A. y IN S ==> y IN P /\ ~((w:A->real^N) y = vec 0) /\
                     y IN group_carrier G`
  (LABEL_TAC "s_in") THENL
   [X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    USE_THEN "s_sub" (MP_TAC o SPEC `y:A`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(P:A->bool) SUBSET group_carrier G` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:A->bool` THEN
    ASM_REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "s_ineq" MATCH_MP_TAC THEN ASM_SMT_TAC[];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    USE_THEN "cover" (MP_TAC o SPEC `x:A`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `y0:A` (X_CHOOSE_THEN `a:A`
      (X_CHOOSE_THEN `u:A` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `(y0:A) IN group_carrier G /\ a IN H /\ a IN group_carrier G /\
      u IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "s_cover" (MP_TAC o SPEC `y0:A`) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      USE_THEN "winv" (MP_TAC o SPECL [`a:A`; `y0:A`; `u:A`]) THEN
      CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `(t:A) IN group_carrier G /\ v IN group_carrier G /\
      y IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`y:A`; `group_mul G a (group_inv G t):A`;
      `group_mul G (group_inv G v) u:A`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[subgroup_of];
      ASM_SMT_TAC[subgroup_of];
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
      UNDISCH_TAC `y:A = group_mul G (group_mul G t y0) v` THEN
      GROUP_TAC];
    ALL_TAC] THEN
  (* The sum. *)
  SUBGOAL_THEN
   `vsum P (w:A->real^N) =
    vsum {x | x IN P /\ ~(w x = vec 0)} w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  USE_THEN "s_sum" (MP_TAC o SPEC `w:A->real^N`) THEN ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `z:A`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "winv" MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM VSUM_LMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  USE_THEN "s_in" (MP_TAC o SPEC `y:A`) THEN
  CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x:A | (x IN P /\ ~((w:A->real^N) x = vec 0)) /\
           ?t v. t IN H /\ v IN U /\ x = group_mul G (group_mul G t y) v} =
    {x | x IN P /\
         ?t u. t IN H /\ u IN U /\ x = group_mul G (group_mul G t y) u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `x:A` THEN
    EQ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN MP_TAC th) THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` (X_CHOOSE_THEN `u:A`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "winv" (MP_TAC o SPECL [`t:A`; `y:A`; `u:A`]) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `x:A`)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `H:A->bool`; `U:A->bool`; `Z:A->bool`;
                 `P:A->bool`; `y:A`] CBDO_ORBIT_COSET_COUNT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:A` THEN DISCH_TAC THEN
    USE_THEN "cover" MATCH_MP_TAC THEN
    SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    CBDO_ASM_SIMP_TAC[GROUP_MUL] THEN
    USE_THEN "winv1" (fun th -> CBDO_ASM_SIMP_TAC[th]);
    REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC] THEN
  ABBREV_TAC
   `n = CARD {x:A | x IN P /\
                    ?t u. t IN H /\ u IN U /\
                          x = group_mul G (group_mul G t y) u}` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN
    SUBGOAL_THEN
     `FINITE {x:A | x IN P /\
                    ?t u. t IN H /\ u IN U /\
                          x = group_mul G (group_mul G t y) u}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    CBDO_ASM_SIMP_TAC[CARD_EQ_0] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `y:A` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`group_id G:A`; `group_id G:A`] THEN
    CBDO_ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID] THEN
    ASM_SMT_TAC[subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `nu:A measure_space`; `H:A->bool`;
    `U:A->bool`; `Z:A->bool`; `y:A`; `x0:A`] CBDO_COVOLUME_POINTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ztriv" ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `nu:A measure_space`; `H:A->bool`;
    `U:A->bool`; `Z:A->bool`; `y:A`] CBDO_STAB_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "ztriv" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
  UNDISCH_TAC `~(n = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SPEC_TAC(`measure_value nu
             {t:A | t IN H /\
                    group_mul G (group_inv G y) (group_mul G t y) IN U}`,
           `m:real`) THEN
  CONV_TAC REAL_FIELD);;

(* The twisted orbital integral as a normalized sum over representatives     *)
(* modulo Z and U.                                                           *)

let TWISTED_ORBITAL_INTEGRAL_ORBIT_SUM = prove
 (`!(G:A group) (top:A topology) (s:A->A) (mu:A measure_space)
     (nu:A measure_space) (H:A->bool) (U:A->bool) (Z:A->bool) (P:A->bool)
     (d:A) (x0:A) (psi:A->real^N).
      haar_measure G top mu /\
      H subgroup_of G /\ closed_in top H /\
      (!x y. x IN H /\ y IN H ==> group_mul G x y = group_mul G y x) /\
      haar_measure (subgroup_generated G H) (subtopology top H) nu /\
      U subgroup_of G /\ open_in top U /\ compact_in top U /\
      measure_value mu U = &1 /\ d IN group_carrier G /\
      group_homomorphism(G,G) s /\ IMAGE s U SUBSET U /\
      (!y u1 u2. y IN group_carrier G /\ u1 IN U /\ u2 IN U
                 ==> psi(group_mul G (group_mul G u1 y) u2) = psi y) /\
      (!t. t IN H ==> group_mul G (group_mul G t d) (group_inv G (s t)) = d) /\
      Z subgroup_of G /\ Z SUBSET H /\
      (!a x. a IN Z /\ x IN group_carrier G /\
             group_mul G (group_inv G x) (group_mul G a x) IN U
             ==> a = group_id G) /\
      FINITE P /\ P SUBSET group_carrier G /\
      (!x y a u. x IN P /\ y IN P /\ a IN Z /\ u IN U /\
                 y = group_mul G (group_mul G a x) u ==> y = x) /\
      (!x. x IN group_carrier G /\
           ~(psi(group_mul G (group_inv G x) (group_mul G d (s x))) = vec 0)
           ==> ?y a u. y IN P /\ a IN Z /\ u IN U /\
                       x = group_mul G (group_mul G a y) u) /\
      x0 IN group_carrier G
      ==> is_twisted_orbital_integral_on G top s d mu nu psi
            (inv(&(CARD {left_coset (G) t (group_setmul (G) (Z) ({t | t IN H /\
                group_mul (G) (group_inv (G) x0) (group_mul (G) t x0) IN U})) |
                t | t IN H}) * measure_value nu ({t | t IN H /\ group_mul (G)
                (group_inv (G) x0) (group_mul (G) t x0) IN U})) %
             vsum P (\y. psi(group_mul G (group_inv G y) (group_mul G d (s
                 y)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topological_group G (top:A topology) /\ hausdorff_space top`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `haar_measure G top (mu:A measure_space)` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN `H SUBSET group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `nu:A measure_space`; `H:A->bool`;
    `U:A->bool`; `Z:A->bool`; `P:A->bool`; `x0:A`;
    `\x:A. (psi:A->real^N)
            (group_mul G (group_inv G x) (group_mul G d (s x)))`]
   CBDO_ORBIT_SUM_REGROUP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CBDO_TWISTED_ORBIT_FN_INVARIANT THEN
    MAP_EVERY EXISTS_TAC [`H:A->bool`; `U:A->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && type_of(lhs(concl th)) = `:real^N`)) THEN
  MATCH_MP_TAC IS_TWISTED_ORBITAL_INTEGRAL_ON_COSET_SUM THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The dictionary between GL2(K) and the tree: the stabilizer of the         *)
(* standard vertex, Cartan cells against determinant and distance.           *)
(* ------------------------------------------------------------------------- *)

(* Basic facts of a datum (R,K,h,p).                                         *)

let CBDO_DVR_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> field K /\ ring_homomorphism(R,K) h /\
            ring_monomorphism(R,K) h /\
            p IN ring_carrier R /\ h p IN ring_carrier K /\
            ring_unit K (h p) /\
            (!m:int. ring_unit K (group_zpow (unit_group K) (h p) m)) /\
            (!m:int. group_zpow (unit_group K) (h p) m IN ring_carrier K) /\
            standard_lattice_vertex (R,K) h IN lattice_vertices (R,K) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  ASM_SIMP_TAC[STANDARD_LATTICE_VERTEX_IN_LATTICE_VERTICES] THEN
  SUBGOAL_THEN `(p:B) IN ring_carrier R /\ ~(p = ring_0 R)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_irreducible R (p:B)` THEN SIMP_TAC[ring_irreducible];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:B->A) p IN ring_carrier K` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit K ((h:B->A) p)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT] THEN ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [X_GEN_TAC `m:int` THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `m:int`]
      GROUP_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    MESON_TAC[RING_UNIT_IN_CARRIER]]);;

(* The valuation of the determinant: existence, uniqueness.                  *)

let CBDO_VDET_EXISTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (y:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        y IN group_carrier(general_linear_group K)
        ==> ?u k. ring_unit R u /\
                  ring_matrix_det K y =
                  ring_mul K (h u) (group_zpow (unit_group K) (h p) k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DVR_UNIT_ZPOW_EXISTS THEN
  ASM_REWRITE_TAC[RING_MATRIX_DET] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `(y:A^2^2) IN group_carrier(general_linear_group K)` THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; FIELD_UNIT] THEN
  SIMP_TAC[]);;

let CBDO_VDET_UNIQUE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) u u' (k:int) (k':int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        ring_unit R u /\ ring_unit R u' /\
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) =
        ring_mul K (h u') (group_zpow (unit_group K) (h p) k')
        ==> k = k'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u:B`; `k:int`]
    DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u':B`; `k':int`]
    DVR_UNIT_MUL_UNIFORMIZER_ZPOW) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* The elements of U lie in GL2(K), have unit determinant and fix v0.        *)

let CBDO_INTEGRAL_FIXES_STANDARD = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (y:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\
        y IN IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R))
        ==> y IN group_carrier(general_linear_group K) /\
            (?u. ring_unit R u /\ ring_matrix_det K y = h u) /\
            lattice_vertex_action K y (standard_lattice_vertex (R,K) h) =
            standard_lattice_vertex (R,K) h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `y0:B^2^2` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `ring_matrix_map (h:B->A) (y0:B^2^2) IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[GENERAL_LINEAR_GROUP; IN_ELIM_THM] o check (fun th ->
      free_in `y0:B^2^2` (concl th) &&
      not(free_in `h:B->A` (concl th)))) THEN
  SUBGOAL_THEN
   `ring_matrix_det K (ring_matrix_map (h:B->A) (y0:B^2^2)) =
    h(ring_matrix_det R y0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_DET_MAP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `ring_matrix_det R (y0:B^2^2)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LATTICE_VERTEX_ACTION_STANDARD_INTEGRAL THEN
  EXISTS_TAC `ring_matrix_det R (y0:B^2^2)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT] THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  UNDISCH_TAC `ring_matrix R (y0:B^2^2)` THEN REWRITE_TAC[ring_matrix] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The action on the vertices: closure, identity, composition, isometry.     *)

let CBDO_ACTION_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A).
        ring_homomorphism(R,K) h
        ==> (!(g:A^2^2) x.
                g IN group_carrier(general_linear_group K) /\
                x IN lattice_vertices (R,K) h
                ==> lattice_vertex_action K g x IN lattice_vertices (R,K) h) /\
            (!x. x IN lattice_vertices (R,K) h
                 ==> lattice_vertex_action K
                       (group_id(general_linear_group K):A^2^2) x = x) /\
            (!(g:A^2^2) g' x.
                g IN group_carrier(general_linear_group K) /\
                g' IN group_carrier(general_linear_group K) /\
                x IN lattice_vertices (R,K) h
                ==> lattice_vertex_action K
                      (group_mul (general_linear_group K) g g') x =
                    lattice_vertex_action K g
                      (lattice_vertex_action K g' x)) /\
            (!(g:A^2^2) x y.
                g IN group_carrier(general_linear_group K) /\
                x IN lattice_vertices (R,K) h /\
                y IN lattice_vertices (R,K) h
                ==> graph_distance (bruhat_tits_edges (R,K) h)
                      (lattice_vertex_action K g x)
                      (lattice_vertex_action K g y) =
                    graph_distance (bruhat_tits_edges (R,K) h) x y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GRAPH_ACTION_BRUHAT_TITS_EDGES) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN
    MP_TAC(CONJUNCT1(GEN_REWRITE_RULE I [graph_action] th))) THEN
  REWRITE_TAC[group_action] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GRAPH_ACTION_DISTANCE THEN
  MAP_EVERY EXISTS_TAC
   [`general_linear_group (K:A ring):(A^2^2)group`;
    `lattice_vertices (R:B ring,K:A ring) h`] THEN
  ASM_REWRITE_TAC[]);;

(* The stabilizer of the standard vertex is p^Z U.                           *)

let GL2_STANDARD_VERTEX_STABILIZER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (x:A^2^2).
      DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
      x IN group_carrier(general_linear_group K)
      ==> (lattice_vertex_action K x (standard_lattice_vertex (R,K) h) =
          standard_lattice_vertex (R,K) h <=>
           ?m y. y IN IMAGE (ring_matrix_map h)
               (group_carrier(general_linear_group R)) /\
                 x = ring_matrix_mul K (ring_matrix_scalar K (group_zpow
                     (unit_group K) (h p) m)) y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A^2^2`]
      CBDO_VDET_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:B` (X_CHOOSE_THEN `k:int`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A^2^2`]
      DVR_MAT2_NORMAL_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int`
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A^2^2`;
                   `u:B`; `k:int`; `e:int`]
      BRUHAT_TITS_DISTANCE_STANDARD_ACTION_NORMAL) THEN
    ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `k:int = e + e` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `&0:int = k - &2 * e` THEN INT_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul K (group_zpow (unit_group K) ((h:B->A) p) e)
                 (group_zpow (unit_group K) (h p) (--e)) = ring_1 K /\
      group_zpow (unit_group K) ((h:B->A) p) (e + e) =
      ring_mul K (group_zpow (unit_group K) (h p) e)
                 (group_zpow (unit_group K) (h p) e)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `e:int`]
        GROUP_ZPOW_NEG) THEN
      MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `e:int`; `e:int`]
        GROUP_ZPOW_ADD) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MUL_RINV];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_unit K (group_zpow (unit_group K) ((h:B->A) p) e) /\
      ring_unit K (group_zpow (unit_group K) ((h:B->A) p) (--e)) /\
      group_zpow (unit_group K) ((h:B->A) p) e IN ring_carrier K /\
      group_zpow (unit_group K) ((h:B->A) p) (--e) IN ring_carrier K`
    STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `z = group_zpow (unit_group K) ((h:B->A) p) e` THEN
    ABBREV_TAC `zi = group_zpow (unit_group K) ((h:B->A) p) (--e)` THEN
    SUBGOAL_THEN `ring_matrix K (x:A^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`e:int`; `ring_matrix_mul K (ring_matrix_scalar K (zi:A)) (x:A^2^2)`]
    THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CBDO_INTEGRAL_UNIT_DET_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`K:A ring`; `u:B`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_MATRIX_MUL_SCALAR; LAMBDA_BETA];
        ASM_SIMP_TAC[RING_MATRIX_DET_MUL; RING_MATRIX_SCALAR;
                     RING_MATRIX_DET_SCALAR; DIMINDEX_2] THEN
        MATCH_MP_TAC CBDO_SCALAR_NORMALIZE THEN
        ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER]];
      ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                   RING_MATRIX_SCALAR_MUL; RING_MATRIX_SCALAR_1;
                   RING_MATRIX_MUL_LID]];
    DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `y:A^2^2`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `y:A^2^2`]
      CBDO_INTEGRAL_FIXES_STANDARD) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                   `ring_matrix_scalar K
                     (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2`;
                   `y:A^2^2`; `standard_lattice_vertex (R:B ring,K:A ring) h`]
      LATTICE_VERTEX_ACTION_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_SCALAR THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN ASM_REWRITE_TAC[]]);;

(* The matrix t(m,r) and its determinant.                                    *)

let CBDO_CARTAN_DIAG = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (m:int) (r:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> group_mul (general_linear_group K)
              (group_zpow (general_linear_group K)
                 (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) m)
              (group_zpow (general_linear_group K)
                 (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) r) =
            ring_mat2 (group_zpow (unit_group K) (h p) m) (ring_0 K)
                      (ring_0 K) (group_zpow (unit_group K) (h p) r) /\
            ring_mat2 (group_zpow (unit_group K) (h p) m) (ring_0 K)
                      (ring_0 K) (group_zpow (unit_group K) (h p) r) IN
            group_carrier(general_linear_group K) /\
            ring_matrix_det K
             (ring_mat2 (group_zpow (unit_group K) (h p) m) (ring_0 K)
                        (ring_0 K) (group_zpow (unit_group K) (h p) r)) =
            ring_mul K (h(ring_1 R))
                       (group_zpow (unit_group K) (h p) (m + r))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CBDO_GL2_DIAG_ZPOW] THEN
  MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `m:int`; `r:int`]
    GROUP_ZPOW_ADD) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_unit K (group_zpow (unit_group K) ((h:B->A) p) m) /\
    ring_unit K (group_zpow (unit_group K) ((h:B->A) p) r) /\
    group_zpow (unit_group K) ((h:B->A) p) m IN ring_carrier K /\
    group_zpow (unit_group K) ((h:B->A) p) r IN ring_carrier K`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`group_zpow (unit_group K) ((h:B->A) p) r`,`b:A`) THEN
  SPEC_TAC(`group_zpow (unit_group K) ((h:B->A) p) m`,`a:A`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP);
              IN_GENERAL_LINEAR_GROUP_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_MATRIX_DET_MAT2; RING_0; RING_1;
               RING_MAT2_EQ; RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
               RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID; RING_MUL;
               RING_SUB_RZERO; RING_UNIT_MUL; RING_HOMOMORPHISM_1]);;

(* The distance from v0 to t(m,r) v0 is r - m, for m <= r.                   *)

let CBDO_CARTAN_DIAG_DISTANCE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (m:int) (r:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        m <= r
        ==> &(graph_distance (bruhat_tits_edges (R,K) h)
               (standard_lattice_vertex (R,K) h)
               (lattice_vertex_action K
                 (ring_mat2 (group_zpow (unit_group K) (h p) m) (ring_0 K)
                            (ring_0 K) (group_zpow (unit_group K) (h p) r))
                 (standard_lattice_vertex (R,K) h))):int = r - m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?n. r:int = m + &n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
  THENL
   [MP_TAC(SPEC `r - m:int` INT_OF_NUM_EXISTS) THEN
    ASM_REWRITE_TAC[INT_SUB_LE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(m + &n) - m:int = &n`; INT_OF_NUM_EQ] THEN
  MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `m:int`; `&n:int`]
    GROUP_ZPOW_ADD) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; GROUP_ZPOW_POW; UNIT_GROUP_POW] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_pow K ((h:B->A) p) n = h(ring_pow R p n) /\
    ring_pow R (p:B) n IN ring_carrier R /\
    ring_unit K ((h:B->A) (ring_pow R p n))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_POW] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_POW];
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[RING_UNIT_POW]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_unit K (group_zpow (unit_group K) ((h:B->A) p) m) /\
    group_zpow (unit_group K) ((h:B->A) p) m IN ring_carrier K`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q = ring_pow R (p:B) n` THEN
  ABBREV_TAC `a = group_zpow (unit_group K) ((h:B->A) p) m` THEN
  SUBGOAL_THEN `(h:B->A) q IN ring_carrier K` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (a:A) (ring_0 K) (ring_0 K) (ring_mul K a (h (q:B))):A^2^2 =
    ring_matrix_mul K (ring_matrix_scalar K a)
      (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_MATRIX_SCALAR_AS_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_MAT2; RING_0; RING_1; RING_MAT2_EQ;
                 RING_MUL_LZERO; RING_MUL_RZERO; RING_ADD_LZERO;
                 RING_ADD_RZERO; RING_MUL_LID; RING_MUL_RID; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) ((h:B->A) q):A^2^2 IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_LZERO;
                 RING_SUB_RZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                 `ring_matrix_scalar K (a:A):A^2^2`;
                 `ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K)
                            ((h:B->A) q):A^2^2`;
                 `standard_lattice_vertex (R:B ring,K:A ring) h`]
    LATTICE_VERTEX_ACTION_MUL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `a:A`;
                 `lattice_vertex_action K
                   (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K)
                              ((h:B->A) q):A^2^2)
                   (standard_lattice_vertex (R:B ring,K:A ring) h)`]
    LATTICE_VERTEX_ACTION_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LATTICE_VERTEX_ACTION_IN_LATTICE_VERTICES THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC BRUHAT_TITS_DISTANCE_STANDARD_ACTION_EQ THEN
  MAP_EVERY EXISTS_TAC [`p:B`; `ring_1 R:B`] THEN
  ASM_REWRITE_TAC[RING_UNIT_1; DIMINDEX_2; FORALL_1_2_2;
                  RING_MAT2_COMPONENT] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_1; RING_1];
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
    REWRITE_TAC[IN_IMAGE] THEN ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_LID;
                 RING_MUL_LZERO; RING_SUB_RZERO; RING_HOMOMORPHISM_1];
    MAP_EVERY EXISTS_TAC [`1`; `1`; `ring_1 R:B`] THEN
    ASM_SIMP_TAC[RING_MAT2_COMPONENT; RING_UNIT_1; RING_HOMOMORPHISM_1] THEN
    ARITH_TAC]);;

(* The elements of the cell U t(m,r) U: determinant and distance.            *)

let CBDO_CARTAN_CELL_IMP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (y:A^2^2) (m:int) (r:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        m <= r /\
        y IN group_setmul (general_linear_group K)
              (right_coset (general_linear_group K)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group R)))
                (group_mul (general_linear_group K)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) m)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) r)))
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group R)))
        ==> y IN group_carrier(general_linear_group K) /\
            (?u. ring_unit R u /\
                 ring_matrix_det K y =
                 ring_mul K (h u)
                   (group_zpow (unit_group K) (h p) (m + r))) /\
            &(graph_distance (bruhat_tits_edges (R,K) h)
                 (standard_lattice_vertex (R,K) h)
                 (lattice_vertex_action K y
                   (standard_lattice_vertex (R,K) h))):int = r - m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A^2^2` (X_CHOOSE_THEN `b:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "act_in" (el 0 l) THEN LABEL_TAC "act_id" (el 1 l) THEN
    LABEL_TAC "act_mul" (el 2 l) THEN LABEL_TAC "act_dist" (el 3 l)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `m:int`; `r:int`]
    CBDO_CARTAN_DIAG_DISTANCE) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `m:int`; `r:int`]
    CBDO_CARTAN_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  ABBREV_TAC
   `t:A^2^2 =
    ring_mat2 (group_zpow (unit_group K) ((h:B->A) p) m) (ring_0 K)
              (ring_0 K) (group_zpow (unit_group K) (h p) r)` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `a:A^2^2`]
    CBDO_INTEGRAL_FIXES_STANDARD) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `b:A^2^2`]
    CBDO_INTEGRAL_FIXES_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `ub:B` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `ua:B` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `y:A^2^2`)) THEN
  SUBGOAL_THEN
   `group_mul (general_linear_group K) (a:A^2^2) t IN
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL];
    EXISTS_TAC `ring_mul R (ua:B) ub` THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
    SUBGOAL_THEN
     `ring_matrix_det K
       (group_mul (general_linear_group K)
         (group_mul (general_linear_group K) (a:A^2^2) t) b) =
      ring_mul K (ring_mul K (ring_matrix_det K a) (ring_matrix_det K t))
                 (ring_matrix_det K b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MUL; GENERAL_LINEAR_GROUP_IMP_RING_MATRIX;
                   RING_MATRIX_MUL];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; RING_UNIT_IN_CARRIER;
                 RING_HOMOMORPHISM_1] THEN
    MATCH_MP_TAC CBDO_RING_LEMMA_1 THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
    ASM_SIMP_TAC[] THEN
    USE_THEN "act_dist" (MP_TAC o SPECL
     [`a:A^2^2`; `standard_lattice_vertex (R:B ring,K:A ring) h`;
      `lattice_vertex_action K (t:A^2^2)
        (standard_lattice_vertex (R:B ring,K:A ring) h)`]) THEN
    CBDO_ANTS_TAC(ASM_SIMP_TAC[]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* Cartan cells against the valuation of the determinant and the distance.   *)

let GL2_CARTAN_CELL_DISTANCE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (y:A^2^2) u k m r.
      DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
      y IN group_carrier(general_linear_group K) /\ ring_unit R u /\
          ring_matrix_det K y = ring_mul K (h u) (group_zpow (unit_group K) (h
          p) k) /\ m <= r
      ==> (y IN group_setmul (general_linear_group K) (right_coset
          (general_linear_group K) (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) (group_mul
          (general_linear_group K) (group_zpow (general_linear_group K)
          (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) m) (group_zpow
          (general_linear_group K) (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K)
          (h p)) r))) (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) <=>
           m + r = k /\
           &(graph_distance (bruhat_tits_edges (R,K) h)
               (standard_lattice_vertex (R,K) h) (lattice_vertex_action K y
               (standard_lattice_vertex (R,K) h))) = r - m)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `y:A^2^2`;
                   `m:int`; `r:int`] CBDO_CARTAN_CELL_IMP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `u':B` STRIP_ASSUME_TAC)
      ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDO_VDET_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u':B`; `u:B`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `y:A^2^2`]
      GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `mn:int#int` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `y:A^2^2`;
                   `FST(mn:int#int)`; `SND(mn:int#int)`]
      CBDO_CARTAN_CELL_IMP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u':B` STRIP_ASSUME_TAC) MP_TAC)) THEN
    SUBGOAL_THEN `FST(mn:int#int) + SND mn = k` ASSUME_TAC THENL
     [MATCH_MP_TAC CBDO_VDET_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `u':B`; `u:B`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `FST(mn:int#int) = m /\ SND mn = r`
     (CONJUNCTS_THEN SUBST_ALL_TAC)
    THENL
     [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && type_of(lhs(concl th)) = `:int`))) THEN
      INT_ARITH_TAC;
      ASM_REWRITE_TAC[]]]);;

(* For y = x^-1 d f(x): the determinant has the valuation of that of d, and  *)
(* x (y v0) is the twisted image of x v0.                                    *)

let CBDO_TWISTED_CONJ_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (x:A^2^2)
    (d:A^2^2) u (k:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        x IN group_carrier(general_linear_group K) /\
        d IN group_carrier(general_linear_group K) /\
        ring_unit R u /\
        ring_matrix_det K d =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k)
        ==> ring_matrix_map f x IN group_carrier(general_linear_group K) /\
            group_mul (general_linear_group K)
              (group_inv (general_linear_group K) x)
              (group_mul (general_linear_group K) d (ring_matrix_map f x)) IN
            group_carrier(general_linear_group K) /\
            (?u'. ring_unit R u' /\
                  ring_matrix_det K
                   (group_mul (general_linear_group K)
                     (group_inv (general_linear_group K) x)
                     (group_mul (general_linear_group K) d
                        (ring_matrix_map f x))) =
                  ring_mul K (h u') (group_zpow (unit_group K) (h p) k)) /\
            lattice_vertex_action K x
             (lattice_vertex_action K
               (group_mul (general_linear_group K)
                 (group_inv (general_linear_group K) x)
                 (group_mul (general_linear_group K) d (ring_matrix_map f x)))
               (standard_lattice_vertex (R,K) h)) =
            lattice_vertex_twisted_action K d f
              (lattice_vertex_action K x (standard_lattice_vertex (R,K) h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "act_in" (el 0 l) THEN LABEL_TAC "act_id" (el 1 l) THEN
    LABEL_TAC "act_mul" (el 2 l) THEN LABEL_TAC "act_dist" (el 3 l)) THEN
  SUBGOAL_THEN
   `ring_homomorphism(K,K) (f:A->A) /\ ring_homomorphism(R,R) (g:B->B) /\
    (!r. r IN ring_carrier R ==> f((h:B->A) r) = h(g r))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R:B ring,K:A ring),h) (f,g)` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  SUBGOAL_THEN `ring_matrix_map (f:A->A) (x:A^2^2) IN group_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    MATCH_MP_TAC RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP THEN
    EXISTS_TAC `K:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G (group_inv G x)
      (group_mul G d (ring_matrix_map (f:A->A) (x:A^2^2))) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
      (INST_TYPE [`:2`,`:N`] GENERAL_LINEAR_GROUP_DET_VALUATION)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `vdet:A^2^2->int` (CONJUNCTS_THEN2
      ASSUME_TAC (LABEL_TAC "vd"))) THEN
    USE_THEN "vd" (fun th ->
      MP_TAC(SPECL
       [`group_mul G (group_inv G x)
          (group_mul G d (ring_matrix_map (f:A->A) (x:A^2^2))):A^2^2`;
        `k:int`] th)) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `(vdet:A^2^2->int)
        (group_mul G (group_inv G x)
          (group_mul G d (ring_matrix_map (f:A->A) (x:A^2^2)))) =
      --(vdet x) + (vdet d + vdet(ring_matrix_map f x))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        MP_TAC(REWRITE_RULE[INTEGER_GROUP]
                (MATCH_MP GROUP_HOMOMORPHISM_INV th)) THEN
        MP_TAC(REWRITE_RULE[INTEGER_GROUP]
                (MATCH_MP GROUP_HOMOMORPHISM_MUL th))) THEN
      REMOVE_THEN "vd" (K ALL_TAC) THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `(vdet:A^2^2->int) d = k` SUBST1_TAC THENL
     [USE_THEN "vd" (fun th -> ASM_SIMP_TAC[th]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(vdet:A^2^2->int) (ring_matrix_map (f:A->A) x) = vdet x`
    SUBST1_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
    USE_THEN "vd" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "vd" (MP_TAC o SPECL [`x:A^2^2`; `(vdet:A^2^2->int) x`]) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ux:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(g:B->B) ux` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix K (x:A^2^2)` ASSUME_TAC THENL
     [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
    SUBGOAL_THEN `(ux:B) IN ring_carrier R /\ (h:B->A) ux IN ring_carrier K`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_UNIT_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAP; RING_HOMOMORPHISM_MUL] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `unit_group (K:A ring)`;
                   `f:A->A`] GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `(vdet:A^2^2->int) x`]) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_vertex_twisted_action K (d:A^2^2) (f:A->A)
      (lattice_vertex_action K (x:A^2^2)
        (standard_lattice_vertex (R:B ring,K:A ring) h)) =
    lattice_vertex_action K d
      (lattice_vertex_action K (ring_matrix_map f x)
        (standard_lattice_vertex (R,K) h))`
  SUBST1_TAC THENL
   [REWRITE_TAC[lattice_vertex_twisted_action] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `x:A^2^2`;
                   `standard_lattice_vertex (R:B ring,K:A ring) h`]
      LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "G" THEN
      ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_GAL_ACTION_STANDARD THEN
    EXISTS_TAC `g:B->B` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "act_mul" (fun th ->
    ASM_SIMP_TAC[GSYM th; GROUP_MUL; GROUP_INV]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(x:A^2^2) IN group_carrier G /\ d IN group_carrier G /\
    ring_matrix_map (f:A->A) x IN group_carrier G`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`ring_matrix_map (f:A->A) (x:A^2^2)`,`z:A^2^2`) THEN
  REPEAT STRIP_TAC THEN GROUP_TAC);;

(* The twisted form: the cell of x^-1 d f(x) against the displacement of the *)
(* vertex x v0.                                                              *)

let GL2_TWISTED_CARTAN_CELL_DISTANCE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (x:A^2^2) (d:A^2^2)
    u k m r.
      DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
      lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
      x IN group_carrier(general_linear_group K) /\ d IN
          group_carrier(general_linear_group K) /\ ring_unit R u /\
          ring_matrix_det K d = ring_mul K (h u) (group_zpow (unit_group K) (h
          p) k) /\ m <= r
      ==> (group_mul (general_linear_group K) (group_inv (general_linear_group
          K) x) (group_mul (general_linear_group K) d (ring_matrix_map f x)) IN
           group_setmul (general_linear_group K) (right_coset
               (general_linear_group K) (IMAGE (ring_matrix_map h)
               (group_carrier(general_linear_group R))) (group_mul
               (general_linear_group K) (group_zpow (general_linear_group K)
               (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) m)
               (group_zpow (general_linear_group K) (ring_mat2 (ring_1 K)
               (ring_0 K) (ring_0 K) (h p)) r))) (IMAGE (ring_matrix_map h)
               (group_carrier(general_linear_group R))) <=>
           m + r = k /\
           &(graph_distance (bruhat_tits_edges (R,K) h) (lattice_vertex_action
               K x (standard_lattice_vertex (R,K) h))
               (lattice_vertex_twisted_action K d f (lattice_vertex_action K x
               (standard_lattice_vertex (R,K) h)))) = r - m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`;
                 `x:A^2^2`; `d:A^2^2`; `u:B`; `k:int`]
    CBDO_TWISTED_CONJ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `u':B` STRIP_ASSUME_TAC)
     (SUBST1_TAC o SYM)))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC (el 0 l) THEN ASSUME_TAC (el 3 l)) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC GL2_CARTAN_CELL_DISTANCE THEN
  EXISTS_TAC `u':B` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The scalars p^m; vertices as cosets; the twisted centralizer acts on      *)
(* the sets of vertices of given displacement, which are finite.             *)
(* ------------------------------------------------------------------------- *)

(* The scalars p^m: a central subgroup that acts trivially on the tree and   *)
(* meets U trivially.                                                        *)

let CBDO_SCALAR_GROUP_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p
        ==> IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int)
            subgroup_of general_linear_group K /\
            (!a x. a IN IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int) /\
                   x IN group_carrier(general_linear_group K)
                   ==> group_mul (general_linear_group K) a x =
                       group_mul (general_linear_group K) x a) /\
            (!a x. a IN IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int) /\
                   x IN lattice_vertices (R,K) h
                   ==> lattice_vertex_action K a x = x) /\
            (!a. a IN IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int) /\
                 a IN IMAGE (ring_matrix_map h)
                            (group_carrier(general_linear_group R))
                 ==> a = group_id(general_linear_group K))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`integer_group`; `general_linear_group (K:A ring):(A^2^2)group`;
      `\m. (ring_matrix_scalar K
             (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2)`]
     SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image; INTEGER_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; INTEGER_GROUP;
                IN_UNIV; el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_GENERAL_LINEAR_GROUP;
                 RING_MATRIX_SCALAR_MUL] THEN
    REPEAT GEN_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `x:int`; `y:int`]
      GROUP_ZPOW_ADD) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_UNIV;
                el 3 (CONJUNCTS GENERAL_LINEAR_GROUP)] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_MESON_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LATTICE_VERTEX_ACTION_SCALAR THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`; `h:B->A`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`;
                   `ring_matrix_scalar K
                     (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2`]
      CBDO_INTEGRAL_FIXES_STANDARD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u:B` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    SUBGOAL_THEN `m + m:int = &0` ASSUME_TAC THENL
     [MATCH_MP_TAC CBDO_VDET_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `ring_1 R:B`; `u:B`] THEN
      ASM_REWRITE_TAC[RING_UNIT_1; GROUP_ZPOW_0; UNIT_GROUP] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `(h:B->A) u`)) THEN
      MP_TAC(ISPECL [`unit_group (K:A ring)`; `(h:B->A) p`; `m:int`; `m:int`]
        GROUP_ZPOW_ADD) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_SCALAR; DIMINDEX_2; RING_POW_2;
                   RING_HOMOMORPHISM_1; RING_MUL_LID; RING_MUL_RID;
                   RING_MUL; RING_MATRIX_DET];
      ALL_TAC] THEN
    SUBGOAL_THEN `m:int = &0` SUBST1_TAC THENL
     [UNDISCH_TAC `m + m:int = &0` THEN INT_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GROUP_ZPOW_0; UNIT_GROUP; RING_MATRIX_SCALAR_1;
                GENERAL_LINEAR_GROUP]]);;

(* The scalars p^m are fixed by f and lie in every twisted centralizer.      *)

let CBDO_SCALAR_TWISTED_CENTRALIZER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (d:A^2^2) a.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        d IN group_carrier(general_linear_group K) /\
        a IN IMAGE (\m. (ring_matrix_scalar K
                          (group_zpow (unit_group K) (h p) m):A^2^2)) (:int)
        ==> a IN group_carrier(general_linear_group K) /\
            ring_matrix_map f a = a /\
            group_mul (general_linear_group K)
              (group_mul (general_linear_group K) a d)
              (group_inv (general_linear_group K) (ring_matrix_map f a)) = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDO_SCALAR_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (MP_TAC o SPECL [`a:A^2^2`; `d:A^2^2`]) (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(a:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix_map (f:A->A) (a:A^2^2) = a` ASSUME_TAC THENL
   [UNDISCH_TAC
     `(a:A^2^2) IN IMAGE (\m. (ring_matrix_scalar K
         (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2)) (:int)` THEN
    SPEC_TAC(`a:A^2^2`,`a:A^2^2`) THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `m:int` THEN
    SUBGOAL_THEN
     `ring_homomorphism(K,K) (f:A->A) /\
      (!r. r IN ring_carrier R ==> f((h:B->A) r) = h((g:B->B) r))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `lattice_integral_aut ((R:B ring,K:A ring),h) (f,g)` THEN
      REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
      MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`K:A ring`; `K:A ring`; `f:A->A`;
                   `group_zpow (unit_group K) ((h:B->A) p) m`]
      (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `unit_group (K:A ring)`;
                   `f:A->A`] GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `m:int`]) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) = `ring_matrix_map (f:A->A) (a:A^2^2)`)) THEN
  UNDISCH_TAC
   `group_mul (general_linear_group K) (a:A^2^2) d =
    group_mul (general_linear_group K) d a` THEN
  GROUP_TAC);;

(* If x v0 = y v0 then x = a y v with a scalar a = p^m and v in U.           *)

let CBDO_VERTEX_EQ_IMP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (x:A^2^2) (y:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        x IN group_carrier(general_linear_group K) /\
        y IN group_carrier(general_linear_group K) /\
        lattice_vertex_action K x (standard_lattice_vertex (R,K) h) =
        lattice_vertex_action K y (standard_lattice_vertex (R,K) h)
        ==> ?a v. a IN IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int) /\
                  v IN IMAGE (ring_matrix_map h)
                             (group_carrier(general_linear_group R)) /\
                  x = group_mul (general_linear_group K)
                        (group_mul (general_linear_group K) a y) v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "act_in" (el 0 l) THEN LABEL_TAC "act_id" (el 1 l) THEN
    LABEL_TAC "act_mul" (el 2 l) THEN LABEL_TAC "act_dist" (el 3 l)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDO_SCALAR_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "central") (K ALL_TAC))) THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `group_mul G (group_inv G y) (x:A^2^2)`]
    GL2_STANDARD_VERTEX_STABILIZER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [USE_THEN "act_mul" (MP_TAC o SPECL
     [`group_inv G y:A^2^2`; `x:A^2^2`;
      `standard_lattice_vertex (R:B ring,K:A ring) h`]) THEN
    CBDO_ANTS_TAC(ASM_SIMP_TAC[GROUP_INV]) THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "act_mul" (MP_TAC o SPECL
     [`group_inv G y:A^2^2`; `y:A^2^2`;
      `standard_lattice_vertex (R:B ring,K:A ring) h`]) THEN
    CBDO_ANTS_TAC(ASM_SIMP_TAC[GROUP_INV]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `group_mul G (group_inv G y) (y:A^2^2) = group_id G`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LINV]; ALL_TAC] THEN
    USE_THEN "act_id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `v:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_matrix_scalar K
      (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2`; `v:A^2^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN EXISTS_TAC `m:int` THEN REFL_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `a:A^2^2 = ring_matrix_scalar K
               (group_zpow (unit_group K) ((h:B->A) p) m)` THEN
  SUBGOAL_THEN
   `(a:A^2^2) IN IMAGE (\m. (ring_matrix_scalar K
         (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2)) (:int)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN EXISTS_TAC `m:int` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:A^2^2) IN group_carrier G /\ v IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[subgroup_of; SUBSET];
      EXPAND_TAC "G" THEN
      ASM_MESON_TAC[CBDO_INTEGRAL_FIXES_STANDARD]];
    ALL_TAC] THEN
  USE_THEN "central" (MP_TAC o SPECL [`a:A^2^2`; `y:A^2^2`]) THEN
  CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC
   `group_mul G (group_inv G y) (x:A^2^2) =
    ring_matrix_mul K (a:A^2^2) v` THEN
  SUBGOAL_THEN `ring_matrix_mul K (a:A^2^2) v = group_mul G a v`
  SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  GROUP_TAC);;

(* Conversely (a x v) v0 = x v0.                                             *)

let CBDO_VERTEX_SHIFT = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (a:A^2^2) (v:A^2^2) (x:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        a IN IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int) /\
        v IN IMAGE (ring_matrix_map h)
                   (group_carrier(general_linear_group R)) /\
        x IN group_carrier(general_linear_group K)
        ==> lattice_vertex_action K
              (group_mul (general_linear_group K)
                (group_mul (general_linear_group K) a x) v)
              (standard_lattice_vertex (R,K) h) =
            lattice_vertex_action K x (standard_lattice_vertex (R,K) h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDO_SCALAR_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `v:A^2^2`]
    CBDO_INTEGRAL_FIXES_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* The twisted centralizer of d commutes with the twisted action of d on the *)
(* vertices.                                                                 *)

let CBDO_TWISTED_CENTRALIZER_COMMUTES = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (f:A->A) (g:B->B) (d:A^2^2) (t:A^2^2) x.
        DVR R /\ field_of_fractions (R,K) h /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        t IN group_carrier(general_linear_group K) /\
        group_mul (general_linear_group K)
          (group_mul (general_linear_group K) t d)
          (group_inv (general_linear_group K) (ring_matrix_map f t)) = d /\
        x IN lattice_vertices (R,K) h
        ==> lattice_vertex_twisted_action K d f (lattice_vertex_action K t x) =
            lattice_vertex_action K t (lattice_vertex_twisted_action K d f x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(R,K) (h:B->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "act_in" (el 0 l) THEN LABEL_TAC "act_id" (el 1 l) THEN
    LABEL_TAC "act_mul" (el 2 l) THEN LABEL_TAC "act_dist" (el 3 l)) THEN
  SUBGOAL_THEN `ring_homomorphism(K,K) (f:A->A)` ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R:B ring,K:A ring),h) (f,g)` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (f:A->A) (t:A^2^2) IN
    group_carrier(general_linear_group K) /\
    lattice_vertex_gal_action f x IN lattice_vertices (R:B ring,K:A ring) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP;
                  LATTICE_VERTEX_GAL_ACTION_IN_LATTICE_VERTICES];
    ALL_TAC] THEN
  REWRITE_TAC[lattice_vertex_twisted_action] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `t:A^2^2`;
                 `x:(A^2->bool)->bool`] LATTICE_VERTEX_GAL_ACTION_ACTION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "act_mul" (fun th -> ASM_SIMP_TAC[GSYM th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC
   `group_mul (general_linear_group K)
      (group_mul (general_linear_group K) (t:A^2^2) d)
      (group_inv (general_linear_group K) (ring_matrix_map (f:A->A) t)) =
    d` THEN
  SUBGOAL_THEN
   `(t:A^2^2) IN group_carrier(general_linear_group K) /\
    (d:A^2^2) IN group_carrier(general_linear_group K) /\
    ring_matrix_map (f:A->A) t IN group_carrier(general_linear_group K)`
  MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`ring_matrix_map (f:A->A) (t:A^2^2)`,`z:A^2^2`) THEN
  SPEC_TAC(`general_linear_group (K:A ring):(A^2^2)group`,
           `G:(A^2^2)group`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN GROUP_TAC);;

(* With a finite nonempty set of fixed vertices, or an inverted edge, the    *)
(* vertices displaced by at most n are finitely many.                        *)

let CBDO_DISPLACEMENT_FINITE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (d:A^2^2) n.
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
        lattice_integral_aut ((R,K),h) (f,g) /\
        d IN group_carrier(general_linear_group K) /\
        (FINITE(twisted_fixed_vertex_set (R,K) h d f) /\
         ~(twisted_fixed_vertex_set (R,K) h d f = {}) \/
         (?x0 x1. x0 IN lattice_vertices (R,K) h /\
                  x1 IN lattice_vertices (R,K) h /\
                  lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\
                  ~(x0 = x1) /\
                  lattice_vertex_twisted_action K d f x0 = x1 /\
                  lattice_vertex_twisted_action K d f x1 = x0))
        ==> FINITE {x | x IN lattice_vertices (R,K) h /\
                        graph_distance (bruhat_tits_edges (R,K) h) x
                          (lattice_vertex_twisted_action K d f x) <= n}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ring_homomorphism(R,K) (h:B->A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN lattice_vertices (R:B ring,K:A ring) h
        ==> lattice_vertex_twisted_action K (d:A^2^2) f x IN
            lattice_vertices (R,K) h`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m x. x IN lattice_vertices (R:B ring,K:A ring) h
          ==> (x IN twisted_orbital_ball (R,K) h (h p) m (d:A^2^2) f <=>
               graph_distance (bruhat_tits_edges (R,K) h) x
                 (lattice_vertex_twisted_action K d f x) <= m)`
  (LABEL_TAC "ball") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_TWISTED_ORBITAL_BALL] THEN
    MATCH_MP_TAC LATTICE_VERTEX_WITHIN_EQ_DISTANCE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC o check (is_disj o concl)) THENL
   [STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\c. {x | x IN lattice_vertices (R:B ring,K:A ring) h /\
                             lattice_vertex_within (R,K) h (h p) n c x})
                    (twisted_fixed_vertex_set (R,K) h (d:A^2^2) f))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `c:(A^2->bool)->bool` THEN
      REWRITE_TAC[IN_TWISTED_FIXED_VERTEX_SET] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                     `c:(A^2->bool)->bool`; `n:num`]
        LATTICE_VERTEX_WITHIN_FINITE_CARD) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; UNIONS_IMAGE] THEN
      X_GEN_TAC `x:(A^2->bool)->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                     `g:B->B`; `d:A^2^2`; `n:num`]
        LATTICE_VERTEX_TWISTED_ORBITAL_FIXED) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      REWRITE_TAC[EXTENSION] THEN
      DISCH_THEN(MP_TAC o SPEC `x:(A^2->bool)->bool`) THEN
      USE_THEN "ball" (fun th -> ASM_SIMP_TAC[th; IN_ELIM_THM]) THEN
      SUBGOAL_THEN
       `graph_distance (bruhat_tits_edges (R:B ring,K:A ring) h) x
          (lattice_vertex_twisted_action K (d:A^2^2) f x) <= 2 * n`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `graph_distance (bruhat_tits_edges (R:B ring,K:A ring) h) x
            (lattice_vertex_twisted_action K (d:A^2^2) f x) <= n` THEN
        ARITH_TAC;
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
    DISCH_THEN(X_CHOOSE_THEN `x0:(A^2->bool)->bool`
     (X_CHOOSE_THEN `x1:(A^2->bool)->bool` STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x | x IN lattice_vertices (R:B ring,K:A ring) h /\
           lattice_vertex_within (R,K) h (h p) n x0 x} UNION
      {x | x IN lattice_vertices (R:B ring,K:A ring) h /\
           lattice_vertex_within (R,K) h (h p) n x1 x}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FINITE_UNION] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                       `x0:(A^2->bool)->bool`; `n:num`]
          LATTICE_VERTEX_WITHIN_FINITE_CARD);
        MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                       `x1:(A^2->bool)->bool`; `n:num`]
          LATTICE_VERTEX_WITHIN_FINITE_CARD)] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
      X_GEN_TAC `x:(A^2->bool)->bool` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                     `g:B->B`; `d:A^2^2`; `x0:(A^2->bool)->bool`;
                     `x1:(A^2->bool)->bool`; `n:num`]
        LATTICE_VERTEX_TWISTED_ORBITAL_SWAP) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      REWRITE_TAC[EXTENSION] THEN
      DISCH_THEN(MP_TAC o SPEC `x:(A^2->bool)->bool`) THEN
      USE_THEN "ball" (fun th -> ASM_SIMP_TAC[th; IN_ELIM_THM]) THEN
      SUBGOAL_THEN
       `graph_distance (bruhat_tits_edges (R:B ring,K:A ring) h) x
          (lattice_vertex_twisted_action K (d:A^2^2) f x) <= 2 * n + 1`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `graph_distance (bruhat_tits_edges (R:B ring,K:A ring) h) x
            (lattice_vertex_twisted_action K (d:A^2^2) f x) <= n` THEN
        ARITH_TAC;
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]]]);;

(* If a commutative subgroup H containing the scalars maps a finite set of   *)
(* vertices to itself and x1 v0 is in the set, the cosets of Z St(x1) in H   *)
(* are finitely many.                                                        *)

let CBDO_STABLE_SET_COSETS_FINITE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (H:A^2^2->bool)
    (Bs:((A^2->bool)->bool)->bool) (x1:A^2^2).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        H subgroup_of general_linear_group K /\
        (!x y. x IN H /\ y IN H
               ==> group_mul (general_linear_group K) x y =
                   group_mul (general_linear_group K) y x) /\
        IMAGE (\m. (ring_matrix_scalar K
                     (group_zpow (unit_group K) (h p) m):A^2^2)) (:int)
        SUBSET H /\
        FINITE Bs /\ Bs SUBSET lattice_vertices (R,K) h /\
        (!t x. t IN H /\ x IN Bs ==> lattice_vertex_action K t x IN Bs) /\
        x1 IN group_carrier(general_linear_group K) /\
        lattice_vertex_action K x1 (standard_lattice_vertex (R,K) h) IN Bs
        ==> FINITE
             {left_coset (general_linear_group K) t
               (group_setmul (general_linear_group K)
                 (IMAGE (\m. (ring_matrix_scalar K
                     (group_zpow (unit_group K) (h p) m):A^2^2)) (:int))
                 {t | t IN H /\
                      group_mul (general_linear_group K)
                        (group_inv (general_linear_group K) x1)
                        (group_mul (general_linear_group K) t x1) IN
                      IMAGE (ring_matrix_map h)
                            (group_carrier(general_linear_group R))}) |
              t | t IN H}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "act_in" (el 0 l) THEN LABEL_TAC "act_id" (el 1 l) THEN
    LABEL_TAC "act_mul" (el 2 l) THEN LABEL_TAC "act_dist" (el 3 l)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDO_SCALAR_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "central") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group R))
    subgroup_of (general_linear_group K:(A^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC
   `U = IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group R)):A^2^2->bool` THEN
  ABBREV_TAC
   `Z = IMAGE (\m. (ring_matrix_scalar K
                     (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2))
              (:int)` THEN
  ABBREV_TAC `v0 = standard_lattice_vertex (R:B ring,K:A ring) h` THEN
  ABBREV_TAC `xi = lattice_vertex_action K (x1:A^2^2) v0` THEN
  MP_TAC(ISPECL [`G:(A^2^2)group`; `H:A^2^2->bool`; `U:A^2^2->bool`;
                 `x1:A^2^2`] CBDO_STAB_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A^2^2)group`; `H:A^2^2->bool`; `Z:A^2^2->bool`;
    `{t:A^2^2 | t IN H /\
                group_mul G (group_inv G x1) (group_mul G t x1) IN U}`]
    CBDO_ABELIAN_SETMUL_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `H SUBSET group_carrier (G:(A^2^2)group)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(xi:(A^2->bool)->bool) IN lattice_vertices (R:B ring,K) h`
  ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[SIMPLE_IMAGE] THEN
  MATCH_MP_TAC(ISPEC
   `\t:A^2^2. lattice_vertex_action K t (xi:(A^2->bool)->bool)`
   (ONCE_REWRITE_RULE[SWAP_FORALL_THM] FINITE_IMAGE_FACTOR)) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `Bs:((A^2->bool)->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`t:A^2^2`; `t':A^2^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t:A^2^2) IN group_carrier G /\ t' IN group_carrier G`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[LEFT_COSET_EQ] THEN
  ABBREV_TAC `w:A^2^2 = group_mul G (group_inv G t) t'` THEN
  SUBGOAL_THEN `(w:A^2^2) IN H /\ w IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN ASM_SMT_TAC[subgroup_of; GROUP_MUL; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lattice_vertex_action K (w:A^2^2) xi = (xi:(A^2->bool)->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    USE_THEN "act_mul" (MP_TAC o SPECL
     [`group_inv G t:A^2^2`; `t':A^2^2`; `xi:(A^2->bool)->bool`]) THEN
    CBDO_ANTS_TAC(ASM_SIMP_TAC[GROUP_INV]) THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) =
        `lattice_vertex_action K (t:A^2^2) (xi:(A^2->bool)->bool)`)) THEN
    USE_THEN "act_mul" (MP_TAC o SPECL
     [`group_inv G t:A^2^2`; `t:A^2^2`; `xi:(A^2->bool)->bool`]) THEN
    CBDO_ANTS_TAC(ASM_SIMP_TAC[GROUP_INV]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `group_mul G (group_inv G t) (t:A^2^2) = group_id G`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LINV]; ALL_TAC] THEN
    USE_THEN "act_id" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `group_mul G (group_inv G x1) (group_mul G w x1):A^2^2`]
    GL2_STANDARD_VERTEX_STABILIZER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [USE_THEN "act_mul" (MP_TAC o SPECL
     [`group_inv G x1:A^2^2`; `group_mul G w x1:A^2^2`;
      `v0:(A^2->bool)->bool`]) THEN
    CBDO_ANTS_TAC(ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "act_mul" (MP_TAC o SPECL
     [`w:A^2^2`; `x1:A^2^2`; `v0:(A^2->bool)->bool`]) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "act_mul" (MP_TAC o SPECL
     [`group_inv G x1:A^2^2`; `x1:A^2^2`; `v0:(A^2->bool)->bool`]) THEN
    CBDO_ANTS_TAC(ASM_SIMP_TAC[GROUP_INV]) THEN
    SUBGOAL_THEN `group_mul G (group_inv G x1) (x1:A^2^2) = group_id G`
    SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LINV]; ALL_TAC] THEN
    USE_THEN "act_id" (MP_TAC o SPEC `v0:(A^2->bool)->bool`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` (X_CHOOSE_THEN `v:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `a:A^2^2 = ring_matrix_scalar K
               (group_zpow (unit_group K) ((h:B->A) p) m)` THEN
  SUBGOAL_THEN `(a:A^2^2) IN Z` ASSUME_TAC THENL
   [EXPAND_TAC "Z" THEN REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN
    EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:A^2^2) IN H /\ a IN group_carrier G /\ v IN group_carrier G /\
    group_inv G a IN Z`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[IN_GROUP_SETMUL; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`a:A^2^2`; `group_mul G (group_inv G a) (w:A^2^2)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[subgroup_of];
    SUBGOAL_THEN
     `group_mul G (group_inv G x1)
        (group_mul G (group_mul G (group_inv G a) w) x1):A^2^2 = v`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G x1)
        (group_mul G (group_mul G (group_inv G a) w) x1):A^2^2 =
      group_mul G (group_inv G a)
        (group_mul G (group_inv G x1) (group_mul G w x1))`
    SUBST1_TAC THENL
     [USE_THEN "central" (MP_TAC o SPECL
       [`group_inv G a:A^2^2`; `group_inv G x1:A^2^2`]) THEN
      CBDO_ANTS_TAC(ASM_SIMP_TAC[GROUP_INV]) THEN GROUP_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ring_matrix_mul K (a:A^2^2) v = group_mul G a v`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    GROUP_TAC;
    GROUP_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Orbital integrals of Hecke functions as sums over the vertices,           *)
(* sorted by Cartan cells.                                                   *)
(* ------------------------------------------------------------------------- *)

(* A Hecke function is constant on the cell U t(m,r) U.                      *)

let CBDO_HECKE_CELL_VALUE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (psi:A^2^2->complex) (y:A^2^2)
    (m:int) (r:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        psi IN hecke_functions (general_linear_group K)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R)))
                 complex_ring /\
        y IN group_setmul (general_linear_group K)
              (right_coset (general_linear_group K)
                (IMAGE (ring_matrix_map h)
                       (group_carrier(general_linear_group R)))
                (group_mul (general_linear_group K)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) m)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) r)))
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group R)))
        ==> psi y =
            psi (group_mul (general_linear_group K)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) m)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p)) r))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_DOUBLE_COSET] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A^2^2` (X_CHOOSE_THEN `b:A^2^2`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `m:int`; `r:int`]
    CBDO_CARTAN_DIAG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [hecke_functions]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `a:A^2^2`]
    CBDO_INTEGRAL_FIXES_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_MUL]);;

(* A Hecke function is nonzero on finitely many cells of given m + r.        *)

let CBDO_HECKE_SUPPORT_FINITE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (psi:A^2^2->complex) (k:int).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        psi IN hecke_functions (general_linear_group K)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R))) complex_ring
        ==> FINITE
             {mr | (FST mr <= SND mr /\ FST mr + SND mr = k) /\
                   ~(psi (group_mul (general_linear_group K)
                      (group_zpow (general_linear_group K)
                        (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))
                        (FST mr))
                      (group_zpow (general_linear_group K)
                        (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
                        (SND mr))) = Cx(&0))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group R))
    subgroup_of (general_linear_group K:(A^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [hecke_functions]) THEN
  REWRITE_TAC[IN_ELIM_THM; COMPLEX_RING_CLAUSES] THEN STRIP_TAC THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC
   `U = IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group R)):A^2^2->bool` THEN
  ABBREV_TAC
   `Tm = \mr:int#int.
          group_mul G
           (group_zpow G
             (ring_mat2 ((h:B->A) p) (ring_0 K) (ring_0 K) (ring_1 K))
             (FST mr))
           (group_zpow G
             (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
             (SND mr)):A^2^2` THEN
  SUBGOAL_THEN
   `!mr:int#int.
        group_mul G
         (group_zpow G
           (ring_mat2 ((h:B->A) p) (ring_0 K) (ring_0 K) (ring_1 K))
           (FST mr))
         (group_zpow G
           (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
           (SND mr)):A^2^2 = Tm mr`
  (fun th -> REWRITE_TAC[th] THEN LABEL_TAC "tm" th) THENL
   [EXPAND_TAC "Tm" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!mr:int#int. (Tm mr:A^2^2) IN group_carrier G`
  (LABEL_TAC "tmg") THENL
   [GEN_TAC THEN EXPAND_TAC "Tm" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN MATCH_MP_TAC GROUP_ZPOW THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2] THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LID; RING_MUL_RID;
                 RING_MUL_LZERO; RING_SUB_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{mr:int#int | mr IN {mr | FST mr <= SND mr} /\
                  left_coset G (Tm mr:A^2^2) U IN
                  {left_coset G x U | x |
                   x IN group_carrier G /\
                   ~((psi:A^2^2->complex) x = Cx(&0))}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`mr:int#int`; `mr':int#int`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                   `(Tm:int#int->A^2^2) mr'`]
      GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`mr:int#int`; `mr':int#int`] o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_DOUBLE_COSET] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:(A^2^2)group`; `U:A^2^2->bool`;
                     `(Tm:int#int->A^2^2) mr'`] IN_LEFT_COSET_SELF) THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rand(concl th) = `left_coset G ((Tm:int#int->A^2^2) mr') U`)) THEN
      REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A^2^2` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`group_id G:A^2^2`; `b:A^2^2`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID] THEN ASM_SMT_TAC[subgroup_of];
      MAP_EVERY EXISTS_TAC [`group_id G:A^2^2`; `group_id G:A^2^2`] THEN
      ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_MUL_RID] THEN
      ASM_SMT_TAC[subgroup_of]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `mr:int#int` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `(Tm:int#int->A^2^2) mr` THEN ASM_REWRITE_TAC[]]);;

(* Representatives P of the vertices whose displacement occurs in the        *)
(* support of psi: inequivalent modulo Z and U, covering the support, and    *)
(* the sum over P is the sum over the Cartan cells.                          *)

let CBDO_VERTEX_SUM_REGROUP = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B) (d:A^2^2) u k
    (psi:A^2^2->complex).
        DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
        lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
        d IN group_carrier(general_linear_group K) /\ ring_unit R u /\
        ring_matrix_det K d =
        ring_mul K (h u) (group_zpow (unit_group K) (h p) k) /\
        psi IN hecke_functions (general_linear_group K)
                 (IMAGE (ring_matrix_map h)
                        (group_carrier(general_linear_group R)))
                 complex_ring /\
        (!i. FINITE {x | x IN lattice_vertices (R,K) h /\
                         graph_distance (bruhat_tits_edges (R,K) h) x
                           (lattice_vertex_twisted_action K d f x) = i})
        ==> ?P. FINITE P /\ P SUBSET group_carrier(general_linear_group K) /\
                (!x y a v.
                    x IN P /\ y IN P /\
                    a IN IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int) /\
                    v IN IMAGE (ring_matrix_map h)
                               (group_carrier(general_linear_group R)) /\
                    y = group_mul (general_linear_group K)
                          (group_mul (general_linear_group K) a x) v
                    ==> y = x) /\
                (!x. x IN group_carrier(general_linear_group K) /\
                     ~(psi(group_mul (general_linear_group K)
                            (group_inv (general_linear_group K) x)
                            (group_mul (general_linear_group K) d
                               (ring_matrix_map f x))) = vec 0)
                     ==> ?y a v.
                           y IN P /\
                           a IN IMAGE (\m. (ring_matrix_scalar K
                             (group_zpow (unit_group K) (h p) m):A^2^2))
                             (:int) /\
                           v IN IMAGE (ring_matrix_map h)
                                  (group_carrier(general_linear_group R)) /\
                           x = group_mul (general_linear_group K)
                                 (group_mul (general_linear_group K) a y) v) /\
                vsum P (\y. psi(group_mul (general_linear_group K)
                                  (group_inv (general_linear_group K) y)
                                  (group_mul (general_linear_group K) d
                                     (ring_matrix_map f y)))) =
                ring_sum complex_ring
                  {mr | FST mr <= SND mr /\ FST mr + SND mr = k}
                  (\mr. ring_mul complex_ring
                         (ring_of_num complex_ring
                           (CARD {x | x IN lattice_vertices (R,K) h /\
                                      graph_distance
                                        (bruhat_tits_edges (R,K) h) x
                                        (lattice_vertex_twisted_action K d f x)
                                      = num_of_int(SND mr - FST mr)}))
                         (psi (group_mul (general_linear_group K)
                                (group_zpow (general_linear_group K)
                                  (ring_mat2 (h p) (ring_0 K) (ring_0 K)
                                             (ring_1 K)) (FST mr))
                                (group_zpow (general_linear_group K)
                                  (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K)
                                             (h p)) (SND mr)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "act_in" (el 0 l) THEN LABEL_TAC "act_id" (el 1 l) THEN
    LABEL_TAC "act_mul" (el 2 l) THEN LABEL_TAC "act_dist" (el 3 l)) THEN
  (* The facts about cells, with the abbreviations still unfolded. *)
  SUBGOAL_THEN
   `!(y:A^2^2) (mr:int#int).
        y IN group_setmul (general_linear_group K)
              (right_coset (general_linear_group K)
                (IMAGE (ring_matrix_map (h:B->A))
                       (group_carrier(general_linear_group R)))
                (group_mul (general_linear_group K)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))
                    (FST mr))
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
                    (SND mr))))
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group R)))
        ==> (psi:A^2^2->complex) y =
            psi (group_mul (general_linear_group K)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))
                    (FST mr))
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
                    (SND mr)))`
  (LABEL_TAC "cellval") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDO_HECKE_CELL_VALUE THEN
    MAP_EVERY EXISTS_TAC [`R:B ring`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(x:A^2^2) (mr:int#int).
        x IN group_carrier(general_linear_group K) /\ FST mr <= SND mr
        ==> (group_mul (general_linear_group K)
               (group_inv (general_linear_group K) x)
               (group_mul (general_linear_group K) d
                  (ring_matrix_map (f:A->A) x)) IN
             group_setmul (general_linear_group K)
              (right_coset (general_linear_group K)
                (IMAGE (ring_matrix_map (h:B->A))
                       (group_carrier(general_linear_group R)))
                (group_mul (general_linear_group K)
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))
                    (FST mr))
                  (group_zpow (general_linear_group K)
                    (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
                    (SND mr))))
              (IMAGE (ring_matrix_map h)
                     (group_carrier(general_linear_group R))) <=>
             FST mr + SND mr = k /\
             &(graph_distance (bruhat_tits_edges (R,K) h)
                (lattice_vertex_action K x (standard_lattice_vertex (R,K) h))
                (lattice_vertex_twisted_action K d f
                  (lattice_vertex_action K x
                    (standard_lattice_vertex (R,K) h)))):int =
             SND mr - FST mr)`
  (LABEL_TAC "d5") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GL2_TWISTED_CARTAN_CELL_DISTANCE THEN
    MAP_EVERY EXISTS_TAC [`g:B->B`; `u:B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A^2^2.
        x IN group_carrier(general_linear_group K)
        ==> ?mr:int#int.
              FST mr <= SND mr /\
              group_mul (general_linear_group K)
               (group_inv (general_linear_group K) x)
               (group_mul (general_linear_group K) d
                  (ring_matrix_map (f:A->A) x)) IN
              group_setmul (general_linear_group K)
               (right_coset (general_linear_group K)
                 (IMAGE (ring_matrix_map (h:B->A))
                        (group_carrier(general_linear_group R)))
                 (group_mul (general_linear_group K)
                   (group_zpow (general_linear_group K)
                     (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K))
                     (FST mr))
                   (group_zpow (general_linear_group K)
                     (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
                     (SND mr))))
               (IMAGE (ring_matrix_map h)
                      (group_carrier(general_linear_group R)))`
  (LABEL_TAC "cellex") THENL
   [X_GEN_TAC `x:A^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                   `g:B->B`; `x:A^2^2`; `d:A^2^2`; `u:B`; `k:int`]
      CBDO_TWISTED_CONJ_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
      `group_mul (general_linear_group K)
        (group_inv (general_linear_group K) x)
        (group_mul (general_linear_group K) d
           (ring_matrix_map (f:A->A) (x:A^2^2)))`]
      GL2_EXISTS_UNIQUE_MEM_DOUBLE_COSET_ZPOW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE[EXISTS_UNIQUE_THM]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`;
                 `psi:A^2^2->complex`; `k:int`] CBDO_HECKE_SUPPORT_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* Representatives of the vertices. *)
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`]
    EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `rep:((A^2->bool)->bool)->A^2^2` THEN
  DISCH_THEN(LABEL_TAC "rep") THEN
  (* Abbreviations. *)
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC
   `U = IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group R)):A^2^2->bool` THEN
  ABBREV_TAC
   `Z = IMAGE (\m. (ring_matrix_scalar K
                     (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2))
              (:int)` THEN
  ABBREV_TAC `v0 = standard_lattice_vertex (R:B ring,K:A ring) h` THEN
  ABBREV_TAC `V = lattice_vertices (R:B ring,K:A ring) h` THEN
  ABBREV_TAC
   `dsp = \x:(A^2->bool)->bool.
            graph_distance (bruhat_tits_edges (R:B ring,K:A ring) h) x
              (lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) x)` THEN
  SUBGOAL_THEN
   `!x:(A^2->bool)->bool.
        graph_distance (bruhat_tits_edges (R:B ring,K:A ring) h) x
          (lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) x) = dsp x`
  (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             LABEL_TAC "dsp" th)
  THENL [EXPAND_TAC "dsp" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `Tm = \mr:int#int.
          group_mul G
           (group_zpow G
             (ring_mat2 ((h:B->A) p) (ring_0 K) (ring_0 K) (ring_1 K))
             (FST mr))
           (group_zpow G
             (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
             (SND mr)):A^2^2` THEN
  SUBGOAL_THEN
   `!mr:int#int.
        group_mul G
         (group_zpow G
           (ring_mat2 ((h:B->A) p) (ring_0 K) (ring_0 K) (ring_1 K))
           (FST mr))
         (group_zpow G
           (ring_mat2 (ring_1 K) (ring_0 K) (ring_0 K) (h p))
           (SND mr)):A^2^2 = Tm mr`
  (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             LABEL_TAC "tm" th)
  THENL [EXPAND_TAC "Tm" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `wf = \x:A^2^2. (psi:A^2^2->complex)
           (group_mul G (group_inv G x)
             (group_mul G d (ring_matrix_map (f:A->A) x)))` THEN
  SUBGOAL_THEN
   `!x:A^2^2. (psi:A^2^2->complex)
           (group_mul G (group_inv G x)
             (group_mul G d (ring_matrix_map (f:A->A) x))) = wf x`
  (fun th -> REWRITE_TAC[th] THEN RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
             LABEL_TAC "wf" th)
  THENL [EXPAND_TAC "wf" THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX; COMPLEX_VEC_0] THEN
  (* The finite set of cells and the vertices displaced accordingly. *)
  ABBREV_TAC
   `M = {mr:int#int | (FST mr <= SND mr /\ FST mr + SND mr = k) /\
                      ~((psi:A^2^2->complex) (Tm mr) = Cx(&0))}` THEN
  ABBREV_TAC
   `Vs = {x:(A^2->bool)->bool |
            x IN V /\
            ?mr:int#int. mr IN M /\ dsp x = num_of_int(SND mr - FST mr)}` THEN
  SUBGOAL_THEN
   `!mr:int#int. mr IN M <=>
                 (FST mr <= SND mr /\ FST mr + SND mr = k) /\
                 ~((psi:A^2^2->complex) (Tm mr) = Cx(&0))`
  (LABEL_TAC "inM") THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(A^2->bool)->bool.
        x IN Vs <=>
        x IN V /\
        ?mr:int#int. mr IN M /\ dsp x = num_of_int(SND mr - FST mr)`
  (LABEL_TAC "inVs") THENL
   [EXPAND_TAC "Vs" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (Vs:((A^2->bool)->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS (IMAGE (\mr:int#int.
                {x:(A^2->bool)->bool |
                   x IN V /\ dsp x = num_of_int(SND mr - FST mr)}) M)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
      REWRITE_TAC[SUBSET; UNIONS_IMAGE; IN_ELIM_THM] THEN
      USE_THEN "inVs" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(A^2->bool)->bool.
        x IN Vs
        ==> x IN V /\ (rep x:A^2^2) IN group_carrier G /\
            lattice_vertex_action K (rep x) v0 = x`
  (LABEL_TAC "repVs") THENL
   [USE_THEN "inVs" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* The key property of a representative: its value. *)
  SUBGOAL_THEN
   `!(x:(A^2->bool)->bool) (mr:int#int).
        x IN V /\ mr IN M /\ dsp x = num_of_int(SND mr - FST mr)
        ==> (wf:A^2^2->complex) (rep x) = psi ((Tm:int#int->A^2^2) mr)`
  (LABEL_TAC "val") THENL
   [REPEAT GEN_TAC THEN USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    USE_THEN "rep" (MP_TAC o SPEC `x:(A^2->bool)->bool`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    USE_THEN "wf" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "cellval" MATCH_MP_TAC THEN
    USE_THEN "d5" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
    UNDISCH_TAC `FST(mr:int#int) <= SND mr` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `IMAGE (rep:((A^2->bool)->bool)->A^2^2) Vs` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `x1:(A^2->bool)->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `x2:(A^2->bool)->bool` THEN DISCH_TAC THEN
    X_GEN_TAC `a:A^2^2` THEN DISCH_TAC THEN
    X_GEN_TAC `v:A^2^2` THEN DISCH_TAC THEN DISCH_TAC THEN
    AP_TERM_TAC THEN
    USE_THEN "repVs" (MP_TAC o SPEC `x1:(A^2->bool)->bool`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    USE_THEN "repVs" (MP_TAC o SPEC `x2:(A^2->bool)->bool`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `a:A^2^2`;
                   `v:A^2^2`; `(rep:((A^2->bool)->bool)->A^2^2) x1`]
      CBDO_VERTEX_SHIFT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) &&
      lhs(concl th) = `(rep:((A^2->bool)->bool)->A^2^2) x2`)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
    USE_THEN "cellex" (MP_TAC o SPEC `x:A^2^2`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `mr:int#int` STRIP_ASSUME_TAC) THEN
    USE_THEN "d5" (MP_TAC o SPECL [`x:A^2^2`; `mr:int#int`]) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "cellval" (MP_TAC o SPECL
     [`group_mul G (group_inv G x)
        (group_mul G d (ring_matrix_map (f:A->A) (x:A^2^2)))`;
      `mr:int#int`]) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN DISCH_TAC THEN
    ABBREV_TAC `xi = lattice_vertex_action K (x:A^2^2) v0` THEN
    SUBGOAL_THEN `(xi:(A^2->bool)->bool) IN V` ASSUME_TAC THENL
     [EXPAND_TAC "xi" THEN
      USE_THEN "act_in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(mr:int#int) IN M` ASSUME_TAC THENL
     [USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(xi:(A^2->bool)->bool) IN Vs` ASSUME_TAC THENL
     [USE_THEN "inVs" (fun th -> REWRITE_TAC[th]) THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      EXISTS_TAC `mr:int#int` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `SND(mr:int#int) - FST mr`)) THEN
      REWRITE_TAC[NUM_OF_INT_OF_NUM];
      ALL_TAC] THEN
    USE_THEN "repVs" (MP_TAC o SPEC `xi:(A^2->bool)->bool`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `x:A^2^2`;
                   `(rep:((A^2->bool)->bool)->A^2^2) xi`]
      CBDO_VERTEX_EQ_IMP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A^2^2` (X_CHOOSE_THEN `v:A^2^2`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC
     [`(rep:((A^2->bool)->bool)->A^2^2) xi`; `a:A^2^2`; `v:A^2^2`] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  (* The sum. *)
  SUBGOAL_THEN
   `vsum (IMAGE (rep:((A^2->bool)->bool)->A^2^2) Vs) (wf:A^2^2->complex) =
    vsum Vs (wf o rep)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_IMAGE THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `cl = \x:(A^2->bool)->bool.
           @mr:int#int. mr IN M /\ dsp x = num_of_int(SND mr - FST mr)` THEN
  SUBGOAL_THEN
   `!(x:(A^2->bool)->bool) (mr:int#int).
        mr IN M /\ dsp x = num_of_int(SND mr - FST mr) ==> cl x = mr`
  (LABEL_TAC "cl") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "cl" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `mr':int#int` THEN
    REWRITE_TAC[] THEN EQ_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]] THEN
    UNDISCH_TAC `(mr:int#int) IN M` THEN
    USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `SND(mr':int#int) - FST mr' = SND(mr:int#int) - FST mr`
    MP_TAC THENL
     [SUBGOAL_THEN
       `&(num_of_int(SND(mr':int#int) - FST mr')):int = SND mr' - FST mr' /\
        &(num_of_int(SND(mr:int#int) - FST mr)):int = SND mr - FST mr`
      MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
        ASM_REWRITE_TAC[INT_SUB_LE];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o BINOP_CONV) [GSYM PAIR] THEN
    PURE_REWRITE_TAC[PAIR_EQ] THEN
    UNDISCH_TAC `FST(mr':int#int) + SND mr' = k` THEN
    UNDISCH_TAC `FST(mr:int#int) + SND mr = k` THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cl:((A^2->bool)->bool)->int#int`;
    `(wf:A^2^2->complex) o (rep:((A^2->bool)->bool)->A^2^2)`;
    `Vs:((A^2->bool)->bool)->bool`] VSUM_IMAGE_GEN) THEN
  CBDO_ANTS_TAC(FIRST_ASSUM ACCEPT_TAC) THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum (IMAGE (cl:((A^2->bool)->bool)->int#int) Vs)
      (\y. vsum {x | x IN Vs /\ cl x = y}
             ((wf:A^2^2->complex) o (rep:((A^2->bool)->bool)->A^2^2))) =
    vsum M
      (\y. vsum {x | x IN Vs /\ cl x = y} (wf o rep))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "inVs" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
      X_GEN_TAC `mr:int#int` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `{x:(A^2->bool)->bool | x IN Vs /\ cl x = (mr:int#int)} = {}`
       (fun th -> REWRITE_TAC[th; VSUM_CLAUSES]) THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum complex_ring
      {mr:int#int | FST mr <= SND mr /\ FST mr + SND mr = k}
      (\mr. ring_mul complex_ring
             (ring_of_num complex_ring
               (CARD {x:(A^2->bool)->bool |
                        x IN V /\ dsp x = num_of_int(SND mr - FST mr)}))
             ((psi:A^2^2->complex) (Tm mr))) =
    ring_sum complex_ring M
      (\mr. ring_mul complex_ring
             (ring_of_num complex_ring
               (CARD {x:(A^2->bool)->bool |
                        x IN V /\ dsp x = num_of_int(SND mr - FST mr)}))
             ((psi:A^2^2->complex) (Tm mr)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      USE_THEN "inM" (fun th -> SIMP_TAC[th]);
      X_GEN_TAC `mr:int#int` THEN REWRITE_TAC[IN_ELIM_THM] THEN
      USE_THEN "inM" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
      ASM_CASES_TAC `(psi:A^2^2->complex) (Tm (mr:int#int)) = Cx(&0)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  CBDO_ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `mr:int#int` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_OF_NUM] THEN
  SUBGOAL_THEN
   `{x:(A^2->bool)->bool | x IN Vs /\ cl x = (mr:int#int)} =
    {x | x IN V /\ dsp x = num_of_int(SND mr - FST mr)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `x:(A^2->bool)->bool` THEN
    USE_THEN "inVs" (fun th -> REWRITE_TAC[th]) THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {x:(A^2->bool)->bool |
              x IN V /\ dsp x = num_of_int(SND(mr:int#int) - FST mr)}`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_CMUL] THEN CBDO_ASM_SIMP_TAC[GSYM VSUM_CONST] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `x:(A^2->bool)->bool` THEN STRIP_TAC THEN
  USE_THEN "val" MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The twisted orbital integral of a Hecke function as a sum over the        *)
(* vertices sorted by Cartan cells; the index is finite.                     *)

let GL2_TWISTED_ORBITAL_INTEGRAL_VERTEX_SUM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (f:A->A) (g:B->B)
    (top:(A^2^2)topology)
     (mu:(A^2^2)measure_space) (nu:(A^2^2)measure_space) (d:A^2^2) u k
     (psi:A^2^2->complex).
      DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
          lattice_integral_aut ((R,K),h) (f,g) /\ g p = p /\
      haar_measure (general_linear_group K) top mu /\ open_in top (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
          compact_in top (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) /\ measure_value mu (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) = &1 /\
      continuous_map (top,top) (ring_matrix_map f) /\
      d IN group_carrier(general_linear_group K) /\ ring_unit R u /\
          ring_matrix_det K d = ring_mul K (h u) (group_zpow (unit_group K) (h
          p) k) /\
      (!x y. x IN {t | t IN group_carrier (general_linear_group K) /\ group_mul
          (general_linear_group K) (group_mul (general_linear_group K) t d)
          (group_inv (general_linear_group K) ((ring_matrix_map f) t)) = d} /\
          y IN {t | t IN group_carrier (general_linear_group K) /\ group_mul
          (general_linear_group K) (group_mul (general_linear_group K) t d)
          (group_inv (general_linear_group K) ((ring_matrix_map f) t)) = d}
             ==> group_mul (general_linear_group K) x y = group_mul
                 (general_linear_group K) y x) /\
      haar_measure (subgroup_generated (general_linear_group K) ({t | t IN
          group_carrier (general_linear_group K) /\ group_mul
          (general_linear_group K) (group_mul (general_linear_group K) t d)
          (group_inv (general_linear_group K) ((ring_matrix_map f) t)) = d}))
          (subtopology top ({t | t IN group_carrier (general_linear_group K) /\
          group_mul (general_linear_group K) (group_mul (general_linear_group
          K) t d) (group_inv (general_linear_group K) ((ring_matrix_map f) t))
          = d})) nu /\
      psi IN hecke_functions (general_linear_group K) (IMAGE (ring_matrix_map
          h) (group_carrier(general_linear_group R))) complex_ring /\
      (FINITE(twisted_fixed_vertex_set (R,K) h d f) /\
       ~(twisted_fixed_vertex_set (R,K) h d f = {}) \/
       (?x0 x1. x0 IN lattice_vertices (R,K) h /\ x1 IN lattice_vertices (R,K)
           h /\ lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\ ~(x0 = x1) /\
           lattice_vertex_twisted_action K d f x0 = x1 /\
           lattice_vertex_twisted_action K d f x1 = x0))
      ==> FINITE {left_coset (general_linear_group K) t (group_setmul
          (general_linear_group K) (IMAGE (\m. (ring_matrix_scalar K
          (group_zpow (unit_group K) (h p) m):A^2^2)) (:int)) ({t | t IN
          group_carrier (general_linear_group K) /\ group_mul
          (general_linear_group K) (group_mul (general_linear_group K) t d)
          (group_inv (general_linear_group K) ((ring_matrix_map f) t)) = d}
          INTER IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
          R)))) | t | t IN {t | t IN group_carrier (general_linear_group K) /\
          group_mul (general_linear_group K) (group_mul (general_linear_group
          K) t d) (group_inv (general_linear_group K) ((ring_matrix_map f) t))
          = d}} /\
          is_twisted_orbital_integral_on (general_linear_group K) top
              (ring_matrix_map f) d mu nu psi
            (Cx(inv(&(CARD {left_coset (general_linear_group K) t (group_setmul
                (general_linear_group K) (IMAGE (\m. (ring_matrix_scalar K
                (group_zpow (unit_group K) (h p) m):A^2^2)) (:int)) ({t | t IN
                group_carrier (general_linear_group K) /\ group_mul
                (general_linear_group K) (group_mul (general_linear_group K) t
                d) (group_inv (general_linear_group K) ((ring_matrix_map f) t))
                = d} INTER IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group R)))) | t | t IN {t | t IN
                group_carrier (general_linear_group K) /\ group_mul
                (general_linear_group K) (group_mul (general_linear_group K) t
                d) (group_inv (general_linear_group K) ((ring_matrix_map f) t))
                = d}}) * measure_value nu ({t | t IN group_carrier
                (general_linear_group K) /\ group_mul (general_linear_group K)
                (group_mul (general_linear_group K) t d) (group_inv
                (general_linear_group K) ((ring_matrix_map f) t)) = d} INTER
                IMAGE (ring_matrix_map h) (group_carrier(general_linear_group
                R))))) *
             ring_sum complex_ring {mr | FST mr <= SND mr /\ FST mr + SND mr =
                 k} (\mr. ring_mul complex_ring (ring_of_num complex_ring (CARD
                 {x | x IN lattice_vertices (R,K) h /\ graph_distance
                 (bruhat_tits_edges (R,K) h) x (lattice_vertex_twisted_action K
                 d f x) = num_of_int(SND mr - FST mr)})) (psi (group_mul
                 (general_linear_group K) (group_zpow (general_linear_group K)
                 (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) (FST mr))
                 (group_zpow (general_linear_group K) (ring_mat2 (ring_1 K)
                 (ring_0 K) (ring_0 K) (h p)) (SND mr))))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(LABEL_TAC "geo" o check (is_disj o concl)) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`] CBDO_ACTION_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    LABEL_TAC "act_in" (el 0 l) THEN LABEL_TAC "act_id" (el 1 l) THEN
    LABEL_TAC "act_mul" (el 2 l) THEN LABEL_TAC "act_dist" (el 3 l)) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group K) (top:(A^2^2)topology) /\
    hausdorff_space top`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (general_linear_group K) top
        (mu:(A^2^2)measure_space)` THEN
    SIMP_TAC[haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(K,K) (f:A->A) /\ ring_homomorphism(R,R) (g:B->B) /\
    (!r. r IN ring_carrier R ==> f((h:B->A) r) = h(g r))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R:B ring,K:A ring),h) (f,g)` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
      (general_linear_group K:(A^2^2)group,general_linear_group K)
      (ring_matrix_map (f:A->A))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (K:A ring):(A^2^2)group`; `top:(A^2^2)topology`;
    `ring_matrix_map (f:A->A):A^2^2->A^2^2`; `d:A^2^2`]
   TWISTED_CENTRALIZER_SUBGROUP_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (h:B->A)) (group_carrier(general_linear_group R))
    subgroup_of (general_linear_group K:(A^2^2)group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_MAP_GL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
    CBDO_SCALAR_GROUP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "central") (CONJUNCTS_THEN2 (LABEL_TAC "zact")
      (LABEL_TAC "zu")))) THEN
  SUBGOAL_THEN
   `!a:A^2^2.
        a IN IMAGE (\m. (ring_matrix_scalar K
                     (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2)) (:int)
        ==> a IN group_carrier(general_linear_group K) /\
            ring_matrix_map (f:A->A) a = a /\
            group_mul (general_linear_group K)
              (group_mul (general_linear_group K) a d)
              (group_inv (general_linear_group K) (ring_matrix_map f a)) = d`
  (LABEL_TAC "ztc") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`;
                   `g:B->B`; `d:A^2^2`; `a:A^2^2`]
      CBDO_SCALAR_TWISTED_CENTRALIZER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (f:A->A))
     (IMAGE (ring_matrix_map (h:B->A))
            (group_carrier(general_linear_group R))) SUBSET
    (IMAGE (ring_matrix_map h) (group_carrier(general_linear_group R)):
     A^2^2->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `y0:B^2^2` THEN
    DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_matrix_map (g:B->B) (y0:B^2^2)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `ring_matrix R (y0:B^2^2)` ASSUME_TAC THENL
       [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `ring_matrix_map (\x. (h:B->A)((g:B->B) x)) (y0:B^2^2):A^2^2` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
        EXISTS_TAC `R:B ring` THEN ASM_SIMP_TAC[];
        CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
        EXISTS_TAC `R:B ring` THEN ASM_SIMP_TAC[]];
      ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]];
    ALL_TAC] THEN
  (* Finiteness of the displacement sets and a finite stable set. *)
  SUBGOAL_THEN
   `!n. FINITE {x | x IN lattice_vertices (R:B ring,K:A ring) h /\
                    graph_distance (bruhat_tits_edges (R,K) h) x
                      (lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) x)
                    <= n}`
  (LABEL_TAC "ballfin") THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDO_DISPLACEMENT_FINITE THEN
    MAP_EVERY EXISTS_TAC [`p:B`; `g:B->B`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n xi. xi IN lattice_vertices (R:B ring,K:A ring) h /\
           graph_distance (bruhat_tits_edges (R,K) h) xi
             (lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) xi) <= n`
  STRIP_ASSUME_TAC THENL
   [REMOVE_THEN "geo" (DISJ_CASES_THEN MP_TAC) THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_TWISTED_FIXED_VERTEX_SET] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:(A^2->bool)->bool` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`0`; `c:(A^2->bool)->bool`] THEN
      ASM_REWRITE_TAC[GRAPH_DISTANCE_REFL; LE_REFL];
      DISCH_THEN(X_CHOOSE_THEN `x0:(A^2->bool)->bool`
       (X_CHOOSE_THEN `x1:(A^2->bool)->bool` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`1`; `x0:(A^2->bool)->bool`] THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `1`;
                     `x0:(A^2->bool)->bool`; `x1:(A^2->bool)->bool`]
        LATTICE_VERTEX_WITHIN_EQ_DISTANCE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `xi:(A^2->bool)->bool`]
    EXISTS_LATTICE_VERTEX_ACTION_STANDARD_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A^2^2` STRIP_ASSUME_TAC) THEN
  (* The sum over representatives of the vertices. *)
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `f:A->A`; `g:B->B`;
                 `d:A^2^2`; `u:B`; `k:int`; `psi:A^2^2->complex`]
    CBDO_VERTEX_SUM_REGROUP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{x | x IN lattice_vertices (R:B ring,K:A ring) h /\
           graph_distance (bruhat_tits_edges (R,K) h) x
             (lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) x) <= i}` THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; LE_REFL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A^2^2->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "pineq")
     (CONJUNCTS_THEN2 (LABEL_TAC "pcover") (SUBST1_TAC o SYM)))))) THEN
  (* Abbreviations. *)
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC
   `U = IMAGE (ring_matrix_map (h:B->A))
              (group_carrier(general_linear_group R)):A^2^2->bool` THEN
  ABBREV_TAC
   `Z = IMAGE (\m. (ring_matrix_scalar K
                     (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2))
              (:int)` THEN
  ABBREV_TAC
   `H = {t:A^2^2 | t IN group_carrier G /\
                   group_mul G (group_mul G t d)
                     (group_inv G (ring_matrix_map (f:A->A) t)) = d}` THEN
  SUBGOAL_THEN
   `!t:A^2^2. t IN group_carrier G /\
              group_mul G (group_mul G t d)
                (group_inv G (ring_matrix_map (f:A->A) t)) = d <=>
              t IN H`
  (LABEL_TAC "inH") THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `H SUBSET group_carrier (G:(A^2^2)group) /\ (Z:A^2^2->bool) SUBSET H /\
    U SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET];
      REWRITE_TAC[SUBSET] THEN
      USE_THEN "inH" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "ztc" (fun th -> MESON_TAC[th]);
      ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a x:A^2^2. a IN Z /\ x IN group_carrier G /\
                group_mul G (group_inv G x) (group_mul G a x) IN U
                ==> a = group_id G`
  (LABEL_TAC "ztriv") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "zu" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `a:A^2^2 = group_mul G (group_inv G x) (group_mul G a x)`
    SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `(a:A^2^2) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    USE_THEN "central" (MP_TAC o SPECL [`a:A^2^2`; `x:A^2^2`]) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN GROUP_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{t:A^2^2 | t IN H /\
               group_mul G (group_inv G (group_id G))
                 (group_mul G t (group_id G)) IN U} = H INTER U`
  (LABEL_TAC "st1") THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN X_GEN_TAC `t:A^2^2` THEN
    ASM_CASES_TAC `(t:A^2^2) IN H` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:A^2^2) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    CBDO_ASM_SIMP_TAC[GROUP_INV_ID; GROUP_MUL_RID; GROUP_MUL_LID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* The index is finite. *)
    MP_TAC(ISPECL
     [`G:(A^2^2)group`; `top:(A^2^2)topology`; `nu:(A^2^2)measure_space`;
      `H:A^2^2->bool`; `U:A^2^2->bool`; `Z:A^2^2->bool`; `x1:A^2^2`;
      `group_id G:A^2^2`] CBDO_COVOLUME_POINTS) THEN
    ASM_REWRITE_TAC[GROUP_ID] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `H:A^2^2->bool`;
      `{x | x IN lattice_vertices (R:B ring,K:A ring) h /\
            graph_distance (bruhat_tits_edges (R,K) h) x
              (lattice_vertex_twisted_action K (d:A^2^2) (f:A->A) x) <= n}`;
      `x1:A^2^2`] CBDO_STABLE_SET_COSETS_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:A^2^2`; `x:(A^2->bool)->bool`] THEN
    USE_THEN "inH" (fun th -> REWRITE_TAC[GSYM th]) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "act_in" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `f:A->A`; `g:B->B`;
                   `d:A^2^2`; `t:A^2^2`; `x:(A^2->bool)->bool`]
      CBDO_TWISTED_CENTRALIZER_COMMUTES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "act_dist" (MP_TAC o SPECL
     [`t:A^2^2`; `x:(A^2->bool)->bool`;
      `lattice_vertex_twisted_action K (d:A^2^2) (f:A->A)
         (x:(A^2->bool)->bool)`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LATTICE_VERTEX_TWISTED_ACTION_IN_LATTICE_VERTICES THEN
      MAP_EVERY EXISTS_TAC [`g:B->B`] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "G" THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The orbital integral. *)
  MP_TAC(ISPECL
   [`G:(A^2^2)group`; `top:(A^2^2)topology`;
    `ring_matrix_map (f:A->A):A^2^2->A^2^2`; `mu:(A^2^2)measure_space`;
    `nu:(A^2^2)measure_space`; `H:A^2^2->bool`; `U:A^2^2->bool`;
    `Z:A^2^2->bool`; `P:A^2^2->bool`; `d:A^2^2`; `group_id G:A^2^2`;
    `psi:A^2^2->complex`]
   (INST_TYPE [`:2`,`:N`] TWISTED_ORBITAL_INTEGRAL_ORBIT_SUM)) THEN
  ASM_REWRITE_TAC[GROUP_ID; COMPLEX_CMUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [hecke_functions]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(u1:A^2^2) IN group_carrier G /\ u2 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    USE_THEN "inH" (fun th -> SIMP_TAC[GSYM th])]);;

(* The plain twin: the twisted statement at the identity automorphism.       *)

let GL2_ORBITAL_INTEGRAL_VERTEX_SUM = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (p:B) (top:(A^2^2)topology)
     (mu:(A^2^2)measure_space) (nu:(A^2^2)measure_space) (c:A^2^2) u k
     (psi:A^2^2->complex).
      DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
          FINITE(ring_carrier(quotient_ring R (ideal_generated R {p}))) /\
      haar_measure (general_linear_group K) top mu /\ open_in top (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) /\
          compact_in top (IMAGE (ring_matrix_map h)
          (group_carrier(general_linear_group R))) /\ measure_value mu (IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R))) = &1 /\
      c IN group_carrier(general_linear_group K) /\ ring_unit R u /\
          ring_matrix_det K c = ring_mul K (h u) (group_zpow (unit_group K) (h
          p) k) /\
      (!x y. x IN group_centralizer (general_linear_group K) {c} /\ y IN
          group_centralizer (general_linear_group K) {c}
             ==> group_mul (general_linear_group K) x y = group_mul
                 (general_linear_group K) y x) /\
      haar_measure (subgroup_generated (general_linear_group K)
          (group_centralizer (general_linear_group K) {c})) (subtopology top
          (group_centralizer (general_linear_group K) {c})) nu /\
      psi IN hecke_functions (general_linear_group K) (IMAGE (ring_matrix_map
          h) (group_carrier(general_linear_group R))) complex_ring /\
      (FINITE(fixed_vertex_set (R,K) h c) /\ ~(fixed_vertex_set (R,K) h c = {})
          \/
       (?x0 x1. x0 IN lattice_vertices (R,K) h /\ x1 IN lattice_vertices (R,K)
           h /\ lattice_vertex_within (R,K) h (h p) 1 x0 x1 /\ ~(x0 = x1) /\
           lattice_vertex_action K c x0 = x1 /\ lattice_vertex_action K c x1 =
           x0))
      ==> FINITE {left_coset (general_linear_group K) t (group_setmul
          (general_linear_group K) (IMAGE (\m. (ring_matrix_scalar K
          (group_zpow (unit_group K) (h p) m):A^2^2)) (:int))
          (group_centralizer (general_linear_group K) {c} INTER IMAGE
          (ring_matrix_map h) (group_carrier(general_linear_group R)))) | t | t
          IN group_centralizer (general_linear_group K) {c}} /\
          is_orbital_integral_on (general_linear_group K) top c mu nu psi
            (Cx(inv(&(CARD {left_coset (general_linear_group K) t (group_setmul
                (general_linear_group K) (IMAGE (\m. (ring_matrix_scalar K
                (group_zpow (unit_group K) (h p) m):A^2^2)) (:int))
                (group_centralizer (general_linear_group K) {c} INTER IMAGE
                (ring_matrix_map h) (group_carrier(general_linear_group R)))) |
                t | t IN group_centralizer (general_linear_group K) {c}}) *
                measure_value nu (group_centralizer (general_linear_group K)
                {c} INTER IMAGE (ring_matrix_map h)
                (group_carrier(general_linear_group R))))) *
             ring_sum complex_ring {mr | FST mr <= SND mr /\ FST mr + SND mr =
                 k} (\mr. ring_mul complex_ring (ring_of_num complex_ring (CARD
                 {x | x IN lattice_vertices (R,K) h /\ graph_distance
                 (bruhat_tits_edges (R,K) h) x (lattice_vertex_action K c x) =
                 num_of_int(SND mr - FST mr)})) (psi (group_mul
                 (general_linear_group K) (group_zpow (general_linear_group K)
                 (ring_mat2 (h p) (ring_0 K) (ring_0 K) (ring_1 K)) (FST mr))
                 (group_zpow (general_linear_group K) (ring_mat2 (ring_1 K)
                 (ring_0 K) (ring_0 K) (h p)) (SND mr))))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c:A^2^2) IN group_carrier(general_linear_group K)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`; `I:A->A`; `I:B->B`;
    `top:(A^2^2)topology`; `mu:(A^2^2)measure_space`;
    `nu:(A^2^2)measure_space`; `c:A^2^2`; `u:B`; `k:int`;
    `psi:A^2^2->complex`] GL2_TWISTED_ORBITAL_INTEGRAL_VERTEX_SUM) THEN
  REWRITE_TAC[CBDO_RING_MATRIX_MAP_I; LATTICE_VERTEX_TWISTED_ACTION_I;
              TWISTED_FIXED_VERTEX_SET_I; LATTICE_INTEGRAL_AUT_I; I_THM;
              CONTINUOUS_MAP_ID; IS_ORBITAL_INTEGRAL_ON_TWISTED] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CBDO_TWISTED_CENTRALIZER_ID th]) THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Unramified cyclic extensions: the twisted centralizer of d is the         *)
(* image of the centralizer of c when the norm of d is the image of c;       *)
(* indices and coupled measures.                                             *)
(* ------------------------------------------------------------------------- *)

(* The setting unramified_cyclic_dvr_extension unfolded: homomorphisms, s    *)
(* fixes j(K) and has n-th iterate the identity on the upper field, the      *)
(* fixed field is j(K), and j x is integral only if x is.                    *)

let CBDO_UNRAMIFIED_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
                                        p n
        ==> DVR R /\ field_of_fractions (R,K) h /\ ring_irreducible R p /\
            DVR R' /\ field_of_fractions (R',K') h' /\
            ring_irreducible R' (j' p) /\
            ring_homomorphism(K,K') j /\ ring_monomorphism(K,K') j /\
            ring_homomorphism(R,R') j' /\
            (!r. r IN ring_carrier R ==> j(h r) = h'(j' r)) /\
            ring_homomorphism(K',K') s /\
            (!x. x IN ring_carrier K ==> s(j x) = j x) /\
            (!y. y IN ring_carrier K' ==> ITER n s y = y) /\
            (!y. y IN ring_carrier K' /\ s y = y
                 ==> y IN IMAGE j (ring_carrier K)) /\
            (!x. x IN ring_carrier K
                 ==> (j x IN IMAGE h' (ring_carrier R') <=>
                      x IN IMAGE h (ring_carrier R)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[unramified_cyclic_dvr_extension] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [lattice_integral_hom])
  THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`]
    CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(K',K') (s:C->C) /\ ring_homomorphism(R',R') (s':D->D) /\
    (!r. r IN ring_carrier R' ==> s((h':D->C) r) = h'(s' r))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `lattice_integral_aut ((R':D ring,K':C ring),h') (s,s')` THEN
    REWRITE_TAC[lattice_integral_aut; ring_automorphism] THEN
    MESON_TAC[RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(K,K') (j:A->C)` ASSUME_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier K ==> (s:C->C)((j:A->C) x) = j x`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
      `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`]
     LATTICE_INTEGRAL_AUT_FIX_FRACTIONS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`R':D ring`; `K':C ring`; `h':D->C`; `s:C->C`; `s':D->D`; `n:num`]
     LATTICE_INTEGRAL_AUT_ITER_I) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:C` THEN STRIP_TAC THEN
    ASM_CASES_TAC `y:C = ring_0 K'` THENL
     [REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_0 K:A` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`R':D ring`; `K':C ring`; `h':D->C`; `(j':B->D) p`;
                   `y:C`] DVR_UNIT_ZPOW_EXISTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:D` (X_CHOOSE_THEN `k:int`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(u:D) IN ring_carrier R'` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:C->C) (group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) k) =
      group_zpow (unit_group K') (h' (j' p)) k`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`unit_group (K':C ring)`; `unit_group (K':C ring)`;
                     `s:C->C`] GROUP_HOMOMORPHISM_ZPOW) THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
      DISCH_THEN(MP_TAC o SPECL [`(h':D->C) ((j':B->D) p)`; `k:int`]) THEN
      SUBGOAL_THEN `(j':B->D) p IN ring_carrier R'` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(s':D->D) u IN ring_carrier R' /\ (h':D->C) u IN ring_carrier K' /\
      (h':D->C) (s' u) IN ring_carrier K'`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN `(s':D->D) u = u` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I
        [ring_monomorphism] o check (fun th ->
          can (find_term (fun t -> t = `h':D->C`)) (concl th) &&
          can (find_term (fun t -> is_const t &&
                 fst(dest_const t) = "ring_monomorphism")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CBDO_UNIT_CANCEL THEN
      MAP_EVERY EXISTS_TAC
       [`K':C ring`;
        `group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) k`;
        `ring_inv K'
          (group_zpow (unit_group K') ((h':D->C) ((j':B->D) p)) k)`] THEN
      ASM_SIMP_TAC[RING_MUL_RINV; RING_INV] THEN
      UNDISCH_TAC `(s:C->C) y = y` THEN ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN `(u:D) IN IMAGE (j':B->D) (ring_carrier R)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `u0:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_mul K ((h:B->A) u0) (group_zpow (unit_group K) (h p) k)` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]] THEN
    SUBGOAL_THEN `(h:B->A) u0 IN ring_carrier K` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`unit_group (K:A ring)`; `unit_group (K':C ring)`;
                   `j:A->C`] GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
    DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `k:int`]) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`;
                     `K':C ring`; `h':D->C`; `j:A->C`; `j':B->D`; `p:B`]
        LATTICE_INTEGRAL_HOM_DVR_DESCENT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(j':B->D) a` THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]]]);;

(* The same facts for matrices.                                              *)

let CBDO_UNRAMIFIED_MATRIX_FACTS = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
                                        p n
        ==> group_homomorphism
             (general_linear_group K:(A^2^2)group,general_linear_group K')
             (ring_matrix_map j) /\
            group_homomorphism
             (general_linear_group K':(C^2^2)group,general_linear_group K')
             (ring_matrix_map s) /\
            (!m0:A^2^2. ring_matrix K m0
                        ==> ring_matrix_map s (ring_matrix_map j m0) =
                            ring_matrix_map j m0) /\
            (!m:C^2^2. ring_matrix K' m
                       ==> ITER n (ring_matrix_map s) m = m) /\
            (!t:C^2^2. ring_matrix K' t /\ ring_matrix_map s t = t
                       ==> ?t0:A^2^2. ring_matrix K t0 /\
                                      t = ring_matrix_map j t0) /\
            (!t0:A^2^2.
                t0 IN group_carrier(general_linear_group K)
                ==> (ring_matrix_map j t0 IN
                     IMAGE (ring_matrix_map h')
                           (group_carrier(general_linear_group R')) <=>
                     t0 IN IMAGE (ring_matrix_map h)
                                 (group_carrier(general_linear_group R)))) /\
            (!(a:A^2^2) b. ring_matrix K a /\ ring_matrix K b /\
                           ring_matrix_map j a = ring_matrix_map j b
                           ==> a = b) /\
            (!t0:A^2^2. ring_matrix K t0 /\
                        ring_matrix_map j t0 IN
                        group_carrier(general_linear_group K')
                        ==> t0 IN group_carrier(general_linear_group K))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDO_UNRAMIFIED_FACTS) THEN
  SUBGOAL_THEN `field (K:A ring) /\ field (K':C ring) /\
                ring_monomorphism(R,K) (h:B->A) /\
                ring_monomorphism(R',K') (h':D->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_GENERAL_LINEAR_GROUP];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_MAP_COMPATIBLE THEN
    EXISTS_TAC `K:A ring` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[CBDO_ITER_RING_MATRIX_MAP] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RING_MATRIX_MAP_ID] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_EQ THEN EXISTS_TAC `K':C ring` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `t:C^2^2` THEN
    SUBGOAL_THEN `?a b c d:C. t:C^2^2 = ring_mat2 a b c d`
     (REPEAT_TCL CHOOSE_THEN SUBST1_TAC)
    THENL [MESON_TAC[RING_MAT2_EXPAND]; ALL_TAC] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ; RING_MATRIX_MAT2] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:C) IN IMAGE (j:A->C) (ring_carrier K) /\
      (b:C) IN IMAGE j (ring_carrier K) /\
      (c:C) IN IMAGE j (ring_carrier K) /\
      (d:C) IN IMAGE j (ring_carrier K)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a0:A` STRIP_ASSUME_TAC)
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `b0:A` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC)
                       (X_CHOOSE_THEN `d0:A` STRIP_ASSUME_TAC)))) THEN
    EXISTS_TAC `ring_mat2 (a0:A) b0 c0 d0` THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAT2; RING_MATRIX_MAP_MAT2];
    X_GEN_TAC `t0:A^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->C) (t0:A^2^2) IN
      group_carrier(general_linear_group K')`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_GL_IMAGE_ENTRIES] THEN
    MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`; `t0:A^2^2`]
      RING_MATRIX_MAP_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `ring_matrix K (t0:A^2^2) /\ ring_matrix K (ring_matrix_inv K t0)`
    MP_TAC THENL
     [REWRITE_TAC[RING_MATRIX_INV] THEN
      ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      ALL_TAC] THEN
    REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
    EQ_TAC THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `k:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `k:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "IMAGE")) (concl th))) THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`]
      RING_MATRIX_MAP_INJECTIVE) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t0:A^2^2` THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[RING_MATRIX_DET_MAP; FIELD_UNIT; RING_MATRIX_DET] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_MATRIX_DET_MAP]]);;

(* The twisted centralizer of d is the image of the centralizer of c.        *)

let CBDO_UNRAMIFIED_TC_EQ = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
    (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:A^2^2) (d:C^2^2).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
                                        p n /\
        c IN group_carrier(general_linear_group K) /\
        ~(ring_sub K (ring_pow K (ring_matrix_trace K c) 2)
                     (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)) =
          ring_0 K) /\
        d IN group_carrier(general_linear_group K') /\
        sigma_norm_pow (general_linear_group K') (ring_matrix_map s) n d =
        ring_matrix_map j c
        ==> {t | t IN group_carrier (general_linear_group K') /\
                 group_mul (general_linear_group K')
                   (group_mul (general_linear_group K') t d)
                   (group_inv (general_linear_group K')
                      ((ring_matrix_map s) t)) = d} =
            IMAGE (ring_matrix_map j)
                  (group_centralizer (general_linear_group K) {c})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDO_UNRAMIFIED_FACTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDO_UNRAMIFIED_MATRIX_FACTS) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC (el 0 l) THEN ASSUME_TAC (el 1 l) THEN
    LABEL_TAC "m3" (el 2 l) THEN LABEL_TAC "m4" (el 3 l) THEN
    LABEL_TAC "m5" (el 4 l) THEN LABEL_TAC "m6" (el 5 l) THEN
    LABEL_TAC "m7" (el 6 l) THEN LABEL_TAC "m8" (el 7 l)) THEN
  SUBGOAL_THEN `field (K:A ring) /\ field (K':C ring)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_OF_FRACTIONS_IMP_MONOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix K (c:A^2^2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->C) (c:A^2^2) IN
    group_carrier(general_linear_group K')`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MATRIX_MAP_IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit K'
     (ring_sub K'
       (ring_pow K' (ring_matrix_trace K' (ring_matrix_map (j:A->C) c)) 2)
       (ring_mul K' (ring_of_num K' 4)
                    (ring_matrix_det K' (ring_matrix_map j (c:A^2^2)))))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub K'
       (ring_pow K' (ring_matrix_trace K' (ring_matrix_map (j:A->C) c)) 2)
       (ring_mul K' (ring_of_num K' 4)
                    (ring_matrix_det K' (ring_matrix_map j (c:A^2^2)))) =
      j(ring_sub K (ring_pow K (ring_matrix_trace K c) 2)
                   (ring_mul K (ring_of_num K 4) (ring_matrix_det K c)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_TRACE_MAP; RING_MATRIX_DET_MAP;
                   RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
                   RING_HOMOMORPHISM_POW; RING_HOMOMORPHISM_RING_OF_NUM;
                   RING_POW; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
                   RING_MATRIX_TRACE_IN_CARRIER];
      ASM_SIMP_TAC[FIELD_UNIT] THEN
      ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
                    RING_SUB; RING_POW; RING_MUL; RING_OF_NUM;
                    RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (s:C->C) (ring_matrix_map (j:A->C) (c:A^2^2)) =
    ring_matrix_map j c`
  ASSUME_TAC THENL [USE_THEN "m3" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC `G' = general_linear_group (K':C ring):(C^2^2)group` THEN
  ABBREV_TAC `jc:C^2^2 = ring_matrix_map (j:A->C) (c:A^2^2)` THEN
  SUBGOAL_THEN
   `!x y:C^2^2. x IN group_centralizer G' {jc} /\
                y IN group_centralizer G' {jc}
                ==> group_mul G' x y = group_mul G' y x`
  (LABEL_TAC "abel") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G'" THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
    EXISTS_TAC `jc:C^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:C^2^2. x IN group_centralizer G' {jc} <=>
               x IN group_carrier G' /\
               group_mul G' x jc = group_mul G' jc x) /\
    (!x:A^2^2. x IN group_centralizer G {c} <=>
               x IN group_carrier G /\ group_mul G x c = group_mul G c x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cen'") (LABEL_TAC "cen")) THENL
   [CBDO_ASM_SIMP_TAC[GROUP_CENTRALIZER; SING_SUBSET; IN_ELIM_THM; IN_SING;
                 FORALL_UNWIND_THM2];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix K' (d:C^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "G'" THEN
    ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:C^2^2) IN group_centralizer G' {jc}` ASSUME_TAC THENL
   [USE_THEN "cen'" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G':(C^2^2)group`; `ring_matrix_map (s:C->C):C^2^2->C^2^2`;
                   `n:num`; `d:C^2^2`] SIGMA_NORM_POW_COMMUTE) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "m4" (MP_TAC o SPEC `d:C^2^2`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `t:C^2^2` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:C->C) (t:C^2^2) IN group_carrier G' /\
      ring_matrix K' t /\ group_inv G' t IN group_carrier G' /\
      ring_matrix K' (group_inv G' t)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE];
        EXPAND_TAC "G'" THEN
        ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
        CBDO_ASM_SIMP_TAC[GROUP_INV];
        EXPAND_TAC "G'" THEN
        ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX; GROUP_INV]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:C->C) (group_inv G' t) =
      group_inv G' (ring_matrix_map s (t:C^2^2))`
    ASSUME_TAC THENL [ASM_SMT_TAC[GROUP_HOMOMORPHISM_INV]; ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G' (t:C^2^2) jc = group_mul G' jc t`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G':(C^2^2)group`;
                     `ring_matrix_map (s:C->C):C^2^2->C^2^2`;
                     `n:num`; `group_inv G' t:C^2^2`; `d:C^2^2`]
        SIGMA_NORM_POW_SIGMA_CONJ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "m4" (fun th -> CBDO_ASM_SIMP_TAC[th; GROUP_INV_INV]) THEN
      SUBGOAL_THEN
       `group_mul G' (t:C^2^2)
          (group_mul G' d (group_inv G' (ring_matrix_map (s:C->C) t))) = d`
      SUBST1_TAC THENL
       [CBDO_ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_INV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(jc:C^2^2) IN group_carrier G'` MP_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(t:C^2^2) IN group_carrier G'` THEN
      SPEC_TAC(`jc:C^2^2`,`z:C^2^2`) THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G' (t:C^2^2) d = group_mul G' d t`
    ASSUME_TAC THENL
     [USE_THEN "abel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cen'" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix_map (s:C->C) (t:C^2^2) = t` ASSUME_TAC THENL
     [UNDISCH_TAC
       `group_mul G' (group_mul G' (t:C^2^2) d)
          (group_inv G' (ring_matrix_map (s:C->C) t)) = d` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(t:C^2^2) IN group_carrier G' /\ d IN group_carrier G' /\
        ring_matrix_map (s:C->C) t IN group_carrier G'`
      MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`ring_matrix_map (s:C->C) (t:C^2^2)`,`z:C^2^2`) THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN GROUP_TAC;
      ALL_TAC] THEN
    USE_THEN "m5" (MP_TAC o SPEC `t:C^2^2`) THEN
    CBDO_ANTS_TAC(ASM_REWRITE_TAC[]) THEN
    DISCH_THEN(X_CHOOSE_THEN `t0:A^2^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t0:A^2^2` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `(t0:A^2^2) IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "m8" MATCH_MP_TAC THEN ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "m7" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MUL];
      EXPAND_TAC "G" THEN REWRITE_TAC[GENERAL_LINEAR_GROUP; RING_MATRIX_MUL];
      MP_TAC(ISPECL [`G:(A^2^2)group`; `G':(C^2^2)group`;
                     `ring_matrix_map (j:A->C):A^2^2->C^2^2`]
        GROUP_HOMOMORPHISM_MUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> CBDO_ASM_SIMP_TAC[th]) THEN
      ASM_SMT_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `t0:A^2^2` (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))
    THEN USE_THEN "cen" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix K (t0:A^2^2)` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN
      ASM_SMT_TAC[GENERAL_LINEAR_GROUP_IMP_RING_MATRIX];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->C) (t0:A^2^2) IN group_carrier G'`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
    USE_THEN "m3" (fun th -> CBDO_ASM_SIMP_TAC[th]) THEN
    SUBGOAL_THEN
     `group_mul G' (ring_matrix_map (j:A->C) (t0:A^2^2)) d =
      group_mul G' d (ring_matrix_map j t0)`
    MP_TAC THENL
     [USE_THEN "abel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "cen'" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->C) (t0:A^2^2) IN group_carrier G' /\
      (d:C^2^2) IN group_carrier G'`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`ring_matrix_map (j:A->C) (t0:A^2^2)`,`z:C^2^2`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN GROUP_TAC]);;

(* The scalars (h1 (j1 p))^m of the upper field are the images of the        *)
(* scalars (h p)^m.                                                          *)

let CBDO_UNRAMIFIED_SCALARS_IMAGE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C)
    (j:A->C) (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num).
        unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s')
                                        p n
        ==> IMAGE (\m. (ring_matrix_scalar K'
                         (group_zpow (unit_group K') (h' (j' p)) m):C^2^2))
                  (:int) =
            IMAGE (ring_matrix_map j)
                  (IMAGE (\m. (ring_matrix_scalar K
                         (group_zpow (unit_group K) (h p) m):A^2^2)) (:int))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDO_UNRAMIFIED_FACTS) THEN
  MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`] CBDO_DVR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC IMAGE_EQ THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  MP_TAC(ISPECL [`K:A ring`; `K':C ring`; `j:A->C`;
                 `group_zpow (unit_group K) ((h:B->A) p) m`]
    (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`unit_group (K:A ring)`; `unit_group (K':C ring)`;
                 `j:A->C`] GROUP_HOMOMORPHISM_ZPOW) THEN
  ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP] THEN
  DISCH_THEN(MP_TAC o SPECL [`(h:B->A) p`; `m:int`]) THEN
  ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM]);;

(* The twisted centralizer of d and its index.                               *)

let UNRAMIFIED_TWISTED_CENTRALIZER = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
    (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:A^2^2) (d:C^2^2).
      unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p n
          /\
      c IN group_carrier(general_linear_group K) /\ ~(ring_sub K (ring_pow K
          (ring_matrix_trace K c) 2) (ring_mul K (ring_of_num K 4)
          (ring_matrix_det K c)) = ring_0 K) /\
      d IN group_carrier(general_linear_group K') /\ sigma_norm_pow
          (general_linear_group K') (ring_matrix_map s) n d = ring_matrix_map j
          c
      ==> {t | t IN group_carrier (general_linear_group K') /\ group_mul
          (general_linear_group K') (group_mul (general_linear_group K') t d)
          (group_inv (general_linear_group K') ((ring_matrix_map s) t)) = d} =
          IMAGE (ring_matrix_map j) (group_centralizer (general_linear_group K)
              {c}) /\
          (FINITE {left_coset (general_linear_group K) t (group_setmul
              (general_linear_group K) (IMAGE (\m. (ring_matrix_scalar K
              (group_zpow (unit_group K) (h p) m):A^2^2)) (:int))
              (group_centralizer (general_linear_group K) {c} INTER IMAGE
              (ring_matrix_map h) (group_carrier(general_linear_group R)))) | t
              | t IN group_centralizer (general_linear_group K) {c}}
           ==> FINITE {left_coset (general_linear_group K') t (group_setmul
               (general_linear_group K') (IMAGE (\m. (ring_matrix_scalar K'
               (group_zpow (unit_group K') (h' (j' p)) m):C^2^2)) (:int)) ({t |
               t IN group_carrier (general_linear_group K') /\ group_mul
               (general_linear_group K') (group_mul (general_linear_group K') t
               d) (group_inv (general_linear_group K') ((ring_matrix_map s) t))
               = d} INTER IMAGE (ring_matrix_map h')
               (group_carrier(general_linear_group R')))) | t | t IN {t | t IN
               group_carrier (general_linear_group K') /\ group_mul
               (general_linear_group K') (group_mul (general_linear_group K') t
               d) (group_inv (general_linear_group K') ((ring_matrix_map s) t))
               = d}} /\
               CARD {left_coset (general_linear_group K') t (group_setmul
                   (general_linear_group K') (IMAGE (\m. (ring_matrix_scalar K'
                   (group_zpow (unit_group K') (h' (j' p)) m):C^2^2)) (:int))
                   ({t | t IN group_carrier (general_linear_group K') /\
                   group_mul (general_linear_group K') (group_mul
                   (general_linear_group K') t d) (group_inv
                   (general_linear_group K') ((ring_matrix_map s) t)) = d}
                   INTER IMAGE (ring_matrix_map h')
                   (group_carrier(general_linear_group R')))) | t | t IN {t | t
                   IN group_carrier (general_linear_group K') /\ group_mul
                   (general_linear_group K') (group_mul (general_linear_group
                   K') t d) (group_inv (general_linear_group K')
                   ((ring_matrix_map s) t)) = d}} =
               CARD {left_coset (general_linear_group K) t (group_setmul
                   (general_linear_group K) (IMAGE (\m. (ring_matrix_scalar K
                   (group_zpow (unit_group K) (h p) m):A^2^2)) (:int))
                   (group_centralizer (general_linear_group K) {c} INTER IMAGE
                   (ring_matrix_map h) (group_carrier(general_linear_group
                   R)))) | t | t IN group_centralizer (general_linear_group K)
                   {c}})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
    `d:C^2^2`] CBDO_UNRAMIFIED_TC_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDO_UNRAMIFIED_FACTS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDO_UNRAMIFIED_MATRIX_FACTS) THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC (el 0 l) THEN ASSUME_TAC (el 1 l) THEN
    LABEL_TAC "m6" (el 5 l)) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP CBDO_UNRAMIFIED_SCALARS_IMAGE) THEN
  SUBGOAL_THEN
   `group_centralizer (general_linear_group K) {c:A^2^2} SUBSET
    group_carrier(general_linear_group K)`
  ASSUME_TAC THENL
   [MESON_TAC[SUBGROUP_GROUP_CENTRALIZER; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (ring_matrix_map (j:A->C))
          (group_centralizer (general_linear_group K) {c:A^2^2}) INTER
    IMAGE (ring_matrix_map (h':D->C))
          (group_carrier(general_linear_group R')) =
    IMAGE (ring_matrix_map j)
          (group_centralizer (general_linear_group K) {c} INTER
           IMAGE (ring_matrix_map (h:B->A))
                 (group_carrier(general_linear_group R)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; IMP_CONJ; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `t0:A^2^2` THEN DISCH_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[IN_INTER] THEN
      USE_THEN "m6" (MP_TAC o SPEC `t0:A^2^2`) THEN
      CBDO_ANTS_TAC(ASM_SMT_TAC[SUBSET]) THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER] THEN
      X_GEN_TAC `t0:A^2^2` THEN STRIP_TAC THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
      USE_THEN "m6" (MP_TAC o SPEC `t0:A^2^2`) THEN
      CBDO_ANTS_TAC(ASM_SMT_TAC[SUBSET]) THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (K:A ring):(A^2^2)group`;
    `general_linear_group (K':C ring):(C^2^2)group`;
    `ring_matrix_map (j:A->C):A^2^2->C^2^2`;
    `group_centralizer (general_linear_group K) {c:A^2^2}`;
    `IMAGE (\m. (ring_matrix_scalar K
                  (group_zpow (unit_group K) ((h:B->A) p) m):A^2^2)) (:int)`;
    `group_centralizer (general_linear_group K) {c:A^2^2} INTER
     IMAGE (ring_matrix_map (h:B->A))
           (group_carrier(general_linear_group R))`]
   CBDO_MONO_COSETS_IMAGE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_MONOMORPHISM_GENERAL_LINEAR_GROUP] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`R:B ring`; `K:A ring`; `h:B->A`; `p:B`]
      CBDO_SCALAR_GROUP_FACTS) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[SUBGROUP_OF_IMP_SUBSET];
    ASM_SMT_TAC[SUBSET; IN_INTER]]);;

(* The measures of the stabilizers under coupled measures.                   *)

let UNRAMIFIED_TWISTED_COUPLED_MEASURE = prove
 (`!(R:B ring) (K:A ring) (h:B->A) (R':D ring) (K':C ring) (h':D->C) (j:A->C)
    (j':B->D) (s:C->C) (s':D->D) (p:B) (n:num) (c:A^2^2) (d:C^2^2)
     (nu1:(A^2^2)measure_space) (nu2:(C^2^2)measure_space) (x:A^2^2).
      unramified_cyclic_dvr_extension ((R,K),h) ((R',K'),h') (j,j') (s,s') p n
          /\
      c IN group_carrier(general_linear_group K) /\ ~(ring_sub K (ring_pow K
          (ring_matrix_trace K c) 2) (ring_mul K (ring_of_num K 4)
          (ring_matrix_det K c)) = ring_0 K) /\
      d IN group_carrier(general_linear_group K') /\ sigma_norm_pow
          (general_linear_group K') (ring_matrix_map s) n d = ring_matrix_map j
          c /\
      measure_carrier nu1 = group_centralizer (general_linear_group K) {c} /\
      measure_carrier nu2 = {t | t IN group_carrier (general_linear_group K')
          /\ group_mul (general_linear_group K') (group_mul
          (general_linear_group K') t d) (group_inv (general_linear_group K')
          ((ring_matrix_map s) t)) = d} /\
      twisted_coupled (general_linear_group K') (ring_matrix_map j) (group_id
          (general_linear_group K')) nu1 nu2 /\
      x IN group_carrier(general_linear_group K)
      ==> measure_value nu2 ({t | t IN {t | t IN group_carrier
          (general_linear_group K') /\ group_mul (general_linear_group K')
          (group_mul (general_linear_group K') t d) (group_inv
          (general_linear_group K') ((ring_matrix_map s) t)) = d} /\ group_mul
          (general_linear_group K') (group_inv (general_linear_group K')
          (ring_matrix_map j x)) (group_mul (general_linear_group K') t
          (ring_matrix_map j x)) IN IMAGE (ring_matrix_map h')
          (group_carrier(general_linear_group R'))}) =
          measure_value nu1 ({t | t IN group_centralizer (general_linear_group
              K) {c} /\ group_mul (general_linear_group K) (group_inv
              (general_linear_group K) x) (group_mul (general_linear_group K) t
              x) IN IMAGE (ring_matrix_map h)
              (group_carrier(general_linear_group R))}) /\
          measure_value nu2 ({t | t IN group_carrier (general_linear_group K')
              /\ group_mul (general_linear_group K') (group_mul
              (general_linear_group K') t d) (group_inv (general_linear_group
              K') ((ring_matrix_map s) t)) = d} INTER IMAGE (ring_matrix_map
              h') (group_carrier(general_linear_group R'))) =
          measure_value nu1 (group_centralizer (general_linear_group K) {c}
              INTER IMAGE (ring_matrix_map h)
              (group_carrier(general_linear_group R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`R:B ring`; `K:A ring`; `h:B->A`; `R':D ring`; `K':C ring`; `h':D->C`;
    `j:A->C`; `j':B->D`; `s:C->C`; `s':D->D`; `p:B`; `n:num`; `c:A^2^2`;
    `d:C^2^2`] CBDO_UNRAMIFIED_TC_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDO_UNRAMIFIED_FACTS o check
   (fun th -> can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "unramified_cyclic_dvr_extension")) (concl th)))
  THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CBDO_UNRAMIFIED_MATRIX_FACTS o check
   (fun th -> can (find_term (fun t -> is_const t &&
       fst(dest_const t) = "unramified_cyclic_dvr_extension")) (concl th)))
  THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    ASSUME_TAC (el 0 l) THEN ASSUME_TAC (el 1 l) THEN
    LABEL_TAC "m6" (el 5 l)) THEN
  ABBREV_TAC `G = general_linear_group (K:A ring):(A^2^2)group` THEN
  ABBREV_TAC `G' = general_linear_group (K':C ring):(C^2^2)group` THEN
  ABBREV_TAC `cen = group_centralizer G {c:A^2^2}` THEN
  SUBGOAL_THEN `(cen:A^2^2->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [EXPAND_TAC "cen" THEN
    MESON_TAC[SUBGROUP_GROUP_CENTRALIZER; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:A^2^2. y IN group_carrier G
              ==> ring_matrix_map (j:A->C) y IN group_carrier G'`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; SUBSET; FUN_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y:A^2^2. y IN cen
               ==> ring_matrix_map (j:A->C) y IN group_carrier G') /\
    IMAGE (ring_matrix_map (j:A->C)) (cen:A^2^2->bool) SUBSET
    group_carrier G'`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G':(C^2^2)group`; `ring_matrix_map (j:A->C):A^2^2->C^2^2`;
    `nu1:(A^2^2)measure_space`; `nu2:(C^2^2)measure_space`]
   CBDO_COUPLED_VALUE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cv") THEN
  MP_TAC(ISPECL [`G:(A^2^2)group`; `G':(C^2^2)group`;
                 `ring_matrix_map (j:A->C):A^2^2->C^2^2`]
    GROUP_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL [`G:(A^2^2)group`; `G':(C^2^2)group`;
                 `ring_matrix_map (j:A->C):A^2^2->C^2^2`]
    GROUP_HOMOMORPHISM_INV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "jinv") THEN DISCH_THEN(LABEL_TAC "jmul") THEN
  CONJ_TAC THENL
   [USE_THEN "cv" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    X_GEN_TAC `t0:A^2^2` THEN
    ASM_CASES_TAC `(t0:A^2^2) IN cen` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    SUBGOAL_THEN `(t0:A^2^2) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G' (group_inv G' (ring_matrix_map (j:A->C) x))
        (group_mul G' (ring_matrix_map j (t0:A^2^2)) (ring_matrix_map j x)) =
      ring_matrix_map j
        (group_mul G (group_inv G x) (group_mul G t0 x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      USE_THEN "m6" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]];
    USE_THEN "cv" (fun th ->
      W(MP_TAC o PART_MATCH (lhand o rand) th o lhand o snd)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[INTER_SUBSET]; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    X_GEN_TAC `t0:A^2^2` THEN
    ASM_CASES_TAC `(t0:A^2^2) IN cen` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE] THEN
    USE_THEN "m6" MATCH_MP_TAC THEN ASM_SMT_TAC[SUBSET]]);;

the_interface := cbd_inert_orbits_saved_interface;;
type_invention_error := cbd_inert_orbits_saved_tie;;
