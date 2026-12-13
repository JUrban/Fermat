(* ========================================================================= *)
(* SATURATED LATTICES IN A POWER OF A TATE MODULE: SEPARATION, AND THE       *)
(* VECTORS WHOSE POINTS LIE IN A FAMILY OF SUBGROUPS ON WHICH TWO SETS OF    *)
(* OPERATORS ACT IN A KNOWN WAY.                                             *)
(*                                                                           *)
(* Let r be a ring that is complete for an ideal j with a prime number p in  *)
(* j, G an abelian group, and lat a homomorphism from the free module r^N    *)
(* to the d-fold product of the Tate module of G at p that is SATURATED: the *)
(* points lat x i n (i < d) are all the identity exactly when x is p^n y.    *)
(*  - FREE_MODULE_DIVISIBLE_POWERS_EQ_ID: an element of a free module that   *)
(*    is a multiple of every power of an element of j is 0.                  *)
(*  - TATE_MODULE_PRODUCT_LATTICE_SEPARATED, _EQ: a vector all of whose      *)
(*    points are the identity is 0; two vectors with the same points are     *)
(*    equal.                                                                 *)
(*  - TATE_MODULE_PRODUCT_LATTICE_COMPONENT_POW: lat x i (n + m) to the      *)
(*    power p^m is lat x i n.                                                *)
(*  - SATURATED_LATTICE_TORIC_VECTORS: let a family rc of matrices act on    *)
(*    r^N compatibly with maps act s of G (s in ig or fg), let the scalar aq *)
(*    of r act as a map uq of G, and let toric n, fin n be subsets of G with *)
(*    toric n inside fin n such that: act s fixes fin n pointwise (s in ig); *)
(*    act s x / x lies in toric n when x has order dividing n prime to q (s  *)
(*    in ig); act s x = (uq x)^q on toric n (s in fg); uq uq x = x on toric  *)
(*    n. Then every displacement s x - x (s in ig) is a toric vector (all    *)
(*    its points of level p^n lie in toric (p^n)), and on a toric vector w:  *)
(*    the matrices of ig fix w, those of fg multiply w by aq q, and aq aq w  *)
(*    = w. All three are EXACT equations: the congruences modulo every p^n   *)
(*    that the points give are equations by separation.                      *)
(*  - SHIFT_VECTOR_DISPLACEMENT, SHIFT_VECTOR_FREE_MODULE_SMUL: the column   *)
(*    vectors of a displacement and of a scalar multiple.                    *)
(*  - RING_MATRIX_DET_SCALAR_ALL_2: a matrix that multiplies every vector of *)
(*    r^2 by e has determinant e e.                                          *)
(*  - HECKE_ALG_SMUL_COMM_ON_SUBGROUP_OF_FORALL_GEN: a homomorphism from a   *)
(*    subgroup, stable under the Hecke algebra, of a module over the Hecke   *)
(*    algebra to another such module that commutes with the generators X_l   *)
(*    for l in a set s of primes commutes with every polynomial in these     *)
(*    generators (the form on a subgroup and for a set of primes of          *)
(*    HECKE_ALG_SMUL_COMM_OF_FORALL_GEN, FLT/modcurve_eigenideal.ml).        *)
(*                                                                           *)
(*  - SATURATED_LATTICE_TORIC_LINE: for a representation rc in matrices of   *)
(*    size 2 over a discrete valuation ring of characteristic 0 and a        *)
(*    predicate tv on r^2 that holds for the displacements s x - x (s in ig) *)
(*    and gives the three exact equations above with aq the image of an      *)
(*    integer a among 0, 1, -1: if some matrix of ig moves a vector, the     *)
(*    matrices of fg have determinant q, and the matrices of a set dg        *)
(*    normalize those of ig, then a is 1 or -1 and there is a matrix P with  *)
(*    invertible determinant whose first column spans a line that dg keeps,  *)
(*    ig fixes and that contains every displacement, on which fg acts by a q *)
(*    and modulo which fg acts by a (RING_VECTOR_LINE_OF_EIGEN_EQUATIONS_2). *)
(*                                                                           *)
(* Nothing is assumed. The file pins the numeral priorities after its needs  *)
(* lines and restores the interface and the type invention flag at its end.  *)
(* ========================================================================= *)

let mg_g5_lattice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_ip_g3line_base.ml";;
type_invention_error := false;;
needs "FLT/mg_line_exact.ml";;
type_invention_error := false;;
needs "FLT/galrepmatrix2.ml";;
type_invention_error := false;;
needs "FLT/modcurve_eigenideal.ml";;
type_invention_error := true;;

let mg_g5_lattice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Separation.                                                               *)
(* ------------------------------------------------------------------------- *)

let FREE_MODULE_DIVISIBLE_POWERS_EQ_ID = prove
 (`!(r:A ring) j t (k:K->bool) z.
        ring_ideal r j /\ adically_complete r j /\ t IN j /\
        z IN group_carrier(FST(free_module r k)) /\
        (!n. ?y. y IN group_carrier(FST(free_module r k)) /\
                 z = SND(free_module r k) (ring_pow r t n) y)
        ==> z = group_id(FST(free_module r k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i:K. i IN k ==> (z:K->A) i = ring_0 r` ASSUME_TAC THENL
   [X_GEN_TAC `i:K` THEN DISCH_TAC THEN
    MATCH_MP_TAC ADICALLY_COMPLETE_DIVIDES_POW_EQ_0 THEN
    MAP_EVERY EXISTS_TAC [`j:A->bool`; `t:A`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FREE_MODULE_COORDINATE THEN EXISTS_TAC `k:K->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:K->A`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[FREE_MODULE_OPERATIONS; RESTRICTION] THEN
    SUBGOAL_THEN `(t:A) IN ring_carrier r /\ (y:K->A) i IN ring_carrier r`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET];
        MATCH_MP_TAC FREE_MODULE_COORDINATE THEN EXISTS_TAC `k:K->bool` THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[ring_divides] THEN ASM_SIMP_TAC[RING_POW; RING_MUL] THEN
    EXISTS_TAC `(y:K->A) i` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `(z:K->A) IN group_carrier(FST(free_module r k))` THEN
  REWRITE_TAC[CARRIER_FREE_MODULE; FREE_MODULE_OPERATIONS; IN_ELIM_THM] THEN
  REWRITE_TAC[GEN_REWRITE_RULE (BINDER_CONV o BINDER_CONV o LAND_CONV) [IN]
               IN_EXTENSIONAL] THEN
  STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN
  X_GEN_TAC `i:K` THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let TATE_MODULE_PRODUCT_LATTICE_SEPARATED = prove
 (`!(G:Z group) p d (r:A ring) j (lat:(num->A)->num->num->Z) z.
        ring_ideal r j /\ adically_complete r j /\ ring_of_num r p IN j /\
        (!x n. x IN group_carrier
                     (FST(free_module r {i:num | i < dimindex(:N)}))
               ==> ((!i. i < d ==> lat x i n = group_id G) <=>
                    ?y. y IN group_carrier
                              (FST(free_module r
                                     {i:num | i < dimindex(:N)})) /\
                        x = SND(free_module r {i:num | i < dimindex(:N)})
                              (ring_of_num r (p EXP n)) y)) /\
        z IN group_carrier(FST(free_module r {i:num | i < dimindex(:N)})) /\
        (!i n. i < d ==> lat z i n = group_id G)
        ==> z = group_id(FST(free_module r {i:num | i < dimindex(:N)}))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels ["jid"; "cpl"; "pj"; "sat"; "zm"; "zv"]) THEN
  MATCH_MP_TAC FREE_MODULE_DIVISIBLE_POWERS_EQ_ID THEN
  MAP_EVERY EXISTS_TAC [`j:A->bool`; `ring_of_num (r:A ring) p`] THEN
  mg_line_cong_uses ["jid"; "cpl"; "pj"; "zm"] (fun ths ->
    REWRITE_TAC(GSYM RING_OF_NUM_EXP :: ths)) THEN
  X_GEN_TAC `n:num` THEN
  USE_THEN "sat" (MP_TAC o SPECL [`z:num->A`; `n:num`]) THEN
  ANTS_TAC THENL [USE_THEN "zm" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN USE_THEN "zv" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;

let TATE_MODULE_PRODUCT_LATTICE_EQ = prove
 (`!(G:Z group) p d (r:A ring) j (lat:(num->A)->num->num->Z) u w.
        abelian_group G /\
        ring_ideal r j /\ adically_complete r j /\ ring_of_num r p IN j /\
        group_homomorphism
         (FST(free_module r {i:num | i < dimindex(:N)}),
          product_group {i:num | i < d} (\i. tate_module G p)) lat /\
        (!x n. x IN group_carrier
                     (FST(free_module r {i:num | i < dimindex(:N)}))
               ==> ((!i. i < d ==> lat x i n = group_id G) <=>
                    ?y. y IN group_carrier
                              (FST(free_module r
                                     {i:num | i < dimindex(:N)})) /\
                        x = SND(free_module r {i:num | i < dimindex(:N)})
                              (ring_of_num r (p EXP n)) y)) /\
        u IN group_carrier(FST(free_module r {i:num | i < dimindex(:N)})) /\
        w IN group_carrier(FST(free_module r {i:num | i < dimindex(:N)})) /\
        (!i n. i < d ==> lat u i n = lat w i n)
        ==> u = w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["ab"; "jid"; "cpl"; "pj"; "lhom"; "sat"; "um"; "wm"; "uw"]) THEN
  MP_TAC(ISPECL
   [`G:Z group`; `p:num`; `d:num`;
    `FST(free_module (r:A ring) {i:num | i < dimindex(:N)})`;
    `lat:(num->A)->num->num->Z`] TATE_MODULE_PRODUCT_LATTICE_LEVELS) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["ab"; "lhom"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lev") (LABEL_TAC "homs")) THEN
  MP_TAC(ISPECL
   [`FST(free_module (r:A ring) {i:num | i < dimindex(:N)})`;
    `u:num->A`; `w:num->A`] GROUP_DIV_EQ_ID) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["um"; "wm"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC TATE_MODULE_PRODUCT_LATTICE_SEPARATED THEN
  MAP_EVERY EXISTS_TAC
   [`G:Z group`; `p:num`; `d:num`; `j:A->bool`;
    `lat:(num->A)->num->num->Z`] THEN
  mg_line_cong_uses ["jid"; "cpl"; "pj"; "sat"] REWRITE_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN
    mg_line_cong_uses ["um"; "wm"] REWRITE_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `n:num`] THEN DISCH_TAC THEN
  USE_THEN "homs" (MP_TAC o SPECL [`i:num`; `n:num`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:num->A`; `w:num->A`] o
    MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["um"; "wm"] REWRITE_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "uw" (MP_TAC o SPECL [`i:num`; `n:num`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC GROUP_DIV_REFL THEN
  USE_THEN "lev" (MP_TAC o SPECL [`w:num->A`; `i:num`; `n:num`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

let TATE_MODULE_PRODUCT_LATTICE_COMPONENT_POW = prove
 (`!(G:Z group) p d (L:X group) (lat:X->num->num->Z).
        abelian_group G /\
        group_homomorphism
         (L,product_group {i:num | i < d} (\i. tate_module G p)) lat
        ==> !x i n m. x IN group_carrier L /\ i < d
                      ==> group_pow G (lat x i (n + m)) (p EXP m) =
                          lat x i n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TATE_MODULE_COMPONENT_POW THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:X` o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  ASM_REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The toric vectors of a saturated lattice.                                 *)
(* ------------------------------------------------------------------------- *)

let SATURATED_LATTICE_TORIC_VECTORS = prove
 (`!(G:Z group) p q d (r:A ring) j (rc:H->A^N^N)
    (lat:(num->A)->num->num->Z) (act:H->Z->Z) (uq:Z->Z)
    (toric:num->Z->bool) (fin:num->Z->bool) (ig:H->bool) (fg:H->bool) aq.
        abelian_group G /\
        ring_ideal r j /\ adically_complete r j /\ ring_of_num r p IN j /\
        aq IN ring_carrier r /\
        group_homomorphism
         (FST(free_module r {i:num | i < dimindex(:N)}),
          product_group {i:num | i < d} (\i. tate_module G p)) lat /\
        (!x n. x IN group_carrier
                     (FST(free_module r {i:num | i < dimindex(:N)}))
               ==> ((!i. i < d ==> lat x i n = group_id G) <=>
                    ?y. y IN group_carrier
                              (FST(free_module r
                                     {i:num | i < dimindex(:N)})) /\
                        x = SND(free_module r {i:num | i < dimindex(:N)})
                              (ring_of_num r (p EXP n)) y)) /\
        (!s x i n.
            (s IN ig \/ s IN fg) /\
            x IN group_carrier
                  (FST(free_module r {i:num | i < dimindex(:N)})) /\
            i < d
            ==> lat (matrix_action r rc s x) i n = act s (lat x i n)) /\
        (!x i n.
            x IN group_carrier
                  (FST(free_module r {i:num | i < dimindex(:N)})) /\
            i < d
            ==> lat (SND(free_module r {i:num | i < dimindex(:N)}) aq x)
                    i n = uq (lat x i n)) /\
        (!n. toric n SUBSET fin n) /\
        (!n x s. x IN fin n /\ s IN ig ==> act s x = x) /\
        (!n s x. coprime(n,q) /\ s IN ig /\ x IN group_carrier G /\
                 group_pow G x n = group_id G
                 ==> group_mul G (act s x) (group_inv G x) IN toric n) /\
        (!n s x. s IN fg /\ x IN toric n
                 ==> act s x = group_pow G (uq x) q) /\
        (!n x. x IN toric n ==> uq (uq x) = x) /\
        (!n. coprime(p EXP n,q))
        ==> (!s x i n.
                s IN ig /\
                x IN group_carrier
                      (FST(free_module r {i:num | i < dimindex(:N)})) /\
                i < d
                ==> lat (group_div
                          (FST(free_module r {i:num | i < dimindex(:N)}))
                          (matrix_action r rc s x) x) i n IN
                    toric (p EXP n)) /\
            (!w. w IN group_carrier
                       (FST(free_module r {i:num | i < dimindex(:N)})) /\
                 (!i n. i < d ==> lat w i n IN toric (p EXP n))
                 ==> (!s. s IN ig ==> matrix_action r rc s w = w) /\
                     (!s. s IN fg
                          ==> matrix_action r rc s w =
                              SND(free_module r {i:num | i < dimindex(:N)})
                                 (ring_mul r aq (ring_of_num r q)) w) /\
                     SND(free_module r {i:num | i < dimindex(:N)})
                        (ring_mul r aq aq) w = w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["ab"; "jid"; "cpl"; "pj"; "aqc"; "lhom"; "sat"; "gal"; "uql"; "tf1";
    "tf2"; "tf3"; "tf5"; "tf6"; "cop"]) THEN
  MP_TAC(ISPECL
   [`G:Z group`; `p:num`; `d:num`;
    `FST(free_module (r:A ring) {i:num | i < dimindex(:N)})`;
    `lat:(num->A)->num->num->Z`] TATE_MODULE_PRODUCT_LATTICE_LEVELS) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["ab"; "lhom"] REWRITE_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lev") (LABEL_TAC "homs")) THEN
  SUBGOAL_THEN
   `module (r:A ring)
      (FST(free_module r {i:num | i < dimindex(:N)}),
       SND(free_module r {i:num | i < dimindex(:N)}))`
  (LABEL_TAC "fmod") THENL
   [REWRITE_TAC[PAIR; MODULE_FREE_MODULE]; ALL_TAC] THEN
  (* two vectors with the same points are equal *)
  SUBGOAL_THEN
   `!u w. u IN group_carrier
                (FST(free_module (r:A ring) {i:num | i < dimindex(:N)})) /\
          w IN group_carrier
                (FST(free_module r {i:num | i < dimindex(:N)})) /\
          (!i n. i < d
                 ==> (lat:(num->A)->num->num->Z) u i n = lat w i n)
          ==> u = w`
  (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TATE_MODULE_PRODUCT_LATTICE_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`G:Z group`; `p:num`; `d:num`; `r:A ring`; `j:A->bool`;
      `lat:(num->A)->num->num->Z`] THEN
    mg_line_cong_uses ["ab"; "jid"; "cpl"; "pj"; "lhom"; "sat"]
      REWRITE_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [(* a displacement is a toric vector *)
    MAP_EVERY X_GEN_TAC [`s:H`; `x:num->A`; `i:num`; `n:num`] THEN
    STRIP_TAC THEN
    USE_THEN "lev" (MP_TAC o SPECL [`x:num->A`; `i:num`; `n:num`]) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "homs" (MP_TAC o SPECL [`i:num`; `n:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`matrix_action (r:A ring) (rc:H->A^N^N) s x`; `x:num->A`] o
      MATCH_MP GROUP_HOMOMORPHISM_DIV) THEN
    REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE] THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "gal" (MP_TAC o SPECL
     [`s:H`; `x:num->A`; `i:num`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[group_div] THEN USE_THEN "tf3" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:num->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wm") (LABEL_TAC "wt")) THEN
  SUBGOAL_THEN
   `SND(free_module (r:A ring) {i:num | i < dimindex(:N)}) aq w IN
    group_carrier(FST(free_module r {i:num | i < dimindex(:N)}))`
  (LABEL_TAC "awm") THENL
   [USE_THEN "fmod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    mg_line_cong_uses ["aqc"; "wm"] REWRITE_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* inertia fixes a toric vector *)
    X_GEN_TAC `s:H` THEN DISCH_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN
    REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE] THEN
    USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `n:num`] THEN DISCH_TAC THEN
    USE_THEN "gal" (MP_TAC o SPECL
     [`s:H`; `w:num->A`; `i:num`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "tf2" MATCH_MP_TAC THEN EXISTS_TAC `p EXP n` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "tf1" (MP_TAC o SPEC `p EXP n`) THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "wt" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    (* a matrix of fg multiplies a toric vector by aq q *)
    X_GEN_TAC `s:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `SND(free_module (r:A ring) {i:num | i < dimindex(:N)})
         (ring_mul r aq (ring_of_num r q)) w =
      group_pow (FST(free_module r {i:num | i < dimindex(:N)}))
        (SND(free_module r {i:num | i < dimindex(:N)}) aq w) q`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `aq:A`; `ring_of_num (r:A ring) q`]
        RING_MUL_SYM) THEN
      ANTS_TAC THENL
       [USE_THEN "aqc" (fun th -> REWRITE_TAC[th; RING_OF_NUM]);
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "fmod" (fun th ->
        USE_THEN "aqc" (fun t1 -> USE_THEN "wm" (fun t2 ->
          USE_THEN "awm" (fun t3 ->
            SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th;
                     MATCH_MP MODULE_OF_NUM_SMUL th; t1; t2; t3;
                     RING_OF_NUM]))));
      ALL_TAC] THEN
    USE_THEN "eq" MATCH_MP_TAC THEN
    REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN USE_THEN "awm" ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `n:num`] THEN DISCH_TAC THEN
    USE_THEN "gal" (MP_TAC o SPECL
     [`s:H`; `w:num->A`; `i:num`; `n:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "homs" (MP_TAC o SPECL [`i:num`; `n:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`SND(free_module (r:A ring) {i:num | i < dimindex(:N)}) aq w`;
      `q:num`] o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL [USE_THEN "awm" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "uql" (MP_TAC o SPECL [`w:num->A`; `i:num`; `n:num`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "tf5" MATCH_MP_TAC THEN EXISTS_TAC `p EXP n` THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "wt" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    (* aq aq is the identity on a toric vector *)
    USE_THEN "fmod" (fun th ->
      USE_THEN "aqc" (fun t1 -> USE_THEN "wm" (fun t2 ->
        SIMP_TAC[MATCH_MP MODULE_MUL_SMUL th; t1; t2]))) THEN
    USE_THEN "eq" MATCH_MP_TAC THEN
    USE_THEN "wm" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [USE_THEN "fmod" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
      mg_line_cong_uses ["aqc"; "awm"] REWRITE_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `n:num`] THEN DISCH_TAC THEN
    USE_THEN "uql" (MP_TAC o SPECL
     [`SND(free_module (r:A ring) {i:num | i < dimindex(:N)}) aq w`;
      `i:num`; `n:num`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "uql" (MP_TAC o SPECL [`w:num->A`; `i:num`; `n:num`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "tf6" MATCH_MP_TAC THEN EXISTS_TAC `p EXP n` THEN
    USE_THEN "wt" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Column vectors of a displacement and of a scalar multiple; a matrix that  *)
(* is a scalar on every vector.                                              *)
(* ------------------------------------------------------------------------- *)

let SHIFT_VECTOR_DISPLACEMENT = prove
 (`!(r:A ring) (rc:H->A^N^N) s (x:num->A).
        (shift_vector
          (group_div (FST(free_module r {i:num | i < dimindex(:N)}))
                     (matrix_action r rc s x) x):A^N) =
        lambda i. ring_sub r
                    ((ring_matrix_vector_mul r (rc s) (shift_vector x))$i)
                    ((shift_vector x:A^N)$i)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; SHIFT_VECTOR_FREE_MODULE_DIV_COMPONENT;
           SHIFT_VECTOR_MATRIX_ACTION]);;

let SHIFT_VECTOR_FREE_MODULE_SMUL = prove
 (`!(r:A ring) c (x:num->A).
        (shift_vector
          (SND(free_module r {i:num | i < dimindex(:N)}) c x):A^N) =
        lambda i. ring_mul r c ((shift_vector x:A^N)$i)`,
  SIMP_TAC[CART_EQ; LAMBDA_BETA; SHIFT_VECTOR_FREE_MODULE_SMUL_COMPONENT]);;

let RING_MATRIX_DET_SCALAR_ALL_2 = prove
 (`!(r:A ring) (m:A^2^2) e.
        ring_matrix r m /\ e IN ring_carrier r /\
        (!x. ring_vector r x
             ==> ring_matrix_vector_mul r m x =
                 lambda i. ring_mul r e (x$i))
        ==> ring_matrix_det r m = ring_mul r e e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`;
                 `(lambda i. if i = 1 then ring_1 r else ring_0 r):A^2`;
                 `(lambda i. if i = 1 then ring_0 r else ring_1 r):A^2`]
    RING_MATRIX_VECTOR_MUL_DET_2) THEN
  SUBGOAL_THEN
   `ring_vector r ((lambda i. if i = 1 then ring_1 r else ring_0 r):A^2) /\
    ring_vector r ((lambda i. if i = 1 then ring_0 r else ring_1 r):A^2)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_RID; RING_MUL_LZERO; RING_MUL_RZERO;
               RING_0; RING_1; RING_SUB_RZERO; RING_MATRIX_DET; RING_MUL] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A homomorphism on a stable subgroup that commutes with the generators at  *)
(* a set of primes commutes with the polynomials in these generators.        *)
(* ------------------------------------------------------------------------- *)

let HECKE_ALG_SMUL_COMM_ON_SUBGROUP_OF_FORALL_GEN = prove
 (`!G (e:((num->num)->int)->B->B) G' (e':((num->num)->int)->C->C)
    (s:num->bool) dom sp.
    module hecke_alg (G:B group,e) /\ module hecke_alg (G':C group,e') /\
    s SUBSET {l | prime l} /\ dom subgroup_of G /\
    (!t x. t IN ring_carrier hecke_alg /\ x IN dom ==> e t x IN dom) /\
    group_homomorphism (subgroup_generated G dom,G') sp /\
    (!l x. l IN s /\ x IN dom
           ==> sp (e (hecke_gen l) x) = e' (hecke_gen l) (sp x))
    ==> !t x. t IN ring_carrier(poly_ring integer_ring s) /\ x IN dom
              ==> sp (e t x) = e' t (sp x)`,
  let pc = REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{l:num | prime l}`]
             RING_HOMOMORPHISM_POLY_CONST))
  and m1 = ASSUME `module hecke_alg (G:B group,e:((num->num)->int)->B->B)`
  and m2 = ASSUME `module hecke_alg (G':C group,e':((num->num)->int)->C->C)`
  and ops = prove
   (`ring_add (poly_ring integer_ring (s:num->bool)) = ring_add hecke_alg /\
     ring_mul (poly_ring integer_ring s) = ring_mul hecke_alg`,
    REWRITE_TAC[hecke_alg; POLY_RING]) in
  let mr r = [MATCH_MP r m1; MATCH_MP r m2] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN
   `(!a:B. a IN dom
           ==> a IN group_carrier G /\ (sp:B->C) a IN group_carrier G') /\
    (!a b. a IN dom /\ b IN dom
           ==> sp (group_mul G a b) = group_mul G' (sp a) (sp b)) /\
    (!a n. a IN dom ==> sp (group_zpow G a n) = group_zpow G' (sp a) n)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED;
                    GROUP_ZPOW_SUBGROUP_GENERATED; SUBSET;
                    FORALL_IN_IMAGE] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier(poly_ring integer_ring (s:num->bool))
        ==> t IN ring_carrier hecke_alg /\
            !z:B. z IN dom ==> (sp:B->C) (e t z) = e' t (sp z)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC POLY_RING_INDUCT THEN
  REWRITE_TAC[ops] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN DISCH_TAC THEN
    ASM_SIMP_TAC([pc; RING_OF_INT] @ mr MODULE_OF_INT_SMUL);
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[hecke_alg; POLY_VAR] THEN DISJ2_TAC THEN
      UNDISCH_TAC `(s:num->bool) SUBSET {l | prime l}` THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `z:B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `z:B`]) THEN
      ASM_REWRITE_TAC[hecke_gen]];
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC([RING_ADD] @ mr MODULE_ADD_SMUL);
    MAP_EVERY X_GEN_TAC [`u:(num->num)->int`; `v:(num->num)->int`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC([RING_MUL] @ mr MODULE_MUL_SMUL)]);;

(* ------------------------------------------------------------------------- *)
(* The line of the displacements.                                            *)
(* ------------------------------------------------------------------------- *)

let SATURATED_LATTICE_TORIC_LINE = prove
 (`!(r:A ring) j (rc:H->A^2^2) (tv:(num->A)->bool) (dg:H->bool)
    (ig:H->bool) (fg:H->bool) (a:int) q.
        DVR r /\ maximal_ideal r j /\ ring_char r = 0 /\ 2 <= q /\
        (a = &0 \/ a = &1 \/ a = -- &1) /\
        (!s. s IN dg \/ s IN ig \/ s IN fg ==> ring_matrix r (rc s)) /\
        (!d s. d IN dg /\ s IN ig
               ==> ?s'. s' IN ig /\
                        ring_matrix_mul r (rc d) (rc s) =
                        ring_matrix_mul r (rc s') (rc d)) /\
        (?s. s IN fg) /\
        (!s. s IN fg ==> ring_matrix_det r (rc s) = ring_of_num r q) /\
        (!s x. s IN ig /\
               x IN group_carrier
                     (FST(free_module r {i:num | i < dimindex(:2)}))
               ==> tv (group_div
                         (FST(free_module r {i:num | i < dimindex(:2)}))
                         (matrix_action r rc s x) x)) /\
        (!w. w IN group_carrier
                   (FST(free_module r {i:num | i < dimindex(:2)})) /\
             tv w
             ==> (!s. s IN ig ==> matrix_action r rc s w = w) /\
                 (!s. s IN fg
                      ==> matrix_action r rc s w =
                          SND(free_module r {i:num | i < dimindex(:2)})
                             (ring_mul r (ring_of_int r a) (ring_of_num r q))
                             w) /\
                 SND(free_module r {i:num | i < dimindex(:2)})
                    (ring_mul r (ring_of_int r a) (ring_of_int r a)) w = w) /\
        (?s x. s IN ig /\ ring_vector r x /\
               ~(ring_matrix_vector_mul r (rc s) x = x))
        ==> ?(P:A^2^2) ep.
              ((a = &1 /\ ep = ring_1 r) \/
               (a = -- &1 /\ ep = ring_neg r (ring_1 r))) /\
              ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
              (!s. s IN dg
                   ==> ring_matrix_vector_mul r (rc s) (lambda i. P$i$1) IN
                       ring_vector_line r (lambda i. P$i$1)) /\
              (!s. s IN ig
                   ==> ring_matrix_vector_mul r (rc s) (lambda i. P$i$1) =
                       (lambda i. P$i$1)) /\
              (!s x. s IN ig /\ ring_vector r x
                     ==> ((lambda i. ring_sub r
                             ((ring_matrix_vector_mul r (rc s) x)$i)
                             (x$i)):A^2) IN
                         ring_vector_line r (lambda i. P$i$1)) /\
              (!s. s IN fg
                   ==> ring_matrix_vector_mul r (rc s) (lambda i. P$i$1) =
                       (lambda i. ring_mul r
                                   (ring_mul r ep (ring_of_num r q))
                                   (P$i$1))) /\
              (!s x. s IN fg /\ ring_vector r x
                     ==> ((lambda i. ring_sub r
                             ((ring_matrix_vector_mul r (rc s) x)$i)
                             (ring_mul r ep (x$i))):A^2) IN
                         ring_vector_line r (lambda i. P$i$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["dvr"; "max"; "ch0"; "q2"; "ac"; "mat"; "cj"; "fgne"; "fdet"; "tv0";
    "tvw"; "ram"]) THEN
  USE_THEN "dvr" (LABEL_TAC "dom" o MATCH_MP PID_IMP_INTEGRAL_DOMAIN o
    CONJUNCT1 o GEN_REWRITE_RULE I [DVR]) THEN
  (* a displacement is a vector *)
  SUBGOAL_THEN
   `!s (x:A^2).
        ring_vector r x
        ==> ring_vector r
             ((lambda i. ring_sub r
                 ((ring_matrix_vector_mul r ((rc:H->A^2^2) s) x)$i)
                 (x$i)):A^2)`
  (LABEL_TAC "dv") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ring_vector] THEN
    SIMP_TAC[LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RING_SUB THEN
    MP_TAC(ISPECL [`r:A ring`; `(rc:H->A^2^2) s`; `x:A^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    UNDISCH_TAC `ring_vector r (x:A^2)` THEN REWRITE_TAC[ring_vector] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the three equations for a displacement *)
  SUBGOAL_THEN
   `!s (x:A^2).
        s IN ig /\ ring_vector r x
        ==> (!s'. s' IN ig
                  ==> ring_matrix_vector_mul r ((rc:H->A^2^2) s')
                        (lambda i. ring_sub r
                           ((ring_matrix_vector_mul r (rc s) x)$i) (x$i)) =
                      (lambda i. ring_sub r
                           ((ring_matrix_vector_mul r (rc s) x)$i) (x$i))) /\
            (!s'. s' IN fg
                  ==> ring_matrix_vector_mul r (rc s')
                        (lambda i. ring_sub r
                           ((ring_matrix_vector_mul r (rc s) x)$i) (x$i)) =
                      (lambda i. ring_mul r
                         (ring_mul r (ring_of_int r a) (ring_of_num r q))
                         (((lambda i. ring_sub r
                             ((ring_matrix_vector_mul r (rc s) x)$i)
                             (x$i)):A^2)$i))) /\
            (lambda i. ring_mul r
                         (ring_mul r (ring_of_int r a) (ring_of_int r a))
                         (((lambda i. ring_sub r
                             ((ring_matrix_vector_mul r (rc s) x)$i)
                             (x$i)):A^2)$i)):A^2 =
            (lambda i. ring_sub r
               ((ring_matrix_vector_mul r (rc s) x)$i) (x$i))`
  (LABEL_TAC "kf") THENL
   [MAP_EVERY X_GEN_TAC [`s:H`; `x:A^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`r:A ring`; `rc:H->A^2^2`; `s:H`; `unshift_vector (x:A^2)`]
     SHIFT_VECTOR_DISPLACEMENT) THEN
    REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    ABBREV_TAC
     `w = group_div (FST(free_module (r:A ring) {i:num | i < dimindex(:2)}))
            (matrix_action r (rc:H->A^2^2) s (unshift_vector (x:A^2)))
            (unshift_vector x)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN
     `(w:num->A) IN group_carrier
                     (FST(free_module r {i:num | i < dimindex(:2)})) /\
      (tv:(num->A)->bool) w`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_DIV THEN
        REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE] THEN
        MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "tv0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
        FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "tvw" (MP_TAC o SPEC `w:num->A`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "w1")
     (CONJUNCTS_THEN2 (LABEL_TAC "w2") (LABEL_TAC "w3"))) THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s':H` THEN DISCH_TAC THEN
      USE_THEN "w1" (MP_TAC o SPEC `s':H`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^2`) THEN
      REWRITE_TAC[SHIFT_VECTOR_MATRIX_ACTION];
      X_GEN_TAC `s':H` THEN DISCH_TAC THEN
      USE_THEN "w2" (MP_TAC o SPEC `s':H`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^2`) THEN
      REWRITE_TAC[SHIFT_VECTOR_MATRIX_ACTION;
                  SHIFT_VECTOR_FREE_MODULE_SMUL];
      USE_THEN "w3" (MP_TAC o AP_TERM `shift_vector:(num->A)->A^2`) THEN
      REWRITE_TAC[SHIFT_VECTOR_FREE_MODULE_SMUL]];
    ALL_TAC] THEN
  (* a displacement other than 0 *)
  USE_THEN "ram" (X_CHOOSE_THEN `s0:H` (X_CHOOSE_THEN `x0:A^2`
   (mg_line_cong_labels ["s0i"; "x0v"; "x0n"]))) THEN
  SUBGOAL_THEN
   `~((lambda i. ring_sub r
         ((ring_matrix_vector_mul r ((rc:H->A^2^2) s0) x0)$i)
         (x0$i)):A^2 = lambda i. ring_0 r)`
  (LABEL_TAC "y0z") THENL
   [USE_THEN "x0n" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN DISCH_TAC THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
    MP_TAC(ISPECL [`r:A ring`; `(rc:H->A^2^2) s0`; `x0:A^2`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    USE_THEN "x0v" MP_TAC THEN REWRITE_TAC[ring_vector] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "dv" (fun th -> USE_THEN "x0v" (fun t ->
    LABEL_TAC "y0v" (SPEC `s0:H` (MATCH_MP th t)))) THEN
  USE_THEN "kf" (MP_TAC o SPECL [`s0:H`; `x0:A^2`]) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "k3" o CONJUNCT2 o CONJUNCT2) THEN
  (* a a = 1 in r, so a is 1 or -1 *)
  SUBGOAL_THEN
   `ring_mul r (ring_of_int r a) (ring_of_int r a):A = ring_1 r`
  (LABEL_TAC "aq2") THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `ring_mul r (ring_of_int r a) (ring_of_int r a):A`;
      `ring_1 (r:A ring)`;
      `(lambda i. ring_sub r
          ((ring_matrix_vector_mul r ((rc:H->A^2^2) s0) x0)$i)
          (x0$i)):A^2`] RING_VECTOR_LMUL_CANCEL) THEN
    ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
    USE_THEN "dom" (fun t1 -> USE_THEN "y0v" (fun t2 -> USE_THEN "y0z"
     (fun t3 -> REWRITE_TAC[t1; t2; t3]))) THEN
    SIMP_TAC[RING_MUL; RING_OF_INT; RING_1] THEN
    USE_THEN "k3" SUBST1_TAC THEN
    USE_THEN "y0v" MP_TAC THEN REWRITE_TAC[ring_vector] THEN DISCH_TAC THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_LID THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_SIMP_TAC[LAMBDA_BETA];
    ALL_TAC] THEN
  SUBGOAL_THEN `a:int = &1 \/ a = -- &1` (LABEL_TAC "a1") THENL
   [REMOVE_THEN "ac" MP_TAC THEN ASM_CASES_TAC `a:int = &0` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "aq2" MP_TAC THEN ASM_REWRITE_TAC[RING_OF_INT_0] THEN
    SIMP_TAC[RING_MUL_LZERO; RING_0] THEN DISCH_THEN(MP_TAC o SYM) THEN
    USE_THEN "dom" (fun th ->
      REWRITE_TAC[MATCH_MP INTEGRAL_DOMAIN_NONTRIVIAL th]);
    ALL_TAC] THEN
  (* e = a q is neither 0 nor a, and e a = q *)
  SUBGOAL_THEN
   `~(ring_mul r (ring_of_int r a) (ring_of_num r q):A = ring_0 r) /\
    ~(ring_mul r (ring_of_int r a) (ring_of_num r q) = ring_of_int r a) /\
    ring_mul r (ring_mul r (ring_of_int r a) (ring_of_num r q))
               (ring_of_int r a) = ring_of_num r q`
  (mg_line_cong_labels ["e0"; "e1"; "e2"]) THENL
   [REWRITE_TAC[GSYM RING_OF_INT_OF_NUM; GSYM RING_OF_INT_MUL;
                RING_OF_INT_EQ_0; RING_OF_INT_EQ] THEN
    USE_THEN "ch0" (fun th ->
      REWRITE_TAC[th; INT_DIVIDES_ZERO; INT_CONG_MOD_0]) THEN
    USE_THEN "q2" MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    USE_THEN "a1" (DISJ_CASES_THEN SUBST1_TAC) THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  (* the line *)
  MP_TAC(ISPECL
   [`r:A ring`; `j:A->bool`;
    `{(lambda i. ring_sub r
         ((ring_matrix_vector_mul r ((rc:H->A^2^2) s) x)$i) (x$i)):A^2 |
      s,x | s IN ig /\ ring_vector r x}`;
    `rc:H->A^2^2`; `dg:H->bool`; `ig:H->bool`; `fg:H->bool`;
    `ring_mul r (ring_of_int r a) (ring_of_num r q):A`;
    `ring_of_int (r:A ring) a`]
   RING_VECTOR_LINE_OF_EIGEN_EQUATIONS_2) THEN
  ANTS_TAC THENL
   [mg_line_cong_uses ["dvr"; "max"; "mat"; "fgne"; "e0"; "e1"]
      REWRITE_TAC THEN
    SIMP_TAC[RING_MUL; RING_OF_INT; RING_OF_NUM] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_GSPEC] THEN REPEAT STRIP_TAC THEN
      USE_THEN "dv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC
       `(lambda i. ring_sub r
           ((ring_matrix_vector_mul r ((rc:H->A^2^2) s0) x0)$i)
           (x0$i)):A^2` THEN
      USE_THEN "y0z" (fun th -> REWRITE_TAC[th; IN_ELIM_THM]) THEN
      MAP_EVERY EXISTS_TAC [`s0:H`; `x0:A^2`] THEN
      mg_line_cong_uses ["s0i"; "x0v"] REWRITE_TAC;
      MP_TAC(ISPECL [`r:A ring`; `rc:H->A^2^2`; `ig:H->bool`; `dg:H->bool`]
        RING_VECTOR_DISPLACEMENTS_CONJUGATE_STABLE) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [GEN_TAC THEN DISCH_THEN DISJ_CASES_TAC THEN
          USE_THEN "mat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          USE_THEN "cj" ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      MAP_EVERY X_GEN_TAC [`t:H`; `y:A^2`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:H` (X_CHOOSE_THEN `x:A^2`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
      USE_THEN "kf" (MP_TAC o SPECL [`u:H`; `x:A^2`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `t:H` THEN DISCH_TAC THEN USE_THEN "e2" SUBST1_TAC THEN
      USE_THEN "fdet" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`t:H`; `y:A^2`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:H` (X_CHOOSE_THEN `x:A^2`
         (CONJUNCTS_THEN2 STRIP_ASSUME_TAC SUBST1_TAC)))) THEN
      USE_THEN "kf" (MP_TAC o SPECL [`u:H`; `x:A^2`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A^2^2`
   (mg_line_cong_labels ["pm"; "pu"; "c1"; "c2"; "c3"; "c4"; "c5"])) THEN
  MAP_EVERY EXISTS_TAC [`P:A^2^2`; `ring_of_int (r:A ring) a`] THEN
  mg_line_cong_uses ["pm"; "pu"; "c2"; "c3"; "c4"; "c5"] REWRITE_TAC THEN
  CONJ_TAC THENL
   [USE_THEN "a1" (DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[RING_OF_INT_NEG; RING_OF_INT_1] THEN
    CONV_TAC INT_REDUCE_CONV;
    MAP_EVERY X_GEN_TAC [`t:H`; `x:A^2`] THEN STRIP_TAC THEN
    USE_THEN "c1" MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`t:H`; `x:A^2`] THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_g5_lattice_saved_interface;;
type_invention_error := mg_g5_lattice_saved_tie;;
