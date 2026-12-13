(* ========================================================================= *)
(* The Galois representation on a lattice of the eigenplane of J_1(M) over a *)
(* discrete valuation ring, with a vector fixed by the inertia group at q.   *)
(*                                                                           *)
(* Let hk be the rational Hecke algebra of J_1(M) at p acting on the         *)
(* rational Tate module V, a free module of rank two with a basis b0, b1,    *)
(* and let lam be a ring homomorphism of hk into the field of fractions fK   *)
(* of a discrete valuation ring ro of characteristic zero that extends the   *)
(* p-adic integers. The coordinates in the basis, pushed forward by lam,     *)
(* map V to fK^2; the image of the Tate module T spans a lattice over ro     *)
(* that is free of rank two (ro is a principal ideal domain, T is finitely   *)
(* generated over the p-adic integers and contains multiples of b0 and b1).  *)
(* In a basis of the lattice the Galois group acts by matrices over ro: a    *)
(* continuous homomorphism r into GL_2(ro), unramified outside M p, with     *)
(* determinant l / <l> at a Frobenius element at l (the determinant of the   *)
(* rank two family) and, where lam(T_l) lies in ro, with characteristic      *)
(* polynomial X^2 - (T_l / <l>) X + l / <l> (the quadratic relation of the   *)
(* Frobenius element on T and Cayley-Hamilton). The vector of the rational   *)
(* Tate module that is fixed by the inertia group at q, lies in the          *)
(* norm-free part and outside (kernel of lam) V gives, after a               *)
(* multiplication by a power of p, a nonzero vector x of ro^2 fixed by the   *)
(* inertia group with lam(T_q) (r(Frob) x) = q x.                            *)
(*                                                                           *)
(* This is the third of three files (FLT/mg_jone_fixed_half.ml and           *)
(* FLT/mg_jone_fixed_count.ml are the first two; the theorem                 *)
(* JONE_FIXED_VECTOR of the second gives the fixed vector). The theorems of  *)
(* the second part rest on three theorems of other files:                    *)
(* RATIONAL_RANK_TWO_NEBENTYPUS_NONTRIVIAL (where J_1(M) is not the trivial  *)
(* group, the rational Tate module of J_1(M) is free of rank two over its    *)
(* Hecke algebra, with the determinants at the Frobenius elements; the       *)
(* homomorphism lam into a field shows that J_1(M) is not trivial),          *)
(* FROBENIUS_QUADRATIC_TATE_MODULE_JONE (the quadratic relation              *)
(* <l> F^2 - T_l F + l = 0 of a Frobenius element F at a prime l not         *)
(* dividing M p on the Tate module) and                                      *)
(* REP_TATE_MODULE_JONE_EQ_SELF_OF_MEM_INERTIA_SUBGROUP (the inertia groups  *)
(* at such l fix the Tate module).                                           *)
(*                                                                           *)
(* The first part holds general lemmas: the characteristic polynomial of a 2 *)
(* x 2 matrix from its trace and determinant, coordinates in a basis of two  *)
(* elements, lattices of rank two in the plane over the field of fractions   *)
(* of a principal ideal domain, and the representation of a group of module  *)
(* automorphisms that preserve a lattice. Five more general lemmas stand in  *)
(* the second part beside their uses (two on semilinear functions, three on  *)
(* 2 x 2 matrices); their comments say so.                                   *)
(*                                                                           *)
(* Loading. type_invention_error is switched off before the needs lines and  *)
(* put back after them. For its own text the file calls prioritize_int,      *)
(* _real, _complex, _num (num on top) with type_invention_error on, and      *)
(* restores the interface and the flag at the end.                           *)
(* ========================================================================= *)

let mg_jone_fixed_point_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_jone_fixed_count.ml";;
type_invention_error := false;;
needs "FLT/mg_det_inertia_tate.ml";;
type_invention_error := false;;
needs "FLT/mg_red_tate.ml";;
type_invention_error := false;;
needs "FLT/mg_red_frobquadend.ml";;
type_invention_error := false;;
needs "FLT/mg_top_ranktwo.ml";;
type_invention_error := mg_jone_fixed_point_saved_tie;;

let mg_jone_fixed_point_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ========================================================================= *)
(* PART 1. General lemmas. RING_MATRIX_2_IN_CARRIER is the same statement as *)
(* RING_MATRIX_IN_CARRIER_2 of FLT/cbd_rs_unfold.ml, a file that this        *)
(* one does not need.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The characteristic polynomial of a 2 x 2 matrix is X^2 - tr X + det.      *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_CHARPOLY_TRACE_DET_2 = prove
 (`!(r:A ring) (m:A^2^2).
        ring_matrix r m
        ==> ring_matrix_charpoly r m =
            poly_add r
             (poly_sub r (poly_pow r (poly_var r one) 2)
               (poly_mul r (poly_const r (ring_matrix_trace r m))
                           (poly_var r one)))
             (poly_const r (ring_matrix_det r m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `m:A^2^2`] RING_MATRIX_CHARPOLY_COEFF_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_trace r (m:A^2^2) IN ring_carrier r /\
    ring_matrix_det r m IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM FUN_EQ_COEFF] THEN X_GEN_TAC `i:num` THEN
  ASM_SIMP_TAC[COEFF_POLY_ADD; COEFF_POLY_SUB; COEFF_POLY_LMUL;
               COEFF_POLY_VARPOW; COEFF_POLY_VAR; COEFF_POLY_CONST;
               RING_POWERSERIES_VAR] THEN
  ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0; RING_ADD_LZERO];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_SUB_LZERO; RING_ADD_RZERO; RING_NEG];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 2` THENL
   [ASM_REWRITE_TAC[ARITH_EQ] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_RZERO; RING_ADD_RZERO; RING_1];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ANTS_TAC THENL
   [UNDISCH_TAC `~(i = 0)` THEN UNDISCH_TAC `~(i = 1)` THEN
    UNDISCH_TAC `~(i = 2)` THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_SUB_REFL; RING_0; RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* A step of arithmetic in the ring r in a proof with many assumptions: the  *)
(* goal, built from equations between elements of r by the connectives,      *)
(* follows from the axioms of rings (JFP_RING_TAC) or of integral domains    *)
(* (JFP_DOMAIN_TAC, which looks for "integral_domain r" among the            *)
(* assumptions). The atoms of the goal (its maximal subterms that are not    *)
(* sums, differences, products, negatives, 0 or 1 of r) are replaced by      *)
(* variables for the decision procedure; their memberships in the carrier    *)
(* are then proved by rewriting with the assumptions and ths, or else by     *)
(* simplification with them.                                                 *)
(* ------------------------------------------------------------------------- *)

let JFP_RING_ATOMS =
  let rec tatoms tm acc =
    match tm with
      Comb(Comb(Comb(Const("ring_add",_),_),s),t) -> tatoms s (tatoms t acc)
    | Comb(Comb(Comb(Const("ring_sub",_),_),s),t) -> tatoms s (tatoms t acc)
    | Comb(Comb(Comb(Const("ring_mul",_),_),s),t) -> tatoms s (tatoms t acc)
    | Comb(Comb(Const("ring_neg",_),_),s) -> tatoms s acc
    | Comb(Const("ring_0",_),_) -> acc
    | Comb(Const("ring_1",_),_) -> acc
    | _ -> if is_var tm || mem tm acc then acc else tm::acc in
  let rec fatoms ty tm acc =
    match tm with
      Comb(Const("~",_),p) -> fatoms ty p acc
    | Comb(Comb(Const("/\\",_),p),q) -> fatoms ty p (fatoms ty q acc)
    | Comb(Comb(Const("\\/",_),p),q) -> fatoms ty p (fatoms ty q acc)
    | Comb(Comb(Const("==>",_),p),q) -> fatoms ty p (fatoms ty q acc)
    | Comb(Comb(Const("=",_),s),t) ->
        if type_of s = bool_ty then fatoms ty s (fatoms ty t acc)
        else if type_of s = ty then tatoms s (tatoms t acc)
        else acc
    | _ -> acc in
  fatoms;;

let JFP_ARITH_TAC rule (r:term) ths =
  fun (asl,w) ->
    let ty = hd(snd(dest_type(type_of r))) in
    let ats = JFP_RING_ATOMS ty w [] in
    let olds = if is_var r then ats else r::ats in
    let news = map (fun t -> genvar(type_of t)) olds in
    let th = INST (zip olds news) (rule (subst (zip news olds) w)) in
    (MATCH_ACCEPT_TAC th ORELSE
     (MATCH_MP_TAC th THEN
      ((ASM_REWRITE_TAC ths THEN NO_TAC) ORELSE
       (ASM_SIMP_TAC ths THEN NO_TAC)))) (asl,w);;

let JFP_RING_TAC = JFP_ARITH_TAC RING_RULE;;

let JFP_DOMAIN_TAC = JFP_ARITH_TAC INTEGRAL_DOMAIN_RULE;;

(* ------------------------------------------------------------------------- *)
(* Coordinates in a basis of two elements: the two coordinate functions with *)
(* values in the ring, additive and linear.                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_PAIR_ADD = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 x0 x1 z0 z1.
        module r (G,ac) /\
        b0 IN group_carrier G /\ b1 IN group_carrier G /\
        x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
        z0 IN ring_carrier r /\ z1 IN ring_carrier r
        ==> group_mul G (group_mul G (ac x0 b0) (ac x1 b1))
                        (group_mul G (ac z0 b0) (ac z1 b1)) =
            group_mul G (ac (ring_add r x0 z0) b0)
                        (ac (ring_add r x1 z1) b1)`,
  REPEAT STRIP_TAC THEN MODULE_NORM_TAC[]);;

let MODULE_PAIR_SMUL = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 s x0 x1.
        module r (G,ac) /\
        b0 IN group_carrier G /\ b1 IN group_carrier G /\
        s IN ring_carrier r /\
        x0 IN ring_carrier r /\ x1 IN ring_carrier r
        ==> ac s (group_mul G (ac x0 b0) (ac x1 b1)) =
            group_mul G (ac (ring_mul r s x0) b0)
                        (ac (ring_mul r s x1) b1)`,
  REPEAT STRIP_TAC THEN MODULE_NORM_TAC[]);;

let MODULE_BASIS_PAIR_COORDINATES = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1.
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1)
        ==> ?c0 c1.
              (!y. y IN group_carrier G
                   ==> c0 y IN ring_carrier r /\ c1 y IN ring_carrier r /\
                       group_mul G (ac (c0 y) b0) (ac (c1 y) b1) = y) /\
              (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r
                       ==> c0 (group_mul G (ac x0 b0) (ac x1 b1)) = x0 /\
                           c1 (group_mul G (ac x0 b0) (ac x1 b1)) = x1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")))) THEN
  SUBGOAL_THEN
   `?c0 c1. !y:B. y IN group_carrier G
                  ==> (c0:B->R) y IN ring_carrier r /\
                      c1 y IN ring_carrier r /\
                      group_mul G ((ac:R->B->B) (c0 y) b0) (ac (c1 y) b1) = y`
  (X_CHOOSE_THEN `c0:B->R` (X_CHOOSE_THEN `c1:B->R` (LABEL_TAC "co")))
  THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:R` (X_CHOOSE_THEN `x1:R`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`x0:R`; `x1:R`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`c0:B->R`; `c1:B->R`] THEN CONJ_TAC THENL
   [USE_THEN "co" ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x0:R`; `x1:R`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul G ((ac:R->B->B) x0 b0) (ac x1 b1) IN group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "co" (MP_TAC o SPEC
   `group_mul G ((ac:R->B->B) x0 b0) (ac x1 b1)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "un" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MODULE_BASIS_PAIR_COORDINATES_LINEAR = prove
 (`!r (G:B group) (ac:R->B->B) b0 b1 c0 c1.
        module r (G,ac) /\
        b0 IN group_carrier G /\ b1 IN group_carrier G /\
        (!y. y IN group_carrier G
             ==> c0 y IN ring_carrier r /\ c1 y IN ring_carrier r /\
                 group_mul G (ac (c0 y) b0) (ac (c1 y) b1) = y) /\
        (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r
                 ==> c0 (group_mul G (ac x0 b0) (ac x1 b1)) = x0 /\
                     c1 (group_mul G (ac x0 b0) (ac x1 b1)) = x1)
        ==> (!y z. y IN group_carrier G /\ z IN group_carrier G
                   ==> c0 (group_mul G y z) = ring_add r (c0 y) (c0 z) /\
                       c1 (group_mul G y z) = ring_add r (c1 y) (c1 z)) /\
            (!s y. s IN ring_carrier r /\ y IN group_carrier G
                   ==> c0 (ac s y) = ring_mul r s (c0 y) /\
                       c1 (ac s y) = ring_mul r s (c1 y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "co") (LABEL_TAC "ev"))))) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "co" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
      `(c0:B->R) y`; `(c1:B->R) y`; `(c0:B->R) z`; `(c1:B->R) z`]
     MODULE_PAIR_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th; RING_ADD]);
    MAP_EVERY X_GEN_TAC [`s:R`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
      `s:R`; `(c0:B->R) y`; `(c1:B->R) y`]
     MODULE_PAIR_SMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th; RING_MUL])]);;

(* ------------------------------------------------------------------------- *)
(* Lattices in the plane over the field of fractions fK of a principal ideal *)
(* domain ro (iota embeds ro in fK). A submodule over ro of fK with bounded  *)
(* denominators and a nonzero element is generated by one element: the       *)
(* numerators form an ideal.                                                 *)
(* ------------------------------------------------------------------------- *)

let PID_FRACTION_LATTICE_LINE = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) ys dl be.
        PID ro /\ field_of_fractions (ro,fK) iota /\
        ys SUBSET ring_carrier fK /\
        (!x y. x IN ys /\ y IN ys ==> ring_add fK x y IN ys) /\
        (!e x. e IN ring_carrier ro /\ x IN ys
               ==> ring_mul fK (iota e) x IN ys) /\
        dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
        (!x. x IN ys
             ==> ?x'. x' IN ring_carrier ro /\
                      ring_mul fK (iota dl) x = iota x') /\
        be IN ys /\ ~(be = ring_0 fK)
        ==> ?d. d IN ys /\ ~(d = ring_0 fK) /\
                !y. y IN ys
                    ==> ?t. t IN ring_carrier ro /\
                            y = ring_mul fK (iota t) d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bd")
         STRIP_ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:C. x IN ys ==> x IN ring_carrier fK` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `~((iota:D->C) dl = ring_0 fK)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:D ring`; `fK:C ring`; `iota:D->C`; `dl:D`]
      RING_MONOMORPHISM_EQ_0) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `jd = {z:D | z IN ring_carrier ro /\
                ?x:C. x IN ys /\ ring_mul fK (iota dl) x = iota z}` THEN
  SUBGOAL_THEN `ring_ideal ro (jd:D->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "jd" THEN REWRITE_TAC[RING_IDEAL; SUBSET; IN_ELIM_THM] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_0] THEN
      EXISTS_TAC `ring_mul fK ((iota:D->C) (ring_0 ro)) be` THEN
      CONJ_TAC THENL
       [USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_0];
        FIRST_ASSUM(fun th ->
          REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
        ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO; RING_0]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:D`; `b:D`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:C` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `v:C` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `ring_add fK (u:C) v` THEN
      CONJ_TAC THENL
       [USE_THEN "add" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th; RING_ADD_LDISTRIB]);
      MAP_EVERY X_GEN_TAC [`a:D`; `b:D`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `v:C` STRIP_ASSUME_TAC))) THEN
      ASM_SIMP_TAC[RING_MUL] THEN
      EXISTS_TAC `ring_mul fK ((iota:D->C) a) v` THEN CONJ_TAC THENL
       [USE_THEN "sm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      UNDISCH_TAC `ring_mul fK ((iota:D->C) dl) v = iota (b:D)` THEN
      JFP_RING_TAC `fK:C ring` []];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?d0:D. d0 IN ring_carrier ro /\ d0 IN jd /\
           !z. z IN jd ==> ?t. t IN ring_carrier ro /\ z = ring_mul ro d0 t`
  (X_CHOOSE_THEN `d0:D` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dv")))) THENL
   [UNDISCH_TAC `PID (ro:D ring)` THEN
    REWRITE_TAC[PID; principal_ideal] THEN
    DISCH_THEN(MP_TAC o SPEC `jd:D->bool` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `d0:D` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF] THEN
    ASM_SIMP_TAC[IN_IDEAL_GENERATED_SING_EQ; ring_divides] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "jd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `d:C` STRIP_ASSUME_TAC)) THEN
  USE_THEN "bd" (MP_TAC o SPEC `be:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `nb:D` STRIP_ASSUME_TAC) THEN
  USE_THEN "dv" (MP_TAC o SPEC `nb:D`) THEN ANTS_TAC THENL
   [EXPAND_TAC "jd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `be:C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cb:D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN
   `(iota:D->C) (ring_mul ro d0 cb) = ring_mul fK (iota d0) (iota cb)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:C = ring_0 fK)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(be:C = ring_0 fK)` THEN
    UNDISCH_TAC `~((iota:D->C) dl = ring_0 fK)` THEN
    UNDISCH_TAC `ring_mul fK ((iota:D->C) dl) d = iota (d0:D)` THEN
    UNDISCH_TAC
     `(iota:D->C) (ring_mul ro d0 cb) =
      ring_mul fK (iota d0) (iota cb)` THEN
    UNDISCH_TAC
     `ring_mul fK ((iota:D->C) dl) be = iota (ring_mul ro d0 (cb:D))` THEN
    JFP_DOMAIN_TAC `fK:C ring` [RING_MUL];
    ALL_TAC] THEN
  EXISTS_TAC `d:C` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:C` THEN DISCH_TAC THEN
  USE_THEN "bd" (MP_TAC o SPEC `y:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ny:D` STRIP_ASSUME_TAC) THEN
  USE_THEN "dv" (MP_TAC o SPEC `ny:D`) THEN ANTS_TAC THENL
   [EXPAND_TAC "jd" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `y:C` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:D`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  EXISTS_TAC `t:D` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(iota:D->C) (ring_mul ro d0 t) = ring_mul fK (iota d0) (iota t)`
  MP_TAC THENL
   [FIRST_ASSUM(fun th ->
      MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_mul fK ((iota:D->C) dl) y = iota (ring_mul ro d0 (t:D))` THEN
  UNDISCH_TAC `ring_mul fK ((iota:D->C) dl) d = iota (d0:D)` THEN
  UNDISCH_TAC `~((iota:D->C) dl = ring_0 fK)` THEN
  JFP_DOMAIN_TAC `fK:C ring` [RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* A submodule over ro of the plane fK^2 (a predicate on pairs, closed under *)
(* sums and multiples) with bounded denominators that contains nonzero       *)
(* multiples of the two axes has a basis (a,0), (c,d).                       *)
(* ------------------------------------------------------------------------- *)

let PID_FRACTION_LATTICE_PAIR = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) (L:C->C->bool) dl al be.
        PID ro /\ field_of_fractions (ro,fK) iota /\
        (!x y. L x y ==> x IN ring_carrier fK /\ y IN ring_carrier fK) /\
        (!x y x' y'. L x y /\ L x' y'
                     ==> L (ring_add fK x x') (ring_add fK y y')) /\
        (!e x y. e IN ring_carrier ro /\ L x y
                 ==> L (ring_mul fK (iota e) x) (ring_mul fK (iota e) y)) /\
        dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
        (!x y. L x y
               ==> ?x' y'. x' IN ring_carrier ro /\ y' IN ring_carrier ro /\
                           ring_mul fK (iota dl) x = iota x' /\
                           ring_mul fK (iota dl) y = iota y') /\
        L al (ring_0 fK) /\ ~(al = ring_0 fK) /\
        L (ring_0 fK) be /\ ~(be = ring_0 fK)
        ==> ?a c d. L a (ring_0 fK) /\ L c d /\
                    ~(a = ring_0 fK) /\ ~(d = ring_0 fK) /\
                    !x y. L x y
                          ==> ?s t. s IN ring_carrier ro /\
                                    t IN ring_carrier ro /\
                                    x = ring_add fK (ring_mul fK (iota s) a)
                                                    (ring_mul fK (iota t) c) /\
                                    y = ring_mul fK (iota t) d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cr") (CONJUNCTS_THEN2 (LABEL_TAC "add")
     (CONJUNCTS_THEN2 (LABEL_TAC "sm") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bd")
         STRIP_ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:D ring`; `fK:C ring`; `iota:D->C`; `{y:C | ?x:C. L x y}`;
    `dl:D`; `be:C`] PID_FRACTION_LATTICE_LINE) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cr" (fun th -> MESON_TAC[th]);
      USE_THEN "add" (fun th -> MESON_TAC[th]);
      USE_THEN "sm" (fun th -> MESON_TAC[th]);
      USE_THEN "bd" (fun th -> MESON_TAC[th]);
      EXISTS_TAC `ring_0 fK:C` THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:C` (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:C`)
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "l2")))) THEN
  MP_TAC(ISPECL
   [`ro:D ring`; `fK:C ring`; `iota:D->C`;
    `{x:C | (L:C->C->bool) x (ring_0 fK)}`;
    `dl:D`; `al:C`] PID_FRACTION_LATTICE_LINE) THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "cr" (fun th -> MESON_TAC[th]);
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_add fK (ring_0 fK:C) (ring_0 fK) = ring_0 fK`
       (fun th -> USE_THEN "add" (MP_TAC o SPECL
          [`x:C`; `ring_0 fK:C`; `y:C`; `ring_0 fK:C`]) THEN
        REWRITE_TAC[th])
      THENL [SIMP_TAC[RING_ADD_LZERO; RING_0]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`e:D`; `x:C`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_mul fK ((iota:D->C) e) (ring_0 fK) = ring_0 fK`
       (fun th -> USE_THEN "sm" (MP_TAC o SPECL
          [`e:D`; `x:C`; `ring_0 fK:C`]) THEN
        REWRITE_TAC[th])
      THENL [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "bd" (fun th -> MESON_TAC[th])];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "l1")))) THEN
  USE_THEN "cr" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(L:C->C->bool) c d`)) THEN
    STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(L:C->C->bool) a (ring_0 fK)`))) THEN
  MAP_EVERY EXISTS_TAC [`a:C`; `c:C`; `d:C`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN DISCH_TAC THEN
  USE_THEN "cr" (fun th ->
    STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(L:C->C->bool) x y`))) THEN
  USE_THEN "l2" (MP_TAC o SPEC `y:C`) THEN ANTS_TAC THENL
   [EXISTS_TAC `x:C` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:D`
   (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))) THEN
  USE_THEN "sm" (MP_TAC o SPECL [`ring_neg ro (t:D)`; `c:C`; `d:C`]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG]; DISCH_TAC] THEN
  USE_THEN "add" (MP_TAC o SPECL
   [`x:C`; `y:C`; `ring_mul fK ((iota:D->C) (ring_neg ro t)) c`;
    `ring_mul fK ((iota:D->C) (ring_neg ro t)) d`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add fK y (ring_mul fK ((iota:D->C) (ring_neg ro t)) d) = ring_0 fK`
  SUBST1_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
    UNDISCH_TAC `ring_mul fK ((iota:D->C) t) d = y` THEN
    JFP_RING_TAC `fK:C ring` [];
    DISCH_TAC] THEN
  USE_THEN "l1" (MP_TAC o SPEC
   `ring_add fK x (ring_mul fK ((iota:D->C) (ring_neg ro t)) c)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:D`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe"))) THEN
  MAP_EVERY EXISTS_TAC [`s:D`; `t:D`] THEN ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "xe" MP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG th]) THEN
  JFP_RING_TAC `fK:C ring` []);;

(* ------------------------------------------------------------------------- *)
(* The pairs (x,y) of fK^2 on which a linear form al x + be y has its value  *)
(* in w ro are closed under sums and under multiples by elements of ro.      *)
(* ------------------------------------------------------------------------- *)

let RING_FRACTION_LINEAR_FORM_CLOSED = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) al be w.
        ring_homomorphism (ro,fK) iota /\
        al IN ring_carrier fK /\ be IN ring_carrier fK /\
        w IN ring_carrier ro
        ==> (!x y x' y'.
                (x IN ring_carrier fK /\ y IN ring_carrier fK /\
                 ?e. e IN ring_carrier ro /\
                     ring_add fK (ring_mul fK al x) (ring_mul fK be y) =
                     iota (ring_mul ro w e)) /\
                (x' IN ring_carrier fK /\ y' IN ring_carrier fK /\
                 ?e. e IN ring_carrier ro /\
                     ring_add fK (ring_mul fK al x') (ring_mul fK be y') =
                     iota (ring_mul ro w e))
                ==> ring_add fK x x' IN ring_carrier fK /\
                    ring_add fK y y' IN ring_carrier fK /\
                    ?e. e IN ring_carrier ro /\
                        ring_add fK (ring_mul fK al (ring_add fK x x'))
                                    (ring_mul fK be (ring_add fK y y')) =
                        iota (ring_mul ro w e)) /\
            (!f x y.
                f IN ring_carrier ro /\
                x IN ring_carrier fK /\ y IN ring_carrier fK /\
                (?e. e IN ring_carrier ro /\
                     ring_add fK (ring_mul fK al x) (ring_mul fK be y) =
                     iota (ring_mul ro w e))
                ==> ring_mul fK (iota f) x IN ring_carrier fK /\
                    ring_mul fK (iota f) y IN ring_carrier fK /\
                    ?e. e IN ring_carrier ro /\
                        ring_add fK (ring_mul fK al (ring_mul fK (iota f) x))
                                    (ring_mul fK be (ring_mul fK (iota f) y)) =
                        iota (ring_mul ro w e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:C`; `y:C`; `x':C`; `y':C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ea:D` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `eb:D` STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_ADD] THEN EXISTS_TAC `ring_add ro (ea:D) eb` THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    SUBGOAL_THEN
     `(iota:D->C) (ring_mul ro w (ring_add ro ea eb)) =
      ring_add fK (iota (ring_mul ro w ea)) (iota (ring_mul ro w eb))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC
       [RING_ADD_LDISTRIB; RING_MUL; MATCH_MP RING_HOMOMORPHISM_ADD th]);
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_add fK (ring_mul fK al x) (ring_mul fK be y) =
      (iota:D->C) (ring_mul ro w ea)` THEN
    UNDISCH_TAC
     `ring_add fK (ring_mul fK al x') (ring_mul fK be y') =
      (iota:D->C) (ring_mul ro w eb)` THEN
    JFP_RING_TAC `fK:C ring` [RING_MUL];
    MAP_EVERY X_GEN_TAC [`f:D`; `x:C`; `y:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `ea:D` STRIP_ASSUME_TAC)))) THEN
    ASM_SIMP_TAC[RING_MUL] THEN EXISTS_TAC `ring_mul ro (f:D) ea` THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    SUBGOAL_THEN
     `(iota:D->C) (ring_mul ro w (ring_mul ro f ea)) =
      ring_mul fK (iota f) (iota (ring_mul ro w ea))`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_mul ro w (ring_mul ro f ea) =
        ring_mul ro f (ring_mul ro w (ea:D))`
      SUBST1_TAC THENL [JFP_RING_TAC `ro:D ring` []; ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        MATCH_MP_TAC(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
      ASM_SIMP_TAC[RING_MUL];
      ALL_TAC] THEN
    UNDISCH_TAC
     `ring_add fK (ring_mul fK al x) (ring_mul fK be y) =
      (iota:D->C) (ring_mul ro w ea)` THEN
    JFP_RING_TAC `fK:C ring` [RING_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* The lattice spanned over ro by a family (k0 t, k1 t), t in ts, of points  *)
(* of fK^2 with bounded denominators that has nonzero points on both axes:   *)
(* a basis (a,0), (c,d) with the inverse matrix (p q; 0 u). Every point of   *)
(* the family has coordinates in ro, and a linear form with values in w ro   *)
(* on the family has values in w ro at the two basis vectors (the span is    *)
(* the least predicate closed under sums and multiples; no finite sums).     *)
(* ------------------------------------------------------------------------- *)

let PID_FRACTION_LATTICE_SPAN = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) (ts:B->bool) (k0:B->C) (k1:B->C)
    dl t0 t1.
        PID ro /\ field_of_fractions (ro,fK) iota /\
        (!t. t IN ts ==> k0 t IN ring_carrier fK /\ k1 t IN ring_carrier fK) /\
        dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
        (!t. t IN ts
             ==> ?x' y'. x' IN ring_carrier ro /\ y' IN ring_carrier ro /\
                         ring_mul fK (iota dl) (k0 t) = iota x' /\
                         ring_mul fK (iota dl) (k1 t) = iota y') /\
        t0 IN ts /\ ~(k0 t0 = ring_0 fK) /\ k1 t0 = ring_0 fK /\
        t1 IN ts /\ k0 t1 = ring_0 fK /\ ~(k1 t1 = ring_0 fK)
        ==> ?a c d p q u.
              a IN ring_carrier fK /\ c IN ring_carrier fK /\
              d IN ring_carrier fK /\ p IN ring_carrier fK /\
              q IN ring_carrier fK /\ u IN ring_carrier fK /\
              ring_mul fK p a = ring_1 fK /\
              ring_mul fK u d = ring_1 fK /\
              ring_add fK (ring_mul fK p c) (ring_mul fK q d) = ring_0 fK /\
              (!t. t IN ts
                   ==> ?s s'. s IN ring_carrier ro /\ s' IN ring_carrier ro /\
                              k0 t = ring_add fK (ring_mul fK (iota s) a)
                                                 (ring_mul fK (iota s') c) /\
                              k1 t = ring_mul fK (iota s') d) /\
              (!al be w.
                   al IN ring_carrier fK /\ be IN ring_carrier fK /\
                   w IN ring_carrier ro /\
                   (!t. t IN ts
                        ==> ?e. e IN ring_carrier ro /\
                                ring_add fK (ring_mul fK al (k0 t))
                                            (ring_mul fK be (k1 t)) =
                                iota (ring_mul ro w e))
                   ==> (?e. e IN ring_carrier ro /\
                            ring_mul fK al a = iota (ring_mul ro w e)) /\
                       (?e. e IN ring_carrier ro /\
                            ring_add fK (ring_mul fK al c)
                                        (ring_mul fK be d) =
                            iota (ring_mul ro w e)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "crh") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bdh")
       STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iota:D->C) dl IN ring_carrier fK` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!al be w.
        al IN ring_carrier fK /\ be IN ring_carrier fK /\
        w IN ring_carrier ro /\
        (!t:B. t IN ts
               ==> ?e. e IN ring_carrier ro /\
                       ring_add fK (ring_mul fK al (k0 t))
                                   (ring_mul fK be (k1 t)) =
                       (iota:D->C) (ring_mul ro w e))
        ==> !x y.
              (!N:C->C->bool.
                  (!x y x' y'. N x y /\ N x' y'
                               ==> N (ring_add fK x x') (ring_add fK y y')) /\
                  (!e x y. e IN ring_carrier ro /\ N x y
                           ==> N (ring_mul fK (iota e) x)
                                 (ring_mul fK (iota e) y)) /\
                  (!t. t IN ts ==> N (k0 t) (k1 t))
                  ==> N x y)
              ==> x IN ring_carrier fK /\ y IN ring_carrier fK /\
                  ?e. e IN ring_carrier ro /\
                      ring_add fK (ring_mul fK al x) (ring_mul fK be y) =
                      iota (ring_mul ro w e)`
  (LABEL_TAC "si") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o SPEC
     `\(x:C) (y:C).
          x IN ring_carrier fK /\ y IN ring_carrier fK /\
          ?e. e IN ring_carrier ro /\
              ring_add fK (ring_mul fK al x) (ring_mul fK be y) =
              (iota:D->C) (ring_mul ro w e)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL
     [`ro:D ring`; `fK:C ring`; `iota:D->C`; `al:C`; `be:C`; `w:D`]
     RING_FRACTION_LINEAR_FORM_CLOSED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "si" (MP_TAC o SPECL
   [`(iota:D->C) dl`; `ring_0 fK:C`; `ring_1 ro:D`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0; RING_1] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "bdh" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x':D` (X_CHOOSE_THEN `y':D`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `x':D` THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO];
    DISCH_THEN(LABEL_TAC "r1")] THEN
  USE_THEN "si" (MP_TAC o SPECL
   [`ring_0 fK:C`; `(iota:D->C) dl`; `ring_1 ro:D`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0; RING_1] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "bdh" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x':D` (X_CHOOSE_THEN `y':D`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `y':D` THEN
    ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_LZERO];
    DISCH_THEN(LABEL_TAC "r2")] THEN
  MP_TAC(ISPECL
   [`ro:D ring`; `fK:C ring`; `iota:D->C`;
    `\(xa:C) (ya:C).
       !N:C->C->bool.
          (!x y x' y'. N x y /\ N x' y'
                       ==> N (ring_add fK x x') (ring_add fK y y')) /\
          (!e x y. e IN ring_carrier ro /\ N x y
                   ==> N (ring_mul fK ((iota:D->C) e) x)
                         (ring_mul fK (iota e) y)) /\
          (!t:B. t IN ts ==> N (k0 t) (k1 t))
          ==> N xa ya`;
    `dl:D`; `(k0:B->C) t0`; `(k1:B->C) t1`] PID_FRACTION_LATTICE_PAIR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
      DISCH_THEN(fun th ->
        USE_THEN "r1" (fun r -> MP_TAC(MATCH_MP r th))) THEN
      SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`; `x':C`; `y':C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (LABEL_TAC "h2")) THEN
      X_GEN_TAC `N:C->C->bool` THEN
      DISCH_THEN(fun th ->
        MATCH_MP_TAC(CONJUNCT1 th) THEN CONJ_TAC THENL
         [USE_THEN "h1" MATCH_MP_TAC; USE_THEN "h2" MATCH_MP_TAC] THEN
        ACCEPT_TAC th);
      MAP_EVERY X_GEN_TAC [`e:D`; `x:C`; `y:C`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h1")) THEN
      X_GEN_TAC `N:C->C->bool` THEN
      DISCH_THEN(fun th ->
        MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "h1" MATCH_MP_TAC THEN ACCEPT_TAC th);
      MAP_EVERY X_GEN_TAC [`x:C`; `y:C`] THEN
      DISCH_THEN(fun th ->
        USE_THEN "r1" (fun r -> MP_TAC(MATCH_MP r th)) THEN
        USE_THEN "r2" (fun r -> MP_TAC(MATCH_MP r th))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `eb:D`
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q2"))))) THEN
      DISCH_THEN(X_CHOOSE_THEN `ea:D`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q1")) o
        CONJUNCT2 o CONJUNCT2) THEN
      MAP_EVERY EXISTS_TAC [`ea:D`; `eb:D`] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [REMOVE_THEN "q1" MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL];
        REMOVE_THEN "q2" MP_TAC THEN
        ASM_SIMP_TAC[RING_MUL_LID; RING_MUL_LZERO; RING_ADD_LZERO; RING_MUL]];
      X_GEN_TAC `N:C->C->bool` THEN
      DISCH_THEN(MP_TAC o SPEC `t0:B` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `N:C->C->bool` THEN
      DISCH_THEN(MP_TAC o SPEC `t1:B` o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:C` (X_CHOOSE_THEN `c:C` (X_CHOOSE_THEN `d:C`
   (CONJUNCTS_THEN2 (LABEL_TAC "la") (CONJUNCTS_THEN2 (LABEL_TAC "lc")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "rp")))))))) THEN
  USE_THEN "la" (fun l -> USE_THEN "r1" (fun r -> MP_TAC(MATCH_MP r l))) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "lc" (fun l -> USE_THEN "r1" (fun r -> MP_TAC(MATCH_MP r l))) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN
   `ring_inv fK (a:C) IN ring_carrier fK /\
    ring_inv fK (d:C) IN ring_carrier fK`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_INV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fK (ring_inv fK a) (a:C) = ring_1 fK /\
    ring_mul fK (ring_inv fK d) (d:C) = ring_1 fK`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_neg fK (ring_mul fK (ring_mul fK (ring_inv fK a) c)
                             (ring_inv fK (d:C))) IN ring_carrier fK`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_NEG THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`a:C`; `c:C`; `d:C`; `ring_inv fK (a:C)`;
    `ring_neg fK (ring_mul fK (ring_mul fK (ring_inv fK a) c)
                              (ring_inv fK (d:C)))`;
    `ring_inv fK (d:C)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_mul fK (ring_inv fK d) (d:C) = ring_1 fK` THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:B` THEN DISCH_TAC THEN USE_THEN "rp" MATCH_MP_TAC THEN
    X_GEN_TAC `N:C->C->bool` THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`al:C`; `be:C`; `w:D`] THEN
  DISCH_THEN(fun th ->
    USE_THEN "si" (fun s -> LABEL_TAC "rr" (MATCH_MP s th)) THEN
    MP_TAC th) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)))) THEN
  CONJ_TAC THENL
   [USE_THEN "rr" (fun r ->
      USE_THEN "la" (fun l -> MP_TAC(MATCH_MP r l))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:D` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_MUL;
             ASSUME `(al:C) IN ring_carrier fK`;
             ASSUME `(be:C) IN ring_carrier fK`;
             ASSUME `(a:C) IN ring_carrier fK`;
             ASSUME `(e:D) IN ring_carrier ro`];
    USE_THEN "rr" (fun r ->
      USE_THEN "lc" (fun l -> MP_TAC(MATCH_MP r l))) THEN
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A module with a basis b0, b1 over a ring r, a ring homomorphism lam of r  *)
(* into the field of fractions fK of a principal ideal domain ro, and a      *)
(* subset ts of the module whose coordinates, pushed forward by lam, have    *)
(* bounded denominators and which contains multiples s0 b0, s1 b1 with       *)
(* lam s0, lam s1 nonzero. The frame: the coordinate functions c0, c1 with   *)
(* their images under lam, and the basis (va,0), (vc,vd) of the lattice      *)
(* spanned by the image of ts with the inverse matrix (vp vq; 0 vu).         *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_LATTICE_FRAME = prove
 (`!(r:R ring) (G:B group) (ac:R->B->B) (ro:D ring) (fK:C ring)
    (iota:D->C) (lam:R->C) (ts:B->bool) b0 b1 dl s0 s1.
        PID ro /\ field_of_fractions (ro,fK) iota /\
        ring_homomorphism (r,fK) lam /\
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        ts SUBSET group_carrier G /\
        dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
        (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
                 group_mul G (ac x0 b0) (ac x1 b1) IN ts
                 ==> ?z0 z1. z0 IN ring_carrier ro /\ z1 IN ring_carrier ro /\
                             ring_mul fK (iota dl) (lam x0) = iota z0 /\
                             ring_mul fK (iota dl) (lam x1) = iota z1) /\
        s0 IN ring_carrier r /\ s1 IN ring_carrier r /\
        ~(lam s0 = ring_0 fK) /\ ~(lam s1 = ring_0 fK) /\
        ac s0 b0 IN ts /\ ac s1 b1 IN ts
        ==> ?c0 c1 va vc vd vp vq vu.
              (!y. y IN group_carrier G
                   ==> c0 y IN ring_carrier r /\ c1 y IN ring_carrier r /\
                       group_mul G (ac (c0 y) b0) (ac (c1 y) b1) = y) /\
              (!y. y IN group_carrier G
                   ==> lam (c0 y) IN ring_carrier fK /\
                       lam (c1 y) IN ring_carrier fK) /\
              (!y z. y IN group_carrier G /\ z IN group_carrier G
                     ==> lam (c0 (group_mul G y z)) =
                         ring_add fK (lam (c0 y)) (lam (c0 z)) /\
                         lam (c1 (group_mul G y z)) =
                         ring_add fK (lam (c1 y)) (lam (c1 z))) /\
              (!s y. s IN ring_carrier r /\ y IN group_carrier G
                     ==> lam (c0 (ac s y)) =
                         ring_mul fK (lam s) (lam (c0 y)) /\
                         lam (c1 (ac s y)) =
                         ring_mul fK (lam s) (lam (c1 y))) /\
              (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r
                       ==> lam (c0 (group_mul G (ac x0 b0) (ac x1 b1))) =
                           lam x0 /\
                           lam (c1 (group_mul G (ac x0 b0) (ac x1 b1))) =
                           lam x1) /\
              va IN ring_carrier fK /\ vc IN ring_carrier fK /\
              vd IN ring_carrier fK /\ vp IN ring_carrier fK /\
              vq IN ring_carrier fK /\ vu IN ring_carrier fK /\
              ring_mul fK vp va = ring_1 fK /\
              ring_mul fK vu vd = ring_1 fK /\
              ring_add fK (ring_mul fK vp vc) (ring_mul fK vq vd) =
              ring_0 fK /\
              ring_add fK (ring_mul fK va vq) (ring_mul fK vc vu) =
              ring_0 fK /\
              (!t. t IN ts
                   ==> ?s s'. s IN ring_carrier ro /\ s' IN ring_carrier ro /\
                              lam (c0 t) =
                              ring_add fK (ring_mul fK (iota s) va)
                                          (ring_mul fK (iota s') vc) /\
                              lam (c1 t) = ring_mul fK (iota s') vd) /\
              (!al be w.
                   al IN ring_carrier fK /\ be IN ring_carrier fK /\
                   w IN ring_carrier ro /\
                   (!t. t IN ts
                        ==> ?e. e IN ring_carrier ro /\
                                ring_add fK (ring_mul fK al (lam (c0 t)))
                                            (ring_mul fK be (lam (c1 t))) =
                                iota (ring_mul ro w e))
                   ==> (?e. e IN ring_carrier ro /\
                            ring_mul fK al va = iota (ring_mul ro w e)) /\
                       (?e. e IN ring_carrier ro /\
                            ring_add fK (ring_mul fK al vc)
                                        (ring_mul fK be vd) =
                            iota (ring_mul ro w e))) /\
              (!al be.
                   al IN ring_carrier fK /\ be IN ring_carrier fK /\
                   (!t. t IN ts
                        ==> ?e. e IN ring_carrier ro /\
                                ring_add fK (ring_mul fK al (lam (c0 t)))
                                            (ring_mul fK be (lam (c1 t))) =
                                iota e)
                   ==> (?e. e IN ring_carrier ro /\
                            ring_mul fK al va = iota e) /\
                       (?e. e IN ring_carrier ro /\
                            ring_add fK (ring_mul fK al vc)
                                        (ring_mul fK be vd) =
                            iota e))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bdh")
           STRIP_ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (lam:R->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:B. t IN ts ==> t IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B->R` (X_CHOOSE_THEN `c1:B->R`
   (CONJUNCTS_THEN2 (LABEL_TAC "co") (LABEL_TAC "ev")))) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
    `c0:B->R`; `c1:B->R`] MODULE_BASIS_PAIR_COORDINATES_LINEAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cadd") (LABEL_TAC "csm")) THEN
  SUBGOAL_THEN
   `group_mul G ((ac:R->B->B) s0 b0) (ac (ring_0 r) b1) = ac s0 b0 /\
    group_mul G (ac (ring_0 r) b0) (ac s1 b1) = ac s1 b1`
  (CONJUNCTS_THEN2 (LABEL_TAC "z0") (LABEL_TAC "z1")) THENL
   [FIRST_ASSUM(fun th -> ASM_SIMP_TAC
     [MATCH_MP MODULE_0_SMUL th; MATCH_MP MODULE_SMUL th;
      GROUP_MUL_LID; GROUP_MUL_RID]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(c0:B->R) ((ac:R->B->B) s0 b0) = s0 /\
    (c1:B->R) (ac s0 b0) = ring_0 r /\
    c0 (ac s1 b1) = ring_0 r /\ c1 (ac s1 b1) = s1`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ev" (MP_TAC o SPECL [`s0:R`; `ring_0 r:R`]) THEN
    USE_THEN "ev" (MP_TAC o SPECL [`ring_0 r:R`; `s1:R`]) THEN
    REMOVE_THEN "z0" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "z1" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[RING_0] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:D ring`; `fK:C ring`; `iota:D->C`; `ts:B->bool`;
    `\t:B. (lam:R->C) (c0 t)`; `\t:B. (lam:R->C) (c1 t)`;
    `dl:D`; `(ac:R->B->B) s0 b0`; `(ac:R->B->B) s1 b1`]
   PID_FRACTION_LATTICE_SPAN) THEN
  REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
    (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`)] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(t:B) IN group_carrier G` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    USE_THEN "co" (MP_TAC o SPEC `t:B`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THENL
     [ASM_SIMP_TAC[];
      USE_THEN "bdh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `va:C` (X_CHOOSE_THEN `vc:C`
   (X_CHOOSE_THEN `vd:C` (X_CHOOSE_THEN `vp:C` (X_CHOOSE_THEN `vq:C`
     (X_CHOOSE_THEN `vu:C` (fun th ->
        let ths = CONJUNCTS th in
        MAP_EVERY ASSUME_TAC (fst(chop_list 9 ths)) THEN
        LABEL_TAC "ci" (el 9 ths) THEN LABEL_TAC "lf" (el 10 ths)))))))) THEN
  SUBGOAL_THEN
   `!al be.
        al IN ring_carrier fK /\ be IN ring_carrier fK /\
        (!t:B. t IN ts
               ==> ?e. e IN ring_carrier ro /\
                       ring_add fK
                        (ring_mul fK al ((lam:R->C) ((c0:B->R) t)))
                        (ring_mul fK be (lam ((c1:B->R) t))) =
                       (iota:D->C) e)
        ==> (?e. e IN ring_carrier ro /\ ring_mul fK al va = iota e) /\
            (?e. e IN ring_carrier ro /\
                 ring_add fK (ring_mul fK al vc) (ring_mul fK be vd) =
                 iota e)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`al:C`; `be:C`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "fam"))) THEN
    USE_THEN "lf" (MP_TAC o SPECL [`al:C`; `be:C`; `ring_1 ro:D`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      USE_THEN "fam" (MP_TAC o SPEC `t:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:D` THEN
      SIMP_TAC[RING_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:D` THEN
    SIMP_TAC[RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add fK (ring_mul fK va vq) (ring_mul fK vc vu) = ring_0 fK:C`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_add fK (ring_mul fK vp vc) (ring_mul fK vq vd) = ring_0 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vp va = ring_1 fK:C` THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier G
          ==> (lam:R->C) (c0 y) IN ring_carrier fK /\
              lam (c1 y) IN ring_carrier fK`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y z:B. y IN group_carrier G /\ z IN group_carrier G
            ==> (lam:R->C) (c0 (group_mul G y z)) =
                ring_add fK (lam (c0 y)) (lam (c0 z)) /\
                lam (c1 (group_mul G y z)) =
                ring_add fK (lam (c1 y)) (lam (c1 z))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`y:B`; `z:B`] THEN STRIP_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "co" (MP_TAC o SPEC `z:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
      (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s (y:B). s IN ring_carrier r /\ y IN group_carrier G
              ==> (lam:R->C) (c0 ((ac:R->B->B) s y)) =
                  ring_mul fK (lam s) (lam (c0 y)) /\
                  lam (c1 (ac s y)) = ring_mul fK (lam s) (lam (c1 y))`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:R`; `y:B`] THEN STRIP_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL
      (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r
            ==> (lam:R->C)
                  (c0 (group_mul G ((ac:R->B->B) x0 b0) (ac x1 b1))) =
                lam x0 /\
                lam (c1 (group_mul G (ac x0 b0) (ac x1 b1))) = lam x1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "ev" (fun th -> ASM_SIMP_TAC[th]);
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`c0:B->R`; `c1:B->R`; `va:C`; `vc:C`; `vd:C`; `vp:C`; `vq:C`; `vu:C`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Coordinates with respect to the lattice: two functions kap1, kap2 on the  *)
(* module with values in fK, additive and semilinear over lam, vanishing     *)
(* together only where the coordinates in b0, b1 are killed by lam, with     *)
(* values in ro on ts, such that a linear form over ro with values in w ro   *)
(* on ts has its coefficients in w ro; and every endomorphism of the module  *)
(* that maps ts into itself has a matrix over ro in these coordinates,       *)
(* whose determinant is the image under lam of the determinant in b0, b1.    *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_LATTICE_COORDINATES = prove
 (`!(r:R ring) (G:B group) (ac:R->B->B) (ro:D ring) (fK:C ring)
    (iota:D->C) (lam:R->C) (ts:B->bool) b0 b1 dl s0 s1.
        PID ro /\ field_of_fractions (ro,fK) iota /\
        ring_homomorphism (r,fK) lam /\
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        ts SUBSET group_carrier G /\
        dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
        (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
                 group_mul G (ac x0 b0) (ac x1 b1) IN ts
                 ==> ?z0 z1. z0 IN ring_carrier ro /\ z1 IN ring_carrier ro /\
                             ring_mul fK (iota dl) (lam x0) = iota z0 /\
                             ring_mul fK (iota dl) (lam x1) = iota z1) /\
        s0 IN ring_carrier r /\ s1 IN ring_carrier r /\
        ~(lam s0 = ring_0 fK) /\ ~(lam s1 = ring_0 fK) /\
        ac s0 b0 IN ts /\ ac s1 b1 IN ts
        ==> ?kap1 kap2.
              (!v. v IN group_carrier G
                   ==> kap1 v IN ring_carrier fK /\
                       kap2 v IN ring_carrier fK) /\
              (!v v'. v IN group_carrier G /\ v' IN group_carrier G
                      ==> kap1 (group_mul G v v') =
                          ring_add fK (kap1 v) (kap1 v') /\
                          kap2 (group_mul G v v') =
                          ring_add fK (kap2 v) (kap2 v')) /\
              (!s v. s IN ring_carrier r /\ v IN group_carrier G
                     ==> kap1 (ac s v) = ring_mul fK (lam s) (kap1 v) /\
                         kap2 (ac s v) = ring_mul fK (lam s) (kap2 v)) /\
              (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
                       kap1 (group_mul G (ac x0 b0) (ac x1 b1)) =
                       ring_0 fK /\
                       kap2 (group_mul G (ac x0 b0) (ac x1 b1)) =
                       ring_0 fK
                       ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
              (!t. t IN ts
                   ==> ?x1 x2. x1 IN ring_carrier ro /\
                               x2 IN ring_carrier ro /\
                               kap1 t = iota x1 /\ kap2 t = iota x2) /\
              (!n1 n2 w.
                   n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
                   w IN ring_carrier ro /\
                   (!t. t IN ts
                        ==> ?e. e IN ring_carrier ro /\
                                ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                            (ring_mul fK (iota n2) (kap2 t)) =
                                iota (ring_mul ro w e))
                   ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                       (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
              (!f. module_homomorphism r ((G,ac),(G,ac)) f /\
                   (!t. t IN ts ==> f t IN ts)
                   ==> ?m:D^2^2.
                         ring_matrix ro m /\
                         (!v. v IN group_carrier G
                              ==> kap1 (f v) =
                                  ring_add fK
                                   (ring_mul fK (iota (m$1$1)) (kap1 v))
                                   (ring_mul fK (iota (m$1$2)) (kap2 v)) /\
                                  kap2 (f v) =
                                  ring_add fK
                                   (ring_mul fK (iota (m$2$1)) (kap1 v))
                                   (ring_mul fK (iota (m$2$2)) (kap2 v))) /\
                         (!a b c d.
                              a IN ring_carrier r /\ b IN ring_carrier r /\
                              c IN ring_carrier r /\ d IN ring_carrier r /\
                              f b0 = group_mul G (ac a b0) (ac c b1) /\
                              f b1 = group_mul G (ac b b0) (ac d b1)
                              ==> iota (ring_matrix_det ro m) =
                                  lam (ring_sub r (ring_mul r a d)
                                                  (ring_mul r b c))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MODULE_BASIS_PAIR_LATTICE_FRAME) THEN
  FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B->R` (X_CHOOSE_THEN `c1:B->R`
   (X_CHOOSE_THEN `va:C` (X_CHOOSE_THEN `vc:C` (X_CHOOSE_THEN `vd:C`
     (X_CHOOSE_THEN `vp:C` (X_CHOOSE_THEN `vq:C` (X_CHOOSE_THEN `vu:C`
       (fun th ->
          let ths = CONJUNCTS th in
          LABEL_TAC "co" (el 0 ths) THEN LABEL_TAC "kc" (el 1 ths) THEN
          LABEL_TAC "kadd" (el 2 ths) THEN LABEL_TAC "ksm" (el 3 ths) THEN
          LABEL_TAC "kev" (el 4 ths) THEN
          MAP_EVERY ASSUME_TAC (fst(chop_list 10 (snd(chop_list 5 ths)))) THEN
          LABEL_TAC "ci" (el 15 ths) THEN LABEL_TAC "lf" (el 16 ths) THEN
          LABEL_TAC "li" (el 17 ths)))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (lam:R->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:B. t IN ts ==> t IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULE_SMUL) THEN
  MAP_EVERY EXISTS_TAC
   [`\v:B. ring_add fK (ring_mul fK vp ((lam:R->C) (c0 v)))
                       (ring_mul fK vq (lam (c1 v)))`;
    `\v:B. ring_mul fK vu ((lam:R->C) (c1 v))`] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    USE_THEN "kc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v:B) IN group_carrier G`))) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`v:B`; `v':B`] THEN STRIP_TAC THEN
    USE_THEN "kc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v:B) IN group_carrier G`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v':B) IN group_carrier G`))) THEN
    USE_THEN "kadd" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(v:B) IN group_carrier G`)
            (ASSUME `(v':B) IN group_carrier G`))]) THEN
    CONJ_TAC THEN JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:R`; `v:B`] THEN STRIP_TAC THEN
    USE_THEN "kc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(v:B) IN group_carrier G`))) THEN
    USE_THEN "ksm" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(s:R) IN ring_carrier r`)
            (ASSUME `(v:B) IN group_carrier G`))]) THEN
    CONJ_TAC THEN JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x0:R`; `x1:R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    USE_THEN "kev" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(x0:R) IN ring_carrier r`)
            (ASSUME `(x1:R) IN ring_carrier r`))]) THEN
    UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vp va = ring_1 fK:C` THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "ci" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:D` (X_CHOOSE_THEN `s':D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`s:D`; `s':D`] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_add fK (ring_mul fK vp vc) (ring_mul fK vq vd) = ring_0 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vp va = ring_1 fK:C` THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n1:D`; `n2:D`; `w:D`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fh")))) THEN
    SUBGOAL_THEN
     `(iota:D->C) n1 IN ring_carrier fK /\ iota n2 IN ring_carrier fK`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "lf" (MP_TAC o SPECL
     [`ring_mul fK ((iota:D->C) n1) vp`;
      `ring_add fK (ring_mul fK ((iota:D->C) n1) vq)
                   (ring_mul fK (iota n2) vu)`;
      `w:D`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
      X_GEN_TAC `t:B` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(t:B) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      USE_THEN "kc" (fun th -> STRIP_ASSUME_TAC
        (MATCH_MP th (ASSUME `(t:B) IN group_carrier G`))) THEN
      USE_THEN "fh" (MP_TAC o SPEC `t:B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:D` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      ASM_REWRITE_TAC[] THEN JFP_RING_TAC `fK:C ring` [RING_MUL];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `ea:D` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `eb:D` STRIP_ASSUME_TAC)) THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ea:D` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`ro:D ring`; `fK:C ring`; `iota:D->C`; `n1:D`;
        `ring_mul ro w (ea:D)`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `ring_mul fK (ring_mul fK ((iota:D->C) n1) vp) va =
        iota (ring_mul ro w ea)` THEN
      UNDISCH_TAC `ring_mul fK vp va = ring_1 fK:C` THEN
      JFP_RING_TAC `fK:C ring` [RING_MUL];
      EXISTS_TAC `eb:D` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`ro:D ring`; `fK:C ring`; `iota:D->C`; `n2:D`;
        `ring_mul ro w (eb:D)`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       `ring_add fK (ring_mul fK (ring_mul fK ((iota:D->C) n1) vp) vc)
                    (ring_mul fK
                      (ring_add fK (ring_mul fK (iota n1) vq)
                                   (ring_mul fK (iota n2) vu)) vd) =
        iota (ring_mul ro w eb)` THEN
      UNDISCH_TAC
       `ring_add fK (ring_mul fK vp vc) (ring_mul fK vq vd) =
        ring_0 fK:C` THEN
      UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
      JFP_RING_TAC `fK:C ring` [RING_MUL]];
    ALL_TAC] THEN
  X_GEN_TAC `f:B->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fts")) THEN
  SUBGOAL_THEN `!v:B. v IN group_carrier G ==> (f:B->B) v IN group_carrier G`
  (LABEL_TAC "fg") THENL
   [UNDISCH_TAC
     `module_homomorphism r ((G:B group,ac:R->B->B),(G,ac)) f` THEN
    REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
                FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->B) b0 IN group_carrier G /\ f b1 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "fg" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  USE_THEN "kc" (fun th ->
    STRIP_ASSUME_TAC
     (MATCH_MP th (ASSUME `(f:B->B) b0 IN group_carrier G`)) THEN
    STRIP_ASSUME_TAC
     (MATCH_MP th (ASSUME `(f:B->B) b1 IN group_carrier G`))) THEN
  SUBGOAL_THEN
   `!v:B. v IN group_carrier G
          ==> ring_add fK
               (ring_mul fK ((lam:R->C) (c0 v)) (lam (c0 ((f:B->B) b0))))
               (ring_mul fK (lam (c1 v)) (lam (c0 (f b1)))) =
              lam (c0 (f v)) /\
              ring_add fK
               (ring_mul fK (lam (c0 v)) (lam (c1 (f b0))))
               (ring_mul fK (lam (c1 v)) (lam (c1 (f b1)))) =
              lam (c1 (f v))`
  (LABEL_TAC "klin") THENL
   [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `v:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL
     [`r:R ring`; `G:B group`; `ac:R->B->B`; `G:B group`; `ac:R->B->B`;
      `f:B->B`; `b0:B`; `b1:B`; `(c0:B->R) v`; `(c1:B->R) v`]
     MODULE_HOMOMORPHISM_PAIR_COMBINATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "kadd" (MP_TAC o SPECL
     [`(ac:R->B->B) ((c0:B->R) v) ((f:B->B) b0)`;
      `(ac:R->B->B) ((c1:B->R) v) ((f:B->B) b1)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    USE_THEN "ksm" (fun th -> REWRITE_TAC
     [MATCH_MP th (CONJ (ASSUME `(c0:B->R) v IN ring_carrier r`)
                        (ASSUME `(f:B->B) b0 IN group_carrier G`));
      MATCH_MP th (CONJ (ASSUME `(c1:B->R) v IN ring_carrier r`)
                        (ASSUME `(f:B->B) b1 IN group_carrier G`))]);
    ALL_TAC] THEN
  USE_THEN "li" (MP_TAC o SPECL
   [`ring_add fK (ring_mul fK vp ((lam:R->C) (c0 ((f:B->B) b0))))
                 (ring_mul fK vq (lam (c1 (f b0))))`;
    `ring_add fK (ring_mul fK vp ((lam:R->C) (c0 ((f:B->B) b1))))
                 (ring_mul fK vq (lam (c1 (f b1))))`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_ADD; RING_MUL] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "kc" (fun th -> STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME `(t:B) IN group_carrier G`))) THEN
    USE_THEN "fts" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "ci" (MP_TAC o SPEC `(f:B->B) t`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:D` (X_CHOOSE_THEN `s':D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    USE_THEN "klin" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `(t:B) IN group_carrier G`))]) THEN
    DISCH_THEN(LABEL_TAC "hh") THEN
    EXISTS_TAC `s:D` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "hh" MP_TAC THEN
    UNDISCH_TAC
     `ring_add fK (ring_mul fK vp vc) (ring_mul fK vq vd) = ring_0 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vp va = ring_1 fK:C` THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m11:D` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e11")))
   (X_CHOOSE_THEN `m12:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e12")))) THEN
  USE_THEN "li" (MP_TAC o SPECL
   [`ring_mul fK vu ((lam:R->C) (c1 ((f:B->B) b0)))`;
    `ring_mul fK vu ((lam:R->C) (c1 ((f:B->B) b1)))`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "kc" (fun th -> STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME `(t:B) IN group_carrier G`))) THEN
    USE_THEN "fts" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "ci" (MP_TAC o SPEC `(f:B->B) t`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:D` (X_CHOOSE_THEN `s':D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
    USE_THEN "klin" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `(t:B) IN group_carrier G`))]) THEN
    DISCH_THEN(LABEL_TAC "hh") THEN
    EXISTS_TAC `s':D` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "hh" MP_TAC THEN
    UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m21:D` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e21")))
   (X_CHOOSE_THEN `m22:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e22")))) THEN
  EXISTS_TAC `ring_mat2 (m11:D) m12 m21 m22` THEN
  REWRITE_TAC[RING_MATRIX_MAT2; RING_MAT2_COMPONENT] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    USE_THEN "kc" (fun th -> STRIP_ASSUME_TAC
      (MATCH_MP th (ASSUME `(v:B) IN group_carrier G`))) THEN
    USE_THEN "klin" (fun th -> REWRITE_TAC
     [GSYM(MATCH_MP th (ASSUME `(v:B) IN group_carrier G`))]) THEN
    REMOVE_THEN "e11" (fun th -> REWRITE_TAC[SYM th]) THEN
    REMOVE_THEN "e12" (fun th -> REWRITE_TAC[SYM th]) THEN
    REMOVE_THEN "e21" (fun th -> REWRITE_TAC[SYM th]) THEN
    REMOVE_THEN "e22" (fun th -> REWRITE_TAC[SYM th]) THEN
    UNDISCH_TAC
     `ring_add fK (ring_mul fK va vq) (ring_mul fK vc vu) = ring_0 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
    UNDISCH_TAC `ring_mul fK vp va = ring_1 fK:C` THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:R`; `b:R`; `c:R`; `d:R`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "f1")))))) THEN
  SUBGOAL_THEN
   `ring_matrix_det ro (ring_mat2 (m11:D) m12 m21 m22) =
    ring_sub ro (ring_mul ro m11 m22) (ring_mul ro m12 m21)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_DET_MAT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:D->C) (ring_sub ro (ring_mul ro m11 m22) (ring_mul ro m12 m21)) =
    ring_sub fK (ring_mul fK (iota m11) (iota m22))
                (ring_mul fK (iota m12) (iota m21)) /\
    (lam:R->C) (ring_sub r (ring_mul r a d) (ring_mul r b c)) =
    ring_sub fK (ring_mul fK (lam a) (lam d)) (ring_mul fK (lam b) (lam c))`
  (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THENL
   [ASM_SIMP_TAC[RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`)];
    ALL_TAC] THEN
  REMOVE_THEN "e11" (fun th -> REWRITE_TAC[SYM th]) THEN
  REMOVE_THEN "e12" (fun th -> REWRITE_TAC[SYM th]) THEN
  REMOVE_THEN "e21" (fun th -> REWRITE_TAC[SYM th]) THEN
  REMOVE_THEN "e22" (fun th -> REWRITE_TAC[SYM th]) THEN
  SUBGOAL_THEN
   `(lam:R->C) (c0 ((f:B->B) b0)) = lam a /\ lam (c1 (f b0)) = lam c /\
    lam (c0 (f b1)) = lam b /\ lam (c1 (f b1)) = lam d`
  (fun th -> REWRITE_TAC[th]) THENL
   [REMOVE_THEN "f0" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "kev" (fun th -> REWRITE_TAC
     [MATCH_MP th (CONJ (ASSUME `(a:R) IN ring_carrier r`)
                        (ASSUME `(c:R) IN ring_carrier r`));
      MATCH_MP th (CONJ (ASSUME `(b:R) IN ring_carrier r`)
                        (ASSUME `(d:R) IN ring_carrier r`))]);
    ALL_TAC] THEN
  UNDISCH_TAC `ring_mul fK vu vd = ring_1 fK:C` THEN
  UNDISCH_TAC `ring_mul fK vp va = ring_1 fK:C` THEN
  JFP_RING_TAC `fK:C ring` []);;

(* ------------------------------------------------------------------------- *)
(* Matrices over ro acting on such coordinates are determined by their       *)
(* action on ts: two linear forms over ro that agree on ts are equal.        *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_2_IN_CARRIER = prove
 (`!(r:A ring) (m:A^2^2).
        ring_matrix r m <=>
        m$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
        m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2]);;

let RING_FRACTION_LINEAR_FORM_UNIQUE = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) (ts:B->bool) (kap1:B->C) (kap2:B->C)
    n1 n2 n1' n2'.
        ring_homomorphism (ro,fK) iota /\
        (!t. t IN ts
             ==> kap1 t IN ring_carrier fK /\ kap2 t IN ring_carrier fK) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
        n1' IN ring_carrier ro /\ n2' IN ring_carrier ro /\
        (!t. t IN ts
             ==> ring_add fK (ring_mul fK (iota n1) (kap1 t))
                             (ring_mul fK (iota n2) (kap2 t)) =
                 ring_add fK (ring_mul fK (iota n1') (kap1 t))
                             (ring_mul fK (iota n2') (kap2 t)))
        ==> n1 = n1' /\ n2 = n2'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kc")
   (CONJUNCTS_THEN2 (LABEL_TAC "f5") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")))))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "f5" (MP_TAC o SPECL
   [`ring_sub ro (n1:D) n1'`; `ring_sub ro (n2:D) n2'`; `ring_0 ro:D`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_0] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 ro:D` THEN
    ASM_SIMP_TAC[RING_MUL_LZERO; RING_0;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    USE_THEN "kc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    USE_THEN "eq" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `ea:D` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `eb:D` STRIP_ASSUME_TAC)) THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ring_sub ro (n1:D) n1' = ring_mul ro (ring_0 ro) ea` THEN
    JFP_RING_TAC `ro:D ring` [];
    UNDISCH_TAC `ring_sub ro (n2:D) n2' = ring_mul ro (ring_0 ro) eb` THEN
    JFP_RING_TAC `ro:D ring` []]);;

let RING_FRACTION_MATRIX_UNIQUE = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) (ts:B->bool) (kap1:B->C) (kap2:B->C)
    (m:D^2^2) (m':D^2^2).
        ring_homomorphism (ro,fK) iota /\
        (!t. t IN ts
             ==> kap1 t IN ring_carrier fK /\ kap2 t IN ring_carrier fK) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        ring_matrix ro m /\ ring_matrix ro m' /\
        (!t. t IN ts
             ==> ring_add fK (ring_mul fK (iota (m$1$1)) (kap1 t))
                             (ring_mul fK (iota (m$1$2)) (kap2 t)) =
                 ring_add fK (ring_mul fK (iota (m'$1$1)) (kap1 t))
                             (ring_mul fK (iota (m'$1$2)) (kap2 t)) /\
                 ring_add fK (ring_mul fK (iota (m$2$1)) (kap1 t))
                             (ring_mul fK (iota (m$2$2)) (kap2 t)) =
                 ring_add fK (ring_mul fK (iota (m'$2$1)) (kap1 t))
                             (ring_mul fK (iota (m'$2$2)) (kap2 t)))
        ==> m = m'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_2_IN_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kc")
   (CONJUNCTS_THEN2 (LABEL_TAC "f5") (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "eq")))))) THEN
  SUBGOAL_THEN
   `(m:D^2^2)$1$1 = (m':D^2^2)$1$1 /\ m$1$2 = m'$1$2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`ro:D ring`; `fK:C ring`; `iota:D->C`; `ts:B->bool`; `kap1:B->C`;
      `kap2:B->C`] RING_FRACTION_LINEAR_FORM_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "eq" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(m:D^2^2)$2$1 = (m':D^2^2)$2$1 /\ m$2$2 = m'$2$2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL
     [`ro:D ring`; `fK:C ring`; `iota:D->C`; `ts:B->bool`; `kap1:B->C`;
      `kap2:B->C`] RING_FRACTION_LINEAR_FORM_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "eq" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The representation: a group H that acts on the module by automorphisms    *)
(* over r preserving ts acts in the coordinates of the lattice by matrices   *)
(* over ro; this is a homomorphism rep of H into GL_2(ro), and the           *)
(* coordinates kap1, kap2 transport the action to it.                        *)
(* ------------------------------------------------------------------------- *)

let MODULE_BASIS_PAIR_LATTICE_REPRESENTATION = prove
 (`!(r:R ring) (G:B group) (ac:R->B->B) (ro:D ring) (fK:C ring)
    (iota:D->C) (lam:R->C) (H:A group) (rho:A->B->B) (ts:B->bool)
    b0 b1 dl s0 s1.
        PID ro /\ field_of_fractions (ro,fK) iota /\
        ring_homomorphism (r,fK) lam /\
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        ts SUBSET group_carrier G /\
        dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
        (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
                 group_mul G (ac x0 b0) (ac x1 b1) IN ts
                 ==> ?z0 z1. z0 IN ring_carrier ro /\ z1 IN ring_carrier ro /\
                             ring_mul fK (iota dl) (lam x0) = iota z0 /\
                             ring_mul fK (iota dl) (lam x1) = iota z1) /\
        s0 IN ring_carrier r /\ s1 IN ring_carrier r /\
        ~(lam s0 = ring_0 fK) /\ ~(lam s1 = ring_0 fK) /\
        ac s0 b0 IN ts /\ ac s1 b1 IN ts /\
        (!x. x IN group_carrier H
             ==> module_homomorphism r ((G,ac),(G,ac)) (rho x)) /\
        (!x t. x IN group_carrier H /\ t IN ts ==> rho x t IN ts) /\
        (!x y t. x IN group_carrier H /\ y IN group_carrier H /\ t IN ts
                 ==> rho (group_mul H x y) t = rho x (rho y t)) /\
        (!t. t IN ts ==> rho (group_id H) t = t)
        ==> ?(rep:A->D^2^2) kap1 kap2.
              group_homomorphism (H,general_linear_group ro) rep /\
              (!v. v IN group_carrier G
                   ==> kap1 v IN ring_carrier fK /\
                       kap2 v IN ring_carrier fK) /\
              (!v v'. v IN group_carrier G /\ v' IN group_carrier G
                      ==> kap1 (group_mul G v v') =
                          ring_add fK (kap1 v) (kap1 v') /\
                          kap2 (group_mul G v v') =
                          ring_add fK (kap2 v) (kap2 v')) /\
              (!s v. s IN ring_carrier r /\ v IN group_carrier G
                     ==> kap1 (ac s v) = ring_mul fK (lam s) (kap1 v) /\
                         kap2 (ac s v) = ring_mul fK (lam s) (kap2 v)) /\
              (!x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
                       kap1 (group_mul G (ac x0 b0) (ac x1 b1)) =
                       ring_0 fK /\
                       kap2 (group_mul G (ac x0 b0) (ac x1 b1)) =
                       ring_0 fK
                       ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
              (!t. t IN ts
                   ==> ?x1 x2. x1 IN ring_carrier ro /\
                               x2 IN ring_carrier ro /\
                               kap1 t = iota x1 /\ kap2 t = iota x2) /\
              (!n1 n2 w.
                   n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
                   w IN ring_carrier ro /\
                   (!t. t IN ts
                        ==> ?e. e IN ring_carrier ro /\
                                ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                            (ring_mul fK (iota n2) (kap2 t)) =
                                iota (ring_mul ro w e))
                   ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                       (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
              (!x v. x IN group_carrier H /\ v IN group_carrier G
                     ==> kap1 (rho x v) =
                         ring_add fK
                          (ring_mul fK (iota (rep x$1$1)) (kap1 v))
                          (ring_mul fK (iota (rep x$1$2)) (kap2 v)) /\
                         kap2 (rho x v) =
                         ring_add fK
                          (ring_mul fK (iota (rep x$2$1)) (kap1 v))
                          (ring_mul fK (iota (rep x$2$2)) (kap2 v))) /\
              (!x a b c d.
                   x IN group_carrier H /\
                   a IN ring_carrier r /\ b IN ring_carrier r /\
                   c IN ring_carrier r /\ d IN ring_carrier r /\
                   rho x b0 = group_mul G (ac a b0) (ac c b1) /\
                   rho x b1 = group_mul G (ac b b0) (ac d b1)
                   ==> iota (ring_matrix_det ro (rep x)) =
                       lam (ring_sub r (ring_mul r a d) (ring_mul r b c)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs,acts = chop_list 16 (CONJUNCTS th) in
    MP_TAC(MATCH_MP MODULE_BASIS_PAIR_LATTICE_COORDINATES
            (end_itlist CONJ hs)) THEN
    MAP_EVERY ASSUME_TAC hs THEN
    LABEL_TAC "rh" (el 0 acts) THEN LABEL_TAC "rt" (el 1 acts) THEN
    LABEL_TAC "rm" (el 2 acts) THEN LABEL_TAC "ri" (el 3 acts)) THEN
  DISCH_THEN(X_CHOOSE_THEN `kap1:B->C` (X_CHOOSE_THEN `kap2:B->C`
   (fun th ->
      let ths = CONJUNCTS th in
      LABEL_TAC "k1a" (el 0 ths) THEN LABEL_TAC "k1b" (el 1 ths) THEN
      LABEL_TAC "k1c" (el 2 ths) THEN LABEL_TAC "k2" (el 3 ths) THEN
      LABEL_TAC "k4" (el 4 ths) THEN LABEL_TAC "f5" (el 5 ths) THEN
      LABEL_TAC "km" (el 6 ths)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t:B. t IN ts ==> t IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B. t IN ts
          ==> (kap1:B->C) t IN ring_carrier fK /\
              (kap2:B->C) t IN ring_carrier fK`
  (LABEL_TAC "kt") THENL
   [X_GEN_TAC `t:B` THEN DISCH_TAC THEN USE_THEN "k1a" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?rep:A->D^2^2.
        !x. x IN group_carrier H
            ==> ring_matrix ro (rep x) /\
                (!v. v IN group_carrier G
                     ==> (kap1:B->C) ((rho:A->B->B) x v) =
                         ring_add fK
                          (ring_mul fK ((iota:D->C) (rep x$1$1)) (kap1 v))
                          (ring_mul fK (iota (rep x$1$2)) (kap2 v)) /\
                         (kap2:B->C) (rho x v) =
                         ring_add fK
                          (ring_mul fK (iota (rep x$2$1)) (kap1 v))
                          (ring_mul fK (iota (rep x$2$2)) (kap2 v))) /\
                (!a b c d.
                     a IN ring_carrier r /\ b IN ring_carrier r /\
                     c IN ring_carrier r /\ d IN ring_carrier r /\
                     rho x b0 = group_mul G ((ac:R->B->B) a b0) (ac c b1) /\
                     rho x b1 = group_mul G (ac b b0) (ac d b1)
                     ==> iota (ring_matrix_det ro (rep x)) =
                         (lam:R->C) (ring_sub r (ring_mul r a d)
                                               (ring_mul r b c)))`
  (X_CHOOSE_THEN `rep:A->D^2^2` (LABEL_TAC "rp")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "km" (MP_TAC o SPEC `(rho:A->B->B) x`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "rh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `t:B` THEN DISCH_TAC THEN USE_THEN "rt" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier H ==> ring_matrix ro ((rep:A->D^2^2) x)`
  (LABEL_TAC "rmx") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    USE_THEN "rp" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x v. x IN group_carrier H /\ v IN group_carrier G
          ==> (kap1:B->C) ((rho:A->B->B) x v) =
              ring_add fK
               (ring_mul fK ((iota:D->C) ((rep:A->D^2^2) x$1$1)) (kap1 v))
               (ring_mul fK (iota (rep x$1$2)) (kap2 v)) /\
              (kap2:B->C) (rho x v) =
              ring_add fK
               (ring_mul fK (iota (rep x$2$1)) (kap1 v))
               (ring_mul fK (iota (rep x$2$2)) (kap2 v))`
  (LABEL_TAC "k3") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `v:B`] THEN STRIP_TAC THEN
    USE_THEN "rp" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `v:B` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. x IN group_carrier H /\ y IN group_carrier H
            ==> (rep:A->D^2^2) (group_mul H x y) =
                ring_matrix_mul ro (rep x) (rep y)`
  (LABEL_TAC "mul") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul H (x:A) y IN group_carrier H` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix ro ((rep:A->D^2^2) x) /\ ring_matrix ro (rep y) /\
      ring_matrix ro (rep (group_mul H x y))`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "rmx" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
    MP_TAC(ISPECL [`ro:D ring`; `(rep:A->D^2^2) x`]
      RING_MATRIX_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ro:D ring`; `(rep:A->D^2^2) y`]
      RING_MATRIX_2_IN_CARRIER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`ro:D ring`; `fK:C ring`; `iota:D->C`; `ts:B->bool`; `kap1:B->C`;
      `kap2:B->C`] RING_FRACTION_MATRIX_UNIQUE) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(rho:A->B->B) y t IN ts` ASSUME_TAC THENL
     [USE_THEN "rt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(rho:A->B->B) y t IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "k3" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `group_mul H (x:A) y IN group_carrier H`)
            (ASSUME `(t:B) IN group_carrier G`)))]) THEN
    USE_THEN "rm" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(x:A) IN group_carrier H`)
        (CONJ (ASSUME `(y:A) IN group_carrier H`)
              (ASSUME `(t:B) IN ts`)))]) THEN
    USE_THEN "k3" (fun th -> REWRITE_TAC
     [MATCH_MP th
       (CONJ (ASSUME `(x:A) IN group_carrier H`)
             (ASSUME `(rho:A->B->B) y t IN group_carrier G`));
      MATCH_MP th
       (CONJ (ASSUME `(y:A) IN group_carrier H`)
             (ASSUME `(t:B) IN group_carrier G`))]) THEN
    MP_TAC(ISPECL [`ro:D ring`; `(rep:A->D^2^2) x`; `(rep:A->D^2^2) y`]
      RING_MATRIX_MUL_2) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    USE_THEN "kt" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    CONJ_TAC THEN JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  SUBGOAL_THEN `(rep:A->D^2^2) (group_id H) = ring_matrix_1 ro`
  (LABEL_TAC "one") THENL
   [SUBGOAL_THEN `group_id H IN group_carrier (H:A group)` ASSUME_TAC THENL
     [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_matrix ro ((rep:A->D^2^2) (group_id H))`
    ASSUME_TAC THENL
     [USE_THEN "rmx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL
     [`ro:D ring`; `fK:C ring`; `iota:D->C`; `ts:B->bool`; `kap1:B->C`;
      `kap2:B->C`] RING_FRACTION_MATRIX_UNIQUE) THEN
    ASM_REWRITE_TAC[RING_MATRIX_1] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "k3" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (CONJ (ASSUME `group_id H IN group_carrier (H:A group)`)
            (ASSUME `(t:B) IN group_carrier G`)))]) THEN
    USE_THEN "ri" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(t:B) IN ts`)]) THEN
    SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC
     [MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    USE_THEN "kt" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    CONJ_TAC THEN JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`rep:A->D^2^2`; `kap1:B->C`; `kap2:B->C`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY X_GEN_TAC [`x:A`; `a:R`; `b:R`; `c:R`; `d:R`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    USE_THEN "rp" (MP_TAC o SPEC `x:A`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o SPECL [`a:R`; `b:R`; `c:R`; `d:R`] o
      CONJUNCT2 o CONJUNCT2)] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
              IN_GENERAL_LINEAR_GROUP; GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "mul" ACCEPT_TAC] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `group_inv H (x:A) IN group_carrier H` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix ro ((rep:A->D^2^2) x) /\
    ring_matrix ro (rep (group_inv H x))`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "rmx" (fun th -> ASM_SIMP_TAC[th]); ALL_TAC] THEN
  ASM_REWRITE_TAC[ring_unit; RING_MATRIX_DET] THEN
  EXISTS_TAC `ring_matrix_det ro ((rep:A->D^2^2) (group_inv H x))` THEN
  REWRITE_TAC[RING_MATRIX_DET] THEN
  MP_TAC(ISPECL
   [`ro:D ring`; `(rep:A->D^2^2) x`; `(rep:A->D^2^2) (group_inv H x)`]
   RING_MATRIX_DET_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "mul" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (CONJ (ASSUME `(x:A) IN group_carrier H`)
          (ASSUME `group_inv H (x:A) IN group_carrier H`)))]) THEN
  SUBGOAL_THEN `group_mul H (x:A) (group_inv H x) = group_id H`
  SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_RINV]; ALL_TAC] THEN
  USE_THEN "one" (fun th -> REWRITE_TAC[th; RING_MATRIX_DET_1]));;

(* ------------------------------------------------------------------------- *)
(* An endomorphism f with matrix m in the coordinates that moves every t of  *)
(* ts by w times an element of ts (in the coordinates) has m = 1 modulo w.   *)
(* ------------------------------------------------------------------------- *)

let RING_FRACTION_MATRIX_CONGRUENT_1 = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) (ts:B->bool) (kap1:B->C) (kap2:B->C)
    (f:B->B) (m:D^2^2) w.
        ring_homomorphism (ro,fK) iota /\
        (!t. t IN ts
             ==> ?x1 x2. x1 IN ring_carrier ro /\ x2 IN ring_carrier ro /\
                         kap1 t = iota x1 /\ kap2 t = iota x2) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        ring_matrix ro m /\ w IN ring_carrier ro /\
        (!t. t IN ts
             ==> kap1 (f t) =
                 ring_add fK (ring_mul fK (iota (m$1$1)) (kap1 t))
                             (ring_mul fK (iota (m$1$2)) (kap2 t)) /\
                 kap2 (f t) =
                 ring_add fK (ring_mul fK (iota (m$2$1)) (kap1 t))
                             (ring_mul fK (iota (m$2$2)) (kap2 t))) /\
        (!t. t IN ts
             ==> ?t'. t' IN ts /\
                      kap1 (f t) =
                      ring_add fK (kap1 t) (ring_mul fK (iota w) (kap1 t')) /\
                      kap2 (f t) =
                      ring_add fK (kap2 t) (ring_mul fK (iota w) (kap2 t')))
        ==> (?e. e IN ring_carrier ro /\
                 m$1$1 = ring_add ro (ring_1 ro) (ring_mul ro w e)) /\
            (?e. e IN ring_carrier ro /\ m$1$2 = ring_mul ro w e) /\
            (?e. e IN ring_carrier ro /\ m$2$1 = ring_mul ro w e) /\
            (?e. e IN ring_carrier ro /\
                 m$2$2 = ring_add ro (ring_1 ro) (ring_mul ro w e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING_MATRIX_2_IN_CARRIER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "k4")
   (CONJUNCTS_THEN2 (LABEL_TAC "f5") (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "km")
       (LABEL_TAC "cg"))))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:B. t IN ts
          ==> (kap1:B->C) t IN ring_carrier fK /\
              (kap2:B->C) t IN ring_carrier fK`
  (LABEL_TAC "kt") THENL
   [X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "k4" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `x1:D` (X_CHOOSE_THEN `x2:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC))))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "f5" (MP_TAC o SPECL
   [`ring_sub ro ((m:D^2^2)$1$1) (ring_1 ro)`; `(m:D^2^2)$1$2`; `w:D`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "cg" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t':B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c1") (K ALL_TAC)))) THEN
    USE_THEN "k4" (MP_TAC o SPEC `t':B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:D` (X_CHOOSE_THEN `y2:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ye") (K ALL_TAC)))))) THEN
    USE_THEN "kt" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    EXISTS_TAC `y1:D` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_1;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    USE_THEN "km" (MP_TAC o CONJUNCT1 o
      C MATCH_MP (ASSUME `(t:B) IN ts`)) THEN
    REMOVE_THEN "c1" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "ye" (fun th -> REWRITE_TAC[th]) THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `e11:D` STRIP_ASSUME_TAC) (LABEL_TAC "r12")) THEN
  USE_THEN "f5" (MP_TAC o SPECL
   [`(m:D^2^2)$2$1`; `ring_sub ro ((m:D^2^2)$2$2) (ring_1 ro)`; `w:D`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_1] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "cg" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t':B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "c2")))) THEN
    USE_THEN "k4" (MP_TAC o SPEC `t':B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y1:D` (X_CHOOSE_THEN `y2:D`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "ye")))))) THEN
    USE_THEN "kt" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    EXISTS_TAC `y2:D` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_1;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    USE_THEN "km" (MP_TAC o CONJUNCT2 o
      C MATCH_MP (ASSUME `(t:B) IN ts`)) THEN
    REMOVE_THEN "c2" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "ye" (fun th -> REWRITE_TAC[th]) THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (LABEL_TAC "r21") (X_CHOOSE_THEN `e22:D` STRIP_ASSUME_TAC)) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `e11:D` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_sub ro ((m:D^2^2)$1$1) (ring_1 ro) = ring_mul ro w e11` THEN
    JFP_RING_TAC `ro:D ring` [];
    USE_THEN "r12" ACCEPT_TAC;
    USE_THEN "r21" ACCEPT_TAC;
    EXISTS_TAC `e22:D` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ring_sub ro ((m:D^2^2)$2$2) (ring_1 ro) = ring_mul ro w e22` THEN
    JFP_RING_TAC `ro:D ring` []]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism f of ts with matrix m in the coordinates that satisfies   *)
(* a quadratic relation c2 f^2 - a f + e = 0 on ts, where c2 is the inverse  *)
(* of d in fK and the determinant of m is d e, nonzero: the trace of m is    *)
(* d a (Cayley-Hamilton for m, and ro is an integral domain).                *)
(* ------------------------------------------------------------------------- *)

let RING_FRACTION_MATRIX_TRACE_QUADRATIC = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) (ts:B->bool) (kap1:B->C) (kap2:B->C)
    (f:B->B) (m:D^2^2) c2 d a e.
        integral_domain ro /\ ring_homomorphism (ro,fK) iota /\
        (!t. t IN ts
             ==> kap1 t IN ring_carrier fK /\ kap2 t IN ring_carrier fK) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        ring_matrix ro m /\ ~(ring_matrix_det ro m = ring_0 ro) /\
        (!t. t IN ts ==> f t IN ts) /\
        (!t. t IN ts
             ==> kap1 (f t) =
                 ring_add fK (ring_mul fK (iota (m$1$1)) (kap1 t))
                             (ring_mul fK (iota (m$1$2)) (kap2 t)) /\
                 kap2 (f t) =
                 ring_add fK (ring_mul fK (iota (m$2$1)) (kap1 t))
                             (ring_mul fK (iota (m$2$2)) (kap2 t))) /\
        c2 IN ring_carrier fK /\ d IN ring_carrier ro /\
        a IN ring_carrier ro /\ e IN ring_carrier ro /\
        ring_mul fK c2 (iota d) = ring_1 fK /\
        (!t. t IN ts
             ==> ring_add fK (ring_mul fK c2 (kap1 (f (f t))))
                             (ring_mul fK (iota e) (kap1 t)) =
                 ring_mul fK (iota a) (kap1 (f t)) /\
                 ring_add fK (ring_mul fK c2 (kap2 (f (f t))))
                             (ring_mul fK (iota e) (kap2 t)) =
                 ring_mul fK (iota a) (kap2 (f t))) /\
        ring_matrix_det ro m = ring_mul ro d e
        ==> ring_matrix_trace ro m = ring_mul ro d a`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kt") (CONJUNCTS_THEN2 (LABEL_TAC "f5")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "ft") (CONJUNCTS_THEN2 (LABEL_TAC "km")
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 (LABEL_TAC "qr")
                 ASSUME_TAC)))))))))))))) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ro:D ring`; `m:D^2^2`] RING_MATRIX_2_IN_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ro:D ring`; `m:D^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr") (LABEL_TAC "dt")) THEN
  SUBGOAL_THEN
   `ring_sub ro (ring_matrix_trace ro (m:D^2^2)) (ring_mul ro d a) =
    ring_0 ro`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL; RING_MATRIX_TRACE_IN_CARRIER]] THEN
  SUBGOAL_THEN
   `ring_sub ro (ring_matrix_trace ro (m:D^2^2)) (ring_mul ro d a) IN
    ring_carrier ro`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iota:D->C)
      (ring_sub ro (ring_matrix_trace ro (m:D^2^2)) (ring_mul ro d a)) =
    ring_sub fK (ring_add fK (iota (m$1$1)) (iota (m$2$2)))
                (ring_mul fK (iota d) (iota a))`
  (LABEL_TAC "itu") THENL
   [USE_THEN "tr" (fun th -> REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub fK (ring_mul fK ((iota:D->C) ((m:D^2^2)$1$1)) (iota (m$2$2)))
                (ring_mul fK (iota (m$1$2)) (iota (m$2$1))) =
    ring_mul fK (iota d) (iota e)`
  (LABEL_TAC "idt") THENL
   [ASM_SIMP_TAC[RING_MUL;
      GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`));
      GSYM(MATCH_MP RING_HOMOMORPHISM_SUB
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`))] THEN
    AP_TERM_TAC THEN USE_THEN "dt" (SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tu = ring_sub ro (ring_matrix_trace ro (m:D^2^2)) (ring_mul ro d a)` THEN
  USE_THEN "f5" (MP_TAC o SPECL
   [`ring_mul ro tu ((m:D^2^2)$1$1)`; `ring_mul ro tu ((m:D^2^2)$1$2)`;
    `ring_0 ro:D`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_0] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 ro:D` THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO;
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    USE_THEN "itu" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ft" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    USE_THEN "kt" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    USE_THEN "qr" (MP_TAC o C MATCH_MP (ASSUME `(t:B) IN ts`)) THEN
    USE_THEN "km" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(f:B->B) t IN ts`)]) THEN
    USE_THEN "km" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(t:B) IN ts`)]) THEN
    UNDISCH_TAC `ring_mul fK c2 ((iota:D->C) d) = ring_1 fK` THEN
    USE_THEN "idt" MP_TAC THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g11:D` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `g12:D` STRIP_ASSUME_TAC)) THEN
  USE_THEN "f5" (MP_TAC o SPECL
   [`ring_mul ro tu ((m:D^2^2)$2$1)`; `ring_mul ro tu ((m:D^2^2)$2$2)`;
    `ring_0 ro:D`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL; RING_0] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    EXISTS_TAC `ring_0 ro:D` THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_LZERO;
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    USE_THEN "itu" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "ft" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    USE_THEN "kt" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN ts`))) THEN
    USE_THEN "qr" (MP_TAC o C MATCH_MP (ASSUME `(t:B) IN ts`)) THEN
    USE_THEN "km" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(f:B->B) t IN ts`)]) THEN
    USE_THEN "km" (fun th ->
      REWRITE_TAC[MATCH_MP th (ASSUME `(t:B) IN ts`)]) THEN
    UNDISCH_TAC `ring_mul fK c2 ((iota:D->C) d) = ring_1 fK` THEN
    USE_THEN "idt" MP_TAC THEN
    JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g21:D` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `g22:D` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `~(ring_matrix_det ro (m:D^2^2) = ring_0 ro)` THEN
  USE_THEN "dt" (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC
   `ring_mul ro tu ((m:D^2^2)$1$1) = ring_mul ro (ring_0 ro) g11` THEN
  UNDISCH_TAC
   `ring_mul ro tu ((m:D^2^2)$1$2) = ring_mul ro (ring_0 ro) g12` THEN
  UNDISCH_TAC
   `ring_mul ro tu ((m:D^2^2)$2$1) = ring_mul ro (ring_0 ro) g21` THEN
  UNDISCH_TAC
   `ring_mul ro tu ((m:D^2^2)$2$2) = ring_mul ro (ring_0 ro) g22` THEN
  JFP_DOMAIN_TAC `ro:D ring` []);;

(* ------------------------------------------------------------------------- *)
(* Bounded denominators. Finitely many elements of fK have a common          *)
(* denominator in ro; hence so have the coordinates, pushed forward by lam,  *)
(* of a subgroup ts of the module that is generated by a finite set gs       *)
(* under a set sc of scalars with lam s in ro.                               *)
(* ------------------------------------------------------------------------- *)

let RING_FRACTION_COMMON_DENOMINATOR = prove
 (`!(ro:D ring) (fK:C ring) (iota:D->C) (k0:B->C) (k1:B->C) gs.
        field_of_fractions (ro,fK) iota /\ FINITE gs /\
        (!t. t IN gs ==> k0 t IN ring_carrier fK /\ k1 t IN ring_carrier fK)
        ==> ?dl. dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
                 !t. t IN gs
                     ==> ?z0 z1. z0 IN ring_carrier ro /\
                                 z1 IN ring_carrier ro /\
                                 ring_mul fK (iota dl) (k0 t) = iota z0 /\
                                 ring_mul fK (iota dl) (k1 t) = iota z1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`gs:B->bool`,`gs:B->bool`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `ring_1 ro:D` THEN
    REWRITE_TAC[RING_1; NOT_IN_EMPTY] THEN
    UNDISCH_TAC `integral_domain (ro:D ring)` THEN
    SIMP_TAC[integral_domain];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `gs:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") (K ALL_TAC)) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "cr")) THEN
  USE_THEN "cr" (fun th ->
    USE_THEN "ih" (fun ih -> MP_TAC(MATCH_MP ih th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:D` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "old")))) THEN
  UNDISCH_TAC `field_of_fractions (ro:D ring,fK:C ring) iota` THEN
  REWRITE_TAC[field_of_fractions] THEN
  DISCH_THEN(LABEL_TAC "fr" o CONJUNCT2 o CONJUNCT2) THEN
  USE_THEN "fr" (MP_TAC o SPEC `(k0:B->C) x`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:D` (X_CHOOSE_THEN `b:D`
    STRIP_ASSUME_TAC)) THEN
  USE_THEN "fr" (MP_TAC o SPEC `(k1:B->C) x`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a':D` (X_CHOOSE_THEN `b':D`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ring_mul ro dl (ring_mul ro (b:D) b')` THEN
  ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
   [UNDISCH_TAC `~(dl:D = ring_0 ro)` THEN
    UNDISCH_TAC `~(b:D = ring_0 ro)` THEN
    UNDISCH_TAC `~(b':D = ring_0 ro)` THEN
    JFP_DOMAIN_TAC `ro:D ring` [];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`ring_mul ro dl (ring_mul ro (b':D) a)`;
      `ring_mul ro dl (ring_mul ro (b:D) a')`] THEN
    ASM_SIMP_TAC[RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_mul fK ((iota:D->C) b) (k0 (x:B)) = iota (a:D)` THEN
      JFP_RING_TAC `fK:C ring` [];
      UNDISCH_TAC
       `ring_mul fK ((iota:D->C) b') (k1 (x:B)) = iota (a':D)` THEN
      JFP_RING_TAC `fK:C ring` []];
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "old" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:D` (X_CHOOSE_THEN `z1:D`
      STRIP_ASSUME_TAC)) THEN
    USE_THEN "cr" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(t:B) IN gs`))) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul ro (ring_mul ro (b:D) b') z0`;
      `ring_mul ro (ring_mul ro (b:D) b') z1`] THEN
    ASM_SIMP_TAC[RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) (k0 (t:B)) = iota (z0:D)` THEN
      JFP_RING_TAC `fK:C ring` [];
      UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) (k1 (t:B)) = iota (z1:D)` THEN
      JFP_RING_TAC `fK:C ring` []]]);;

let MODULE_BASIS_PAIR_BOUNDED_DENOMINATORS = prove
 (`!(r:R ring) (G:B group) (ac:R->B->B) (ro:D ring) (fK:C ring)
    (iota:D->C) (lam:R->C) (ts:B->bool) sc gs b0 b1.
        field_of_fractions (ro,fK) iota /\
        ring_homomorphism (r,fK) lam /\
        module r (G,ac) /\ module_basis r (G,ac) {b0,b1} /\ ~(b0 = b1) /\
        ts subgroup_of G /\ FINITE gs /\ gs SUBSET ts /\
        sc SUBSET ring_carrier r /\
        (!s. s IN sc ==> ?c. c IN ring_carrier ro /\ lam s = iota c) /\
        (!s x. s IN sc /\ x IN ts ==> ac s x IN ts) /\
        (!U. gs SUBSET U /\ U SUBSET ts /\ group_id G IN U /\
             (!x y. x IN U /\ y IN U ==> group_mul G x y IN U) /\
             (!x. x IN U ==> group_inv G x IN U) /\
             (!s x. s IN sc /\ x IN U ==> ac s x IN U)
             ==> ts SUBSET U)
        ==> ?dl. dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
                 !x0 x1. x0 IN ring_carrier r /\ x1 IN ring_carrier r /\
                         group_mul G (ac x0 b0) (ac x1 b1) IN ts
                         ==> ?z0 z1. z0 IN ring_carrier ro /\
                                     z1 IN ring_carrier ro /\
                                     ring_mul fK (iota dl) (lam x0) =
                                     iota z0 /\
                                     ring_mul fK (iota dl) (lam x1) =
                                     iota z1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 9 ths)) THEN
    LABEL_TAC "scl" (el 9 ths) THEN LABEL_TAC "scts" (el 10 ths) THEN
    LABEL_TAC "min" (el 11 ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier ro ==> (iota:D->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `ro:D ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier r ==> (lam:R->C) x IN ring_carrier fK`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC `r:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `!t:B. t IN ts ==> t IN group_carrier G` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!s:R. s IN sc ==> s IN ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `!t:B. t IN gs ==> t IN ts` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`]
    MODULE_BASIS_PAIR_COORDINATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:B->R` (X_CHOOSE_THEN `c1:B->R`
   (CONJUNCTS_THEN2 (LABEL_TAC "co") (LABEL_TAC "ev")))) THEN
  MP_TAC(ISPECL
   [`r:R ring`; `G:B group`; `ac:R->B->B`; `b0:B`; `b1:B`;
    `c0:B->R`; `c1:B->R`] MODULE_BASIS_PAIR_COORDINATES_LINEAR) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cadd") (LABEL_TAC "csm")) THEN
  SUBGOAL_THEN
   `!y:B. y IN group_carrier G
          ==> (c0:B->R) y IN ring_carrier r /\ c1 y IN ring_carrier r /\
              (lam:R->C) (c0 y) IN ring_carrier fK /\
              lam (c1 y) IN ring_carrier fK`
  (LABEL_TAC "kc") THENL
   [X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    USE_THEN "co" (MP_TAC o SPEC `y:B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:D ring`; `fK:C ring`; `iota:D->C`; `\t:B. (lam:R->C) (c0 t)`;
    `\t:B. (lam:R->C) (c1 t)`; `gs:B->bool`]
   RING_FRACTION_COMMON_DENOMINATOR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:B` THEN DISCH_TAC THEN
    USE_THEN "kc" (MP_TAC o SPEC `t:B`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:D` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dg")))) THEN
  EXISTS_TAC `dl:D` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(c0:B->R) (group_id G) = ring_0 r /\ (c1:B->R) (group_id G) = ring_0 r`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "ev" (MP_TAC o SPECL [`ring_0 r:R`; `ring_0 r:R`]) THEN
    SUBGOAL_THEN
     `group_mul G ((ac:R->B->B) (ring_0 r) b0) (ac (ring_0 r) b1) =
      group_id G`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC
       [MATCH_MP MODULE_0_SMUL th; GROUP_MUL_LID; GROUP_ID]);
      REWRITE_TAC[RING_0]];
    ALL_TAC] THEN
  ABBREV_TAC
   `uu = {t:B | t IN ts /\
                ?z0 z1. z0 IN ring_carrier ro /\ z1 IN ring_carrier ro /\
                        ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c0 t)) =
                        iota z0 /\
                        ring_mul fK (iota dl) (lam (c1 t)) = iota z1}` THEN
  SUBGOAL_THEN `(gs:B->bool) SUBSET uu` ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `t:B` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; USE_THEN "dg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(uu:B->bool) SUBSET ts` ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id G IN (uu:B->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`ring_0 ro:D`; `ring_0 ro:D`] THEN
    ASM_SIMP_TAC[RING_0; RING_MUL_RZERO;
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`);
      MATCH_MP RING_HOMOMORPHISM_0
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN uu /\ y IN uu ==> group_mul G x y IN uu`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `zx0:D`
       (X_CHOOSE_THEN `zx1:D` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `zy0:D`
       (X_CHOOSE_THEN `zy1:D` STRIP_ASSUME_TAC)))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ (y:B) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "kc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN group_carrier G`)) THEN
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(y:B) IN group_carrier G`))) THEN
    USE_THEN "cadd" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(x:B) IN group_carrier G`)
            (ASSUME `(y:B) IN group_carrier G`))]) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_add ro (zx0:D) zy0`; `ring_add ro (zx1:D) zy1`] THEN
    ASM_SIMP_TAC[RING_ADD;
      MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`);
      MATCH_MP RING_HOMOMORPHISM_ADD
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c0 (x:B))) =
        iota (zx0:D)` THEN
      UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c0 (y:B))) =
        iota (zy0:D)` THEN
      JFP_RING_TAC `fK:C ring` [];
      UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c1 (x:B))) =
        iota (zx1:D)` THEN
      UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c1 (y:B))) =
        iota (zy1:D)` THEN
      JFP_RING_TAC `fK:C ring` []];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_neg r (ring_1 r:R) IN ring_carrier r` ASSUME_TAC THENL
   [SIMP_TAC[RING_NEG; RING_1]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN uu ==> group_inv G x IN uu` ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `zx0:D`
     (X_CHOOSE_THEN `zx1:D` STRIP_ASSUME_TAC))) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "kc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN group_carrier G`))) THEN
    SUBGOAL_THEN
     `group_inv G (x:B) = (ac:R->B->B) (ring_neg r (ring_1 r)) x`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC
       [MATCH_MP MODULE_NEG_SMUL th; MATCH_MP MODULE_1_SMUL th; RING_1]);
      ALL_TAC] THEN
    USE_THEN "csm" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `ring_neg r (ring_1 r:R) IN ring_carrier r`)
            (ASSUME `(x:B) IN group_carrier G`))]) THEN
    MAP_EVERY EXISTS_TAC [`ring_neg ro (zx0:D)`; `ring_neg ro (zx1:D)`] THEN
    ASM_SIMP_TAC[RING_NEG; RING_1;
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`);
      MATCH_MP RING_HOMOMORPHISM_NEG
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`);
      MATCH_MP RING_HOMOMORPHISM_1
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`);
      MATCH_MP RING_HOMOMORPHISM_NEG
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c0 (x:B))) =
        iota (zx0:D)` THEN
      JFP_RING_TAC `fK:C ring` [];
      UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c1 (x:B))) =
        iota (zx1:D)` THEN
      JFP_RING_TAC `fK:C ring` []];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s (x:B). s IN sc /\ x IN uu ==> (ac:R->B->B) s x IN uu`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`s:R`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `zx0:D` (X_CHOOSE_THEN `zx1:D` STRIP_ASSUME_TAC)))) THEN
    CONJ_TAC THENL
     [USE_THEN "scts" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G /\ (s:R) IN ring_carrier r`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    USE_THEN "kc" (fun th ->
      STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:B) IN group_carrier G`))) THEN
    USE_THEN "scl" (MP_TAC o SPEC `s:R`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `cs:D` STRIP_ASSUME_TAC) THEN
    USE_THEN "csm" (fun th -> REWRITE_TAC[MATCH_MP th
      (CONJ (ASSUME `(s:R) IN ring_carrier r`)
            (ASSUME `(x:B) IN group_carrier G`))]) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_mul ro (cs:D) zx0`; `ring_mul ro (cs:D) zx1`] THEN
    ASM_SIMP_TAC[RING_MUL;
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (r:R ring,fK:C ring) lam`);
      MATCH_MP RING_HOMOMORPHISM_MUL
       (ASSUME `ring_homomorphism (ro:D ring,fK:C ring) iota`)] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c0 (x:B))) =
        iota (zx0:D)` THEN
      JFP_RING_TAC `fK:C ring` [];
      UNDISCH_TAC
       `ring_mul fK ((iota:D->C) dl) ((lam:R->C) (c1 (x:B))) =
        iota (zx1:D)` THEN
      JFP_RING_TAC `fK:C ring` []];
    ALL_TAC] THEN
  USE_THEN "min" (MP_TAC o SPEC `uu:B->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "all") THEN
  MAP_EVERY X_GEN_TAC [`x0:R`; `x1:R`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  USE_THEN "all" (MP_TAC o SPEC
   `group_mul G ((ac:R->B->B) x0 b0) (ac x1 b1)`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "ev" (fun th -> SIMP_TAC[MATCH_MP th
    (CONJ (ASSUME `(x0:R) IN ring_carrier r`)
          (ASSUME `(x1:R) IN ring_carrier r`))]));;

(* ========================================================================= *)
(* PART 2. The Tate module of J_1(M) as a lattice in its rational Tate       *)
(* module, and the representation of the Galois group on it.                 *)
(* ========================================================================= *)

new_type_abbrev("jfp_tate",
 `:num->((((1->num)->B)#((1->num)->B)->bool)->bool)frag->bool`);;

(* ------------------------------------------------------------------------- *)
(* A finitely generated Tate module: a finite set of generators such that    *)
(* a subset containing them that is closed under the group operations and    *)
(* the action of the p-adic integers is everything.                          *)
(* ------------------------------------------------------------------------- *)

let JFP_TATE_GENERATORS = prove
 (`!(G:A group) p.
        finitely_generated_module (padic_integer_ring p)
          (tate_module G p,tate_module_smul G p)
        ==> ?gs. FINITE gs /\ gs SUBSET group_carrier(tate_module G p) /\
                 !U. gs SUBSET U /\
                     U SUBSET group_carrier(tate_module G p) /\
                     group_id (FST(rational_tate_module G p)) IN U /\
                     (!x y. x IN U /\ y IN U
                            ==> group_mul (FST(rational_tate_module G p))
                                  x y IN U) /\
                     (!x. x IN U
                          ==> group_inv (FST(rational_tate_module G p))
                                x IN U) /\
                     (!a x. a IN ring_carrier(padic_integer_ring p) /\
                            x IN U
                            ==> tate_module_smul G p a x IN U)
                     ==> group_carrier(tate_module G p) SUBSET U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finitely_generated_module] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `gs:(num->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "span"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `U:(num->A)->bool` THEN STRIP_TAC THEN
  USE_THEN "span" (SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [REWRITE_TAC[submodule; subgroup_of; TATE_MODULE_RATIONAL_OPS] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `gs:(num->A)->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois group preserves the Tate module of J_1(M).                     *)
(* ------------------------------------------------------------------------- *)

let JFP_GALOIS_TATE_MODULE = prove
 (`!(k:B ring) (h:real->B) M p sg t.
        field k /\ ring_homomorphism(rational_field,k) h /\
        sg IN group_carrier(galois_group (rational_field,k) h) /\
        t IN group_carrier(tate_module (jone k h M) p)
        ==> rational_galois_rep
             (\sg. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) sg)))) sg t IN
            group_carrier(tate_module (jone k h M) p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] ABELIAN_GROUP_JONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    JONE_GALOIS_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = IMAGE (frag_extend (frag_of o
          IMAGE (laurent_coeffmap (k:B ring,k) sg)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier (jone (k:B ring) h M)
         ==> f x IN group_carrier (jone k h M)) /\
    f (group_id (jone k h M)) = group_id (jone (k:B ring) h M)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (jone (k:B ring) h M,jone k h M) f` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(t:jfp_tate) IN group_carrier(tate_module (jone (k:B ring) h M) p)` THEN
  ASM_SIMP_TAC[IN_TATE_MODULE; rational_galois_rep] THEN
  DISCH_THEN(LABEL_TAC "tt") THEN X_GEN_TAC `n:num` THEN
  USE_THEN "tt" (STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  USE_THEN "tt" (ASSUME_TAC o CONJUNCT1 o SPEC `SUC n`) THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[GSYM(MATCH_MP GROUP_HOMOMORPHISM_POW th)]));;

(* ------------------------------------------------------------------------- *)
(* Congruence. For every n there is a finite set of elements of k such that  *)
(* an element of the Galois group that fixes them moves every t of the Tate  *)
(* module of J_1(M) by the p^n-th power of an element of the Tate module:    *)
(* it fixes the n-th components of finitely many generators, hence of all.   *)
(* ------------------------------------------------------------------------- *)

let JFP_TATE_CONGRUENCE = prove
 (`!(k:B ring) (h:real->B) M p n.
        algebraically_closed_field k /\
        ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\ prime p
        ==> ?s. FINITE s /\ s SUBSET ring_carrier k /\
                !sg. sg IN group_carrier(galois_group (rational_field,k) h) /\
                     (!x. x IN s ==> sg x = x)
                     ==> !t. t IN group_carrier(tate_module (jone k h M) p)
                             ==> ?t'. t' IN group_carrier
                                             (tate_module (jone k h M) p) /\
                                      group_mul
                                       (FST(rational_tate_module
                                              (jone k h M) p)) t
                                       (group_pow
                                         (FST(rational_tate_module
                                                (jone k h M) p))
                                         t' (p EXP n)) =
                                      rational_galois_rep
                                       (\sg. IMAGE (frag_extend (frag_of o
                                               IMAGE (laurent_coeffmap
                                                        (k,k) sg)))) sg t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] ABELIAN_GROUP_JONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    MODULE_FINITE_PADIC_INT_TATE_MODULE_JONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP JFP_TATE_GENERATORS) THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:jfp_tate->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "min")))) THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`]
    TATE_MODULE_SUBGROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:jfp_tate. t IN group_carrier(tate_module (jone (k:B ring) h M) p)
                 ==> t IN group_carrier
                           (FST(rational_tate_module (jone k h M) p))`
  (LABEL_TAC "tv") THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:jfp_tate. t IN group_carrier(tate_module (jone (k:B ring) h M) p)
                 ==> t (n:num) IN group_carrier(jone k h M)`
  (LABEL_TAC "tn") THENL
   [ASM_SIMP_TAC[IN_TATE_MODULE] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!t:jfp_tate. t IN gs
                             ==> t IN group_carrier
                                       (tate_module (jone (k:B ring) h M) p)`
  (LABEL_TAC "gt") THENL [ASM_REWRITE_TAC[GSYM SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?fs. !t:jfp_tate.
           t IN gs
           ==> FINITE (fs t:B->bool) /\ fs t SUBSET ring_carrier k /\
               !sg. ring_automorphism k sg /\ (!c. c IN fs t ==> sg c = c)
                    ==> IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) (t (n:num)) =
                        t n`
  (X_CHOOSE_THEN `fs:jfp_tate->B->bool` (LABEL_TAC "fs")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
      JONE_FINITE_FIXING) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "tn" MATCH_MP_TAC THEN
    USE_THEN "gt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `UNIONS (IMAGE (fs:jfp_tate->B->bool) gs)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN
    USE_THEN "fs" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `sg:B->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fixs")) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GALOIS_GROUP_RING_AUTOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `sg:B->B`]
    JONE_GALOIS_GROUP_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `f = IMAGE (frag_extend (frag_of o
          IMAGE (laurent_coeffmap (k:B ring,k) sg)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN group_carrier (jone (k:B ring) h M)
         ==> f x IN group_carrier (jone k h M)) /\
    f (group_id (jone k h M)) = group_id (jone (k:B ring) h M)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `group_homomorphism (jone (k:B ring) h M,jone k h M) f` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `uu = {t:jfp_tate |
          t IN group_carrier(tate_module (jone (k:B ring) h M) p) /\
          f (t (n:num)) = t n}` THEN
  SUBGOAL_THEN `(gs:jfp_tate->bool) SUBSET uu` ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN CONJ_TAC THENL
     [USE_THEN "gt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "f" THEN
    USE_THEN "fs" (MP_TAC o SPEC `t:jfp_tate`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `c:B` THEN DISCH_TAC THEN USE_THEN "fixs" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
    EXISTS_TAC `t:jfp_tate` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(uu:jfp_tate->bool) SUBSET
    group_carrier(tate_module (jone (k:B ring) h M) p)`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id (FST(rational_tate_module (jone (k:B ring) h M) p)) IN
    (uu:jfp_tate->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:jfp_tate.
        x IN uu /\ y IN uu
        ==> group_mul (FST(rational_tate_module (jone (k:B ring) h M) p))
              x y IN uu`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RATIONAL_TATE_MODULE_MUL_ID] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_MUL th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:jfp_tate.
        x IN uu
        ==> group_inv (FST(rational_tate_module (jone (k:B ring) h M) p))
              x IN uu`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM TATE_MODULE_RATIONAL_OPS; TATE_MODULE_INV] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_INV th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a (x:jfp_tate).
        a IN ring_carrier(padic_integer_ring p) /\ x IN uu
        ==> tate_module_smul (jone (k:B ring) h M) p a x IN uu`
  ASSUME_TAC THENL
   [EXPAND_TAC "uu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TATE_MODULE_SMUL THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[tate_module_smul] THEN
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_POW th]);
    ALL_TAC] THEN
  USE_THEN "min" (MP_TAC o SPEC `uu:jfp_tate->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "uu" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "all") THEN
  X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
  MATCH_MP_TAC RATIONAL_TATE_MODULE_SAME_COMPONENT THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "tv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "tv" MATCH_MP_TAC THEN
    MATCH_MP_TAC JFP_GALOIS_TATE_MODULE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[rational_galois_rep] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN
    USE_THEN "all" (MP_TAC o SPEC `t:jfp_tate`) THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A function on a module that is semilinear over a ring homomorphism lam    *)
(* vanishes at the identity and commutes with inverses (general).            *)
(* ------------------------------------------------------------------------- *)

let MODULE_SEMILINEAR_ID_INV = prove
 (`!(r:R ring) (G:B group) (ac:R->B->B) (fK:C ring) (lam:R->C) (kf:B->C).
        module r (G,ac) /\ ring_homomorphism (r,fK) lam /\
        (!v. v IN group_carrier G ==> kf v IN ring_carrier fK) /\
        (!s v. s IN ring_carrier r /\ v IN group_carrier G
               ==> kf (ac s v) = ring_mul fK (lam s) (kf v))
        ==> kf (group_id G) = ring_0 fK /\
            !v. v IN group_carrier G
                ==> kf (group_inv G v) = ring_neg fK (kf v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "kc") (LABEL_TAC "ks")))) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `group_id G = (ac:R->B->B) (ring_0 r) (group_id G)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])
    THENL
     [FIRST_ASSUM(fun th ->
        SIMP_TAC[MATCH_MP MODULE_0_SMUL th; GROUP_ID]);
      ALL_TAC] THEN
    USE_THEN "ks" (fun th -> SIMP_TAC[th; RING_0; GROUP_ID]) THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0 th]) THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN USE_THEN "kc" MATCH_MP_TAC THEN
    REWRITE_TAC[GROUP_ID];
    X_GEN_TAC `v:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_inv G (v:B) = (ac:R->B->B) (ring_neg r (ring_1 r)) v`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th -> ASM_SIMP_TAC
       [MATCH_MP MODULE_NEG_SMUL th; MATCH_MP MODULE_1_SMUL th; RING_1]);
      ALL_TAC] THEN
    USE_THEN "ks" (fun th -> ASM_SIMP_TAC[th; RING_NEG; RING_1]) THEN
    FIRST_ASSUM(fun th -> SIMP_TAC
     [MATCH_MP RING_HOMOMORPHISM_NEG th; MATCH_MP RING_HOMOMORPHISM_1 th;
      RING_1]) THEN
    USE_THEN "kc" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME `(v:B) IN group_carrier G`))) THEN
    JFP_RING_TAC `fK:C ring` []]);;

(* ------------------------------------------------------------------------- *)
(* The Tate module of J_1(M) in a basis b0, b1 of the rational Tate module   *)
(* over the rational Hecke algebra hk, for a ring homomorphism lam of hk     *)
(* into fK that is iota o i0 on the p-adic integers: the coordinates of its  *)
(* elements have bounded denominators under lam (it is finitely generated    *)
(* over the p-adic integers), and it contains p^n b0 and p^n b1 for large n. *)
(* ------------------------------------------------------------------------- *)

let JFP_LATTICE_SETTING = prove
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C) M p i0 lam
    (b0:jfp_tate) b1.
        algebraically_closed_field k /\
        ring_homomorphism(rational_field,k) h /\ ~(M = 0) /\ prime p /\
        ring_char ro = 0 /\ field_of_fractions (ro,fK) iota /\
        ring_homomorphism (padic_integer_ring p,ro) i0 /\
        ring_homomorphism
         (rational_hecke_algebra_one (jone k h M) p
            (hecke_module_one_bar k h M),fK) lam /\
        (!z. z IN ring_carrier(padic_integer_ring p)
             ==> lam (RESTRICTION
                       (group_carrier(FST(rational_tate_module
                                            (jone k h M) p)))
                       (SND(rational_tate_module (jone k h M) p)
                          (padic_integer_inclusion p z))) =
                 iota (i0 z)) /\
        ~(b0 = b1) /\
        module_basis
         (rational_hecke_algebra_one (jone k h M) p
            (hecke_module_one_bar k h M))
         (FST(rational_tate_module (jone k h M) p),(\t y. t y)) {b0,b1}
        ==> (?dl. dl IN ring_carrier ro /\ ~(dl = ring_0 ro) /\
                  !x0 x1.
                      x0 IN ring_carrier
                             (rational_hecke_algebra_one (jone k h M) p
                                (hecke_module_one_bar k h M)) /\
                      x1 IN ring_carrier
                             (rational_hecke_algebra_one (jone k h M) p
                                (hecke_module_one_bar k h M)) /\
                      group_mul (FST(rational_tate_module (jone k h M) p))
                        (x0 b0) (x1 b1) IN
                      group_carrier(tate_module (jone k h M) p)
                      ==> ?z0 z1. z0 IN ring_carrier ro /\
                                  z1 IN ring_carrier ro /\
                                  ring_mul fK (iota dl) (lam x0) = iota z0 /\
                                  ring_mul fK (iota dl) (lam x1) = iota z1) /\
            (?s0 s1.
                s0 IN ring_carrier
                       (rational_hecke_algebra_one (jone k h M) p
                          (hecke_module_one_bar k h M)) /\
                s1 IN ring_carrier
                       (rational_hecke_algebra_one (jone k h M) p
                          (hecke_module_one_bar k h M)) /\
                ~(lam s0 = ring_0 fK) /\ ~(lam s1 = ring_0 fK) /\
                s0 b0 IN group_carrier(tate_module (jone k h M) p) /\
                s1 b1 IN group_carrier(tate_module (jone k h M) p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 8 ths)) THEN
    LABEL_TAC "cmp" (el 8 ths) THEN
    MAP_EVERY ASSUME_TAC (snd(chop_list 9 ths))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] ABELIAN_GROUP_JONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    MODULE_HECKE_MODULE_ONE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`]
   RATIONAL_HECKE_ALGEBRA_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(last(CONJUNCTS th)) THEN
    LABEL_TAC "scal" (el 6 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`]
   RATIONAL_HECKE_ALGEBRA_ONE_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "num" o el 7 o CONJUNCTS) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    MODULE_FINITE_PADIC_INT_TATE_MODULE_JONE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP JFP_TATE_GENERATORS) THEN
  DISCH_THEN(X_CHOOSE_THEN `gs:jfp_tate->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "min")))) THEN
  SUBGOAL_THEN
   `!a t. a IN ring_carrier(padic_integer_ring p) /\
          t IN group_carrier(tate_module (jone (k:B ring) h M) p)
          ==> RESTRICTION
               (group_carrier(FST(rational_tate_module (jone k h M) p)))
               (SND(rational_tate_module (jone k h M) p)
                 (padic_integer_inclusion p a)) t =
              tate_module_smul (jone k h M) p a t`
  (LABEL_TAC "act") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`; `t:jfp_tate`]
      TATE_MODULE_IN_RATIONAL_TATE_MODULE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    MATCH_MP_TAC TATE_MODULE_SMUL_RATIONAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_hecke_algebra_one (jone (k:B ring) h M) p
      (hecke_module_one_bar k h M)`;
    `FST(rational_tate_module (jone (k:B ring) h M) p)`;
    `\(t:jfp_tate->jfp_tate) (y:jfp_tate). t y`;
    `ro:R ring`; `fK:C ring`; `iota:R->C`;
    `lam:(jfp_tate->jfp_tate)->C`;
    `group_carrier(tate_module (jone (k:B ring) h M) p)`;
    `{RESTRICTION
        (group_carrier(FST(rational_tate_module (jone (k:B ring) h M) p)))
        (SND(rational_tate_module (jone k h M) p)
           (padic_integer_inclusion p a)) |
      a | a IN ring_carrier(padic_integer_ring p)}`;
    `gs:jfp_tate->bool`; `b0:jfp_tate`; `b1:jfp_tate`]
   MODULE_BASIS_PAIR_BOUNDED_DENOMINATORS) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC TATE_MODULE_SUBGROUP_RATIONAL THEN
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
      USE_THEN "scal" MATCH_MP_TAC THEN
      MATCH_MP_TAC PADIC_INTEGER_INCLUSION_IN_CARRIER THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN
      X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
      EXISTS_TAC `(i0:(num->int->bool)->R) a` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `padic_integer_ring p` THEN ASM_REWRITE_TAC[];
        USE_THEN "cmp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `a:num->int->bool` THEN DISCH_TAC THEN
      X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
      USE_THEN "act" (MP_TAC o SPECL [`a:num->int->bool`; `t:jfp_tate`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC TATE_MODULE_SMUL THEN ASM_SIMP_TAC[PRIME_IMP_NZ];
      X_GEN_TAC `U:jfp_tate->bool` THEN STRIP_TAC THEN
      USE_THEN "min" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`a:num->int->bool`; `x:jfp_tate`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(x:jfp_tate) IN group_carrier(tate_module (jone (k:B ring) h M) p)`
      ASSUME_TAC THENL
       [UNDISCH_TAC
         `(U:jfp_tate->bool) SUBSET
          group_carrier(tate_module (jone (k:B ring) h M) p)` THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      USE_THEN "act" (MP_TAC o SPECL [`a:num->int->bool`; `x:jfp_tate`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `a:num->int->bool` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`rational_hecke_algebra_one (jone (k:B ring) h M) p
      (hecke_module_one_bar k h M)`;
    `FST(rational_tate_module (jone (k:B ring) h M) p)`;
    `\(t:jfp_tate->jfp_tate) (y:jfp_tate). t y`;
    `b0:jfp_tate`; `b1:jfp_tate`] MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`; `b0:jfp_tate`]
    RATIONAL_TATE_MODULE_POW_IN_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n0:num` (MP_TAC o SPEC `n0:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`; `b1:jfp_tate`]
    RATIONAL_TATE_MODULE_POW_IN_TATE_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (MP_TAC o SPEC `n1:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ~((lam:(jfp_tate->jfp_tate)->C)
            (ring_of_num
              (rational_hecke_algebra_one (jone (k:B ring) h M) p
                 (hecke_module_one_bar k h M)) (p EXP n)) = ring_0 fK)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism
               (rational_hecke_algebra_one (jone (k:B ring) h M) p
                  (hecke_module_one_bar k h M),fK:C ring) lam`)] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM) THEN
    DISCH_THEN(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE o
      el 2 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; EXP_EQ_0]) THEN
    ASM_SIMP_TAC[PRIME_IMP_NZ];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`ring_of_num
      (rational_hecke_algebra_one (jone (k:B ring) h M) p
         (hecke_module_one_bar k h M)) (p EXP n0)`;
    `ring_of_num
      (rational_hecke_algebra_one (jone (k:B ring) h M) p
         (hecke_module_one_bar k h M)) (p EXP n1)`] THEN
  ASM_REWRITE_TAC[RING_OF_NUM] THEN
  USE_THEN "num" (fun th -> ASM_SIMP_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* The frame of the point form. With hk the rational Hecke algebra of        *)
(* J_1(M), vg its rational Tate module, ts the Tate module and gal the       *)
(* absolute Galois group, for a ring homomorphism lam of hk into fK that is  *)
(* iota o i0 on the p-adic integers: a basis b0, b1 of vg over hk in which   *)
(* the Frobenius elements have the determinants of the rank two family, a    *)
(* homomorphism rep of gal into GL_2(ro) and two functions kap1, kap2 on vg  *)
(* with values in fK, additive and semilinear over lam, that vanish together *)
(* only on (kernel of lam) vg, take ts into iota(ro) with the spanning       *)
(* property, turn the Galois action into rep and its determinant on the      *)
(* basis into the determinant of rep. The rank two family is stated for      *)
(* J_1(M) not the trivial group; here lam, a ring homomorphism of hk into    *)
(* the field fK, shows that (JFH_HECKE_POINT_NONTRIVIAL).                    *)
(* ------------------------------------------------------------------------- *)

let JFP_REPRESENTATION = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C)
    (M:num) (p:num) i0 lam.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\
    PID ro /\ ring_char ro = 0 /\ field_of_fractions (ro,fK) iota /\
    ring_homomorphism(padic_integer_ring p,ro) i0
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let hk = rational_hecke_algebra_one jm p ee
        and vg = FST(rational_tate_module jm p)
        and ts = group_carrier(tate_module jm p)
        and gal = galois_group (rational_field,k) h
        and dia = rational_diamond_one jm p ee in
        ring_homomorphism(hk,fK) lam /\
        (!z. z IN ring_carrier(padic_integer_ring p)
             ==> lam (RESTRICTION (group_carrier vg)
                       (SND(rational_tate_module jm p)
                          (padic_integer_inclusion p z))) =
                 iota (i0 z))
        ==> ?(rep:(B->B)->R^2^2) kap1 kap2 b0 b1.
              ~(b0 = b1) /\
              module_basis hk (vg,(\t y. t y)) {b0,b1} /\
              (!l. prime l /\ ~(l divides M * p)
                   ==> !v m. valuation_lies_over k (v,m) l
                       ==> !s. s IN group_carrier gal /\
                               is_frobenius_at (rational_field,k) h
                                 (v,m) l s
                               ==> !a b c d.
                                     a IN ring_carrier hk /\
                                     b IN ring_carrier hk /\
                                     c IN ring_carrier hk /\
                                     d IN ring_carrier hk /\
                                     rational_galois_rep act s b0 =
                                     group_mul vg (a b0) (c b1) /\
                                     rational_galois_rep act s b1 =
                                     group_mul vg (b b0) (d b1)
                                     ==> ring_mul hk (dia l)
                                          (ring_sub hk (ring_mul hk a d)
                                                       (ring_mul hk b c)) =
                                         ring_of_num hk l) /\
              group_homomorphism (gal,general_linear_group ro) rep /\
              (!v. v IN group_carrier vg
                   ==> kap1 v IN ring_carrier fK /\
                       kap2 v IN ring_carrier fK) /\
              (!v v'. v IN group_carrier vg /\ v' IN group_carrier vg
                      ==> kap1 (group_mul vg v v') =
                          ring_add fK (kap1 v) (kap1 v') /\
                          kap2 (group_mul vg v v') =
                          ring_add fK (kap2 v) (kap2 v')) /\
              (!s v. s IN ring_carrier hk /\ v IN group_carrier vg
                     ==> kap1 (s v) = ring_mul fK (lam s) (kap1 v) /\
                         kap2 (s v) = ring_mul fK (lam s) (kap2 v)) /\
              (!x0 x1. x0 IN ring_carrier hk /\ x1 IN ring_carrier hk /\
                       kap1 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK /\
                       kap2 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK
                       ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
              (!t. t IN ts
                   ==> ?x1 x2. x1 IN ring_carrier ro /\
                               x2 IN ring_carrier ro /\
                               kap1 t = iota x1 /\ kap2 t = iota x2) /\
              (!n1 n2 w.
                   n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
                   w IN ring_carrier ro /\
                   (!t. t IN ts
                        ==> ?e. e IN ring_carrier ro /\
                                ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                            (ring_mul fK (iota n2) (kap2 t)) =
                                iota (ring_mul ro w e))
                   ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                       (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
              (!x t. x IN group_carrier gal /\ t IN ts
                     ==> kap1 (rational_galois_rep act x t) =
                         ring_add fK
                          (ring_mul fK (iota (rep x$1$1)) (kap1 t))
                          (ring_mul fK (iota (rep x$1$2)) (kap2 t)) /\
                         kap2 (rational_galois_rep act x t) =
                         ring_add fK
                          (ring_mul fK (iota (rep x$2$1)) (kap1 t))
                          (ring_mul fK (iota (rep x$2$2)) (kap2 t))) /\
              (!x a b c d.
                   x IN group_carrier gal /\
                   a IN ring_carrier hk /\ b IN ring_carrier hk /\
                   c IN ring_carrier hk /\ d IN ring_carrier hk /\
                   rational_galois_rep act x b0 =
                   group_mul vg (a b0) (c b1) /\
                   rational_galois_rep act x b1 =
                   group_mul vg (b b0) (d b1)
                   ==> iota (ring_matrix_det ro (rep x)) =
                       lam (ring_sub hk (ring_mul hk a d) (ring_mul hk b c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cmp")) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN `~(trivial_group (jone (k:B ring) (h:real->B) M))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:B ring`; `h:real->B`; `fK:C ring`; `M:num`; `p:num`;
      `lam:(jfp_tate->jfp_tate)->C`] JFH_HECKE_POINT_NONTRIVIAL) THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC
     [CONJUNCT1(GEN_REWRITE_RULE I [field_of_fractions] th)]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    RATIONAL_RANK_TWO_NEBENTYPUS_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[rational_rank_two_nebentypus;
                  rational_rank_two_nebentypus_of] THEN
  DISCH_THEN(X_CHOOSE_THEN `b0:jfp_tate` (X_CHOOSE_THEN `b1:jfp_tate`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "rk"))))) THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `ro:R ring`; `fK:C ring`; `iota:R->C`;
    `M:num`; `p:num`; `i0:(num->int->bool)->R`;
    `lam:(jfp_tate->jfp_tate)->C`; `b0:jfp_tate`; `b1:jfp_tate`]
   JFP_LATTICE_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `dl:R` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))))
   (X_CHOOSE_THEN `s0:jfp_tate->jfp_tate`
     (X_CHOOSE_THEN `s1:jfp_tate->jfp_tate` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] ABELIAN_GROUP_JONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    MODULE_HECKE_MODULE_ONE_BAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`]
   RATIONAL_HECKE_ALGEBRA_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`]
    TATE_MODULE_SUBGROUP_RATIONAL) THEN
  ASM_REWRITE_TAC[subgroup_of] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(REWRITE_RULE[SUBSET] (CONJUNCT1 th))) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JONE_RATIONAL_GALOIS_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "comp") (LABEL_TAC "idn"))) THEN
  SUBGOAL_THEN
   `!x t. x IN group_carrier(galois_group (rational_field,k:B ring) h) /\
          t IN group_carrier(tate_module (jone k h M) p)
          ==> rational_galois_rep
               (\sg. IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k,k) sg)))) x t IN
              group_carrier(tate_module (jone k h M) p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC JFP_GALOIS_TATE_MODULE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y t. x IN group_carrier(galois_group (rational_field,k:B ring) h) /\
            y IN group_carrier(galois_group (rational_field,k) h) /\
            t IN group_carrier(tate_module (jone k h M) p)
            ==> rational_galois_rep
                 (\sg. IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k,k) sg))))
                 (group_mul (galois_group (rational_field,k) h) x y) t =
                rational_galois_rep
                 (\sg. IMAGE (frag_extend (frag_of o
                         IMAGE (laurent_coeffmap (k,k) sg)))) x
                 (rational_galois_rep
                   (\sg. IMAGE (frag_extend (frag_of o
                           IMAGE (laurent_coeffmap (k,k) sg)))) y t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "comp" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(tate_module (jone (k:B ring) h M) p)
        ==> rational_galois_rep
             (\sg. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) sg))))
             (group_id (galois_group (rational_field,k) h)) t = t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "idn" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_hecke_algebra_one (jone (k:B ring) h M) p
      (hecke_module_one_bar k h M)`;
    `FST(rational_tate_module (jone (k:B ring) h M) p)`;
    `\(t:jfp_tate->jfp_tate) (y:jfp_tate). t y`;
    `ro:R ring`; `fK:C ring`; `iota:R->C`;
    `lam:(jfp_tate->jfp_tate)->C`;
    `galois_group (rational_field,k:B ring) h`;
    `(rational_galois_rep
       (\sg. IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k:B ring,k) sg))))):
     (B->B)->jfp_tate->jfp_tate`;
    `group_carrier(tate_module (jone (k:B ring) h M) p)`;
    `b0:jfp_tate`; `b1:jfp_tate`; `dl:R`;
    `s0:jfp_tate->jfp_tate`; `s1:jfp_tate->jfp_tate`]
   MODULE_BASIS_PAIR_LATTICE_REPRESENTATION) THEN
  BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rep:(B->B)->R^2^2`
   (X_CHOOSE_THEN `kap1:jfp_tate->C` (X_CHOOSE_THEN `kap2:jfp_tate->C`
     ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`rep:(B->B)->R^2^2`; `kap1:jfp_tate->C`; `kap2:jfp_tate->C`;
    `b0:jfp_tate`; `b1:jfp_tate`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:B->B`; `t:jfp_tate`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o el 7 o CONJUNCTS) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Three small facts on 2 x 2 matrices: the values of a homomorphism into    *)
(* GL; a matrix congruent to 1 modulo 0 is 1; a matrix congruent to 1 modulo *)
(* an element w of an ideal j is 1 over the quotient by j. (General.)        *)
(* ------------------------------------------------------------------------- *)

let GROUP_HOMOMORPHISM_INTO_GENERAL_LINEAR_GROUP = prove
 (`!(G:A group) (r:R ring) (f:A->R^N^N) x.
        group_homomorphism (G,general_linear_group r) f /\
        x IN group_carrier G
        ==> ring_matrix r (f x) /\ ring_unit r (ring_matrix_det r (f x))`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
              IN_GENERAL_LINEAR_GROUP] THEN
  MESON_TAC[]);;

let RING_MATRIX_CONGRUENT_ZERO_EQ_1 = prove
 (`!(r:A ring) (m:A^2^2).
        (?e. e IN ring_carrier r /\
             m$1$1 = ring_add r (ring_1 r) (ring_mul r (ring_0 r) e)) /\
        (?e. e IN ring_carrier r /\ m$1$2 = ring_mul r (ring_0 r) e) /\
        (?e. e IN ring_carrier r /\ m$2$1 = ring_mul r (ring_0 r) e) /\
        (?e. e IN ring_carrier r /\
             m$2$2 = ring_add r (ring_1 r) (ring_mul r (ring_0 r) e))
        ==> m = ring_matrix_1 r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MATRIX_1_COMPONENT;
           ARITH] THEN
  ASM_SIMP_TAC[RING_MUL_LZERO; RING_ADD_RZERO; RING_1]);;

let RING_MATRIX_MAP_COSET_EQ_1 = prove
 (`!(r:A ring) j (m:A^2^2) w.
        ring_ideal r j /\ w IN j /\
        (?e. e IN ring_carrier r /\
             m$1$1 = ring_add r (ring_1 r) (ring_mul r w e)) /\
        (?e. e IN ring_carrier r /\ m$1$2 = ring_mul r w e) /\
        (?e. e IN ring_carrier r /\ m$2$1 = ring_mul r w e) /\
        (?e. e IN ring_carrier r /\
             m$2$2 = ring_add r (ring_1 r) (ring_mul r w e))
        ==> ring_matrix_map (ring_coset r j) m =
            ring_matrix_1 (quotient_ring r j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier r
          ==> ring_coset r j (ring_add r (ring_1 r) (ring_mul r w x)) =
              ring_coset r j (ring_1 r) /\
              ring_coset r j (ring_mul r w x) = j`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul r (w:A) x IN j` ASSUME_TAC THENL
     [MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_COSET_EQ_IDEAL; RING_ADD; RING_MUL;
                 RING_1] THEN
    SUBGOAL_THEN
     `ring_sub r (ring_add r (ring_1 r) (ring_mul r w x)) (ring_1 r):A =
      ring_mul r w x`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    JFP_RING_TAC `r:A ring` [];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2; RING_MATRIX_MAP_COMPONENT;
           RING_MATRIX_1_COMPONENT; ARITH] THEN
  ASM_SIMP_TAC[QUOTIENT_RING_0; QUOTIENT_RING_1]);;

(* ------------------------------------------------------------------------- *)
(* Two tactics for the lemmas that follow, which all assume the frame of     *)
(* JFP_REPRESENTATION. JFP_FRAME_TAC keep: the goal is                       *)
(* "ring_homomorphism (hk,fK) lam /\ (the twelve clauses) ==> w"; the        *)
(* thirteen conjuncts become assumptions with the labels hlam, bne, bas, rk, *)
(* p1, ..., p9; those whose label is not in the list are dropped.            *)
(* JFP_SETTING_TAC:                                                          *)
(* the structure of the setting (variables k, h, M, p, ro, fK, iota) as      *)
(* assumptions: k is a field, J_1(M) is abelian, the module structures, the  *)
(* evaluation rules of hk (labels app, num, pw), the Tate module inside the  *)
(* rational one (label sub), the Galois action is linear over hk (label      *)
(* lin), and the facts on the field of fractions.                            *)
(* ------------------------------------------------------------------------- *)

let JFP_FRAME_TAC (keep:string list) : tactic =
  let labs = ["hlam"; "bne"; "bas"; "rk"; "p1"; "p2"; "p3"; "p4"; "p5";
              "p6"; "p7"; "p8"; "p9"] in
  DISCH_THEN(fun th ->
    MAP_EVERY (fun (l,c) -> if mem l keep then LABEL_TAC l c else ALL_TAC)
              (zip labs (CONJUNCTS th)));;

let JFP_SETTING_TAC : tactic =
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`] JFH_RATIONAL_ALGEBRAIC_SETTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`] ABELIAN_GROUP_JONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`]
    MODULE_HECKE_MODULE_ONE_BAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`]
   RATIONAL_HECKE_ALGEBRA_ONE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`]
   RATIONAL_HECKE_ALGEBRA_ONE_APPLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "app" (el 0 (CONJUNCTS th)) THEN
    LABEL_TAC "num" (el 7 (CONJUNCTS th)) THEN
    LABEL_TAC "pw" (el 8 (CONJUNCTS th))) THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`]
    TATE_MODULE_SUBGROUP_RATIONAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sub" o REWRITE_RULE[SUBSET] o CONJUNCT1 o
             REWRITE_RULE[subgroup_of]) THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`]
    JONE_RATIONAL_GALOIS_REP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lin" o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP FIELD_OF_FRACTIONS_IMP_MONOMORPHISM);;

(* ------------------------------------------------------------------------- *)
(* The representation of the frame is unramified at every prime l not        *)
(* dividing M p: the inertia groups at l fix the Tate module of J_1(M), so   *)
(* the matrix of an element of inertia is congruent to 1 modulo 0.           *)
(* ------------------------------------------------------------------------- *)

let JFP_UNRAMIFIED = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C)
    (M:num) (p:num) lam (rep:(B->B)->R^2^2) kap1 kap2 b0 b1 l.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\
    field_of_fractions (ro,fK) iota /\
    prime l /\ ~(l divides M * p)
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let hk = rational_hecke_algebra_one jm p ee
        and vg = FST(rational_tate_module jm p)
        and ts = group_carrier(tate_module jm p)
        and gal = galois_group (rational_field,k) h
        and dia = rational_diamond_one jm p ee in
        ring_homomorphism(hk,fK) lam /\
        ~(b0 = b1) /\
        module_basis hk (vg,(\t y. t y)) {b0,b1} /\
        (!l. prime l /\ ~(l divides M * p)
             ==> !v m. valuation_lies_over k (v,m) l
                 ==> !s. s IN group_carrier gal /\
                         is_frobenius_at (rational_field,k) h
                           (v,m) l s
                         ==> !a b c d.
                               a IN ring_carrier hk /\
                               b IN ring_carrier hk /\
                               c IN ring_carrier hk /\
                               d IN ring_carrier hk /\
                               rational_galois_rep act s b0 =
                               group_mul vg (a b0) (c b1) /\
                               rational_galois_rep act s b1 =
                               group_mul vg (b b0) (d b1)
                               ==> ring_mul hk (dia l)
                                    (ring_sub hk (ring_mul hk a d)
                                                 (ring_mul hk b c)) =
                                   ring_of_num hk l) /\
        group_homomorphism (gal,general_linear_group ro) rep /\
        (!v. v IN group_carrier vg
             ==> kap1 v IN ring_carrier fK /\
                 kap2 v IN ring_carrier fK) /\
        (!v v'. v IN group_carrier vg /\ v' IN group_carrier vg
                ==> kap1 (group_mul vg v v') =
                    ring_add fK (kap1 v) (kap1 v') /\
                    kap2 (group_mul vg v v') =
                    ring_add fK (kap2 v) (kap2 v')) /\
        (!s v. s IN ring_carrier hk /\ v IN group_carrier vg
               ==> kap1 (s v) = ring_mul fK (lam s) (kap1 v) /\
                   kap2 (s v) = ring_mul fK (lam s) (kap2 v)) /\
        (!x0 x1. x0 IN ring_carrier hk /\ x1 IN ring_carrier hk /\
                 kap1 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK /\
                 kap2 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK
                 ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
        (!t. t IN ts
             ==> ?x1 x2. x1 IN ring_carrier ro /\
                         x2 IN ring_carrier ro /\
                         kap1 t = iota x1 /\ kap2 t = iota x2) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        (!x t. x IN group_carrier gal /\ t IN ts
               ==> kap1 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$1$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$1$2)) (kap2 t)) /\
                   kap2 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$2$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$2$2)) (kap2 t))) /\
        (!x a b c d.
             x IN group_carrier gal /\
             a IN ring_carrier hk /\ b IN ring_carrier hk /\
             c IN ring_carrier hk /\ d IN ring_carrier hk /\
             rational_galois_rep act x b0 =
             group_mul vg (a b0) (c b1) /\
             rational_galois_rep act x b1 =
             group_mul vg (b b0) (d b1)
             ==> iota (ring_matrix_det ro (rep x)) =
                 lam (ring_sub hk (ring_mul hk a d) (ring_mul hk b c)))
        ==> galois_rep_unramified_at (rational_field,k) h
              (general_linear_group ro) rep l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  JFP_FRAME_TAC ["p1"; "p2"; "p6"; "p7"; "p8"] THEN
  JFP_SETTING_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`; `sg:B->B`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (rational_field,k) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(sg:B->B) IN group_carrier
        (inertia_group (rational_field,k) h (subring_generated k v) m)` THEN
    REWRITE_TAC[inertia_group] THEN
    SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(tate_module (jone (k:B ring) h M) p)
        ==> rational_galois_rep
             (\sg. IMAGE (frag_extend (frag_of o
                     IMAGE (laurent_coeffmap (k,k) sg)))) sg t = t`
  (LABEL_TAC "fixt") THENL
   [X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    REWRITE_TAC[rational_galois_rep] THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
      REP_TATE_MODULE_JONE_EQ_SELF_OF_MEM_INERTIA_SUBGROUP) THEN
    REWRITE_TAC[jone_inertia_fix_hyp] THEN
    DISCH_THEN(MATCH_MP_TAC o SPECL
     [`M:num`; `p:num`; `l:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`;
      `t:jfp_tate`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (rational_field,k:B ring) h`; `ro:R ring`;
    `rep:(B->B)->R^2^2`; `sg:B->B`]
   GROUP_HOMOMORPHISM_INTO_GENERAL_LINEAR_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(tate_module (jone (k:B ring) h M) p)
        ==> ?t'. t' IN group_carrier(tate_module (jone k h M) p) /\
                 (kap1:jfp_tate->C)
                  (rational_galois_rep
                    (\sg. IMAGE (frag_extend (frag_of o
                            IMAGE (laurent_coeffmap (k,k) sg)))) sg t) =
                 ring_add fK (kap1 t)
                  (ring_mul fK ((iota:R->C) (ring_0 ro)) (kap1 t')) /\
                 (kap2:jfp_tate->C)
                  (rational_galois_rep
                    (\sg. IMAGE (frag_extend (frag_of o
                            IMAGE (laurent_coeffmap (k,k) sg)))) sg t) =
                 ring_add fK (kap2 t)
                  (ring_mul fK (iota (ring_0 ro)) (kap2 t'))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    EXISTS_TAC `t:jfp_tate` THEN
    USE_THEN "fixt" (fun th -> ASM_REWRITE_TAC[MATCH_MP th
      (ASSUME `(t:jfp_tate) IN
               group_carrier(tate_module (jone (k:B ring) h M) p)`)]) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`)] THEN
    USE_THEN "p2" (MP_TAC o SPEC `t:jfp_tate`) THEN
    ANTS_TAC THENL
     [USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    CONJ_TAC THEN JFP_RING_TAC `fK:C ring` [];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `fK:C ring`; `iota:R->C`;
    `group_carrier(tate_module (jone (k:B ring) h M) p)`;
    `kap1:jfp_tate->C`; `kap2:jfp_tate->C`;
    `(rational_galois_rep
       (\sg. IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k:B ring,k) sg)))) sg):
     jfp_tate->jfp_tate`;
    `(rep:(B->B)->R^2^2) sg`; `ring_0 ro:R`]
   RING_FRACTION_MATRIX_CONGRUENT_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_0] THEN
    X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    USE_THEN "p8" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ACCEPT_TAC o MATCH_MP RING_MATRIX_CONGRUENT_ZERO_EQ_1)]);;

(* ------------------------------------------------------------------------- *)
(* The representation of the frame is adic for the maximal ideal j of the    *)
(* local ring ro in which p is not a unit: an element of the Galois group    *)
(* that fixes the finite set of JFP_TATE_CONGRUENCE moves every t of the     *)
(* Tate module by a multiple p^n t', so its matrix is congruent to 1 modulo  *)
(* p^n, an element of j^n.                                                   *)
(* ------------------------------------------------------------------------- *)

let JFP_ADIC = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C)
    (M:num) (p:num) lam (rep:(B->B)->R^2^2) kap1 kap2 b0 b1 j.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\
    field_of_fractions (ro,fK) iota /\
    local_ring ro /\ ~(ring_unit ro (ring_of_num ro p)) /\
    maximal_ideal ro j
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let hk = rational_hecke_algebra_one jm p ee
        and vg = FST(rational_tate_module jm p)
        and ts = group_carrier(tate_module jm p)
        and gal = galois_group (rational_field,k) h
        and dia = rational_diamond_one jm p ee in
        ring_homomorphism(hk,fK) lam /\
        ~(b0 = b1) /\
        module_basis hk (vg,(\t y. t y)) {b0,b1} /\
        (!l. prime l /\ ~(l divides M * p)
             ==> !v m. valuation_lies_over k (v,m) l
                 ==> !s. s IN group_carrier gal /\
                         is_frobenius_at (rational_field,k) h
                           (v,m) l s
                         ==> !a b c d.
                               a IN ring_carrier hk /\
                               b IN ring_carrier hk /\
                               c IN ring_carrier hk /\
                               d IN ring_carrier hk /\
                               rational_galois_rep act s b0 =
                               group_mul vg (a b0) (c b1) /\
                               rational_galois_rep act s b1 =
                               group_mul vg (b b0) (d b1)
                               ==> ring_mul hk (dia l)
                                    (ring_sub hk (ring_mul hk a d)
                                                 (ring_mul hk b c)) =
                                   ring_of_num hk l) /\
        group_homomorphism (gal,general_linear_group ro) rep /\
        (!v. v IN group_carrier vg
             ==> kap1 v IN ring_carrier fK /\
                 kap2 v IN ring_carrier fK) /\
        (!v v'. v IN group_carrier vg /\ v' IN group_carrier vg
                ==> kap1 (group_mul vg v v') =
                    ring_add fK (kap1 v) (kap1 v') /\
                    kap2 (group_mul vg v v') =
                    ring_add fK (kap2 v) (kap2 v')) /\
        (!s v. s IN ring_carrier hk /\ v IN group_carrier vg
               ==> kap1 (s v) = ring_mul fK (lam s) (kap1 v) /\
                   kap2 (s v) = ring_mul fK (lam s) (kap2 v)) /\
        (!x0 x1. x0 IN ring_carrier hk /\ x1 IN ring_carrier hk /\
                 kap1 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK /\
                 kap2 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK
                 ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
        (!t. t IN ts
             ==> ?x1 x2. x1 IN ring_carrier ro /\
                         x2 IN ring_carrier ro /\
                         kap1 t = iota x1 /\ kap2 t = iota x2) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        (!x t. x IN group_carrier gal /\ t IN ts
               ==> kap1 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$1$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$1$2)) (kap2 t)) /\
                   kap2 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$2$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$2$2)) (kap2 t))) /\
        (!x a b c d.
             x IN group_carrier gal /\
             a IN ring_carrier hk /\ b IN ring_carrier hk /\
             c IN ring_carrier hk /\ d IN ring_carrier hk /\
             rational_galois_rep act x b0 =
             group_mul vg (a b0) (c b1) /\
             rational_galois_rep act x b1 =
             group_mul vg (b b0) (d b1)
             ==> iota (ring_matrix_det ro (rep x)) =
                 lam (ring_sub hk (ring_mul hk a d) (ring_mul hk b c)))
        ==> galois_rep_adic (rational_field,k) h ro j rep`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  JFP_FRAME_TAC ["hlam"; "p1"; "p3"; "p4"; "p6"; "p7"; "p8"] THEN
  JFP_SETTING_TAC THEN
  REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous;
              galois_rep_finite_level; GENERAL_LINEAR_GROUP] THEN
  CONJ_TAC THENL [USE_THEN "p1" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `n:num`]
    JFP_TATE_CONGRUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cong"))) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `sg:B->B` THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    USE_THEN "cong" (LABEL_TAC "cg" o C MATCH_MP th)) THEN
  SUBGOAL_THEN `ring_of_num ro p IN (j:R->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ro:R ring`; `j:R->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RING_OF_NUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (rational_field,k:B ring) h`; `ro:R ring`;
    `rep:(B->B)->R^2^2`; `sg:B->B`]
   GROUP_HOMOMORPHISM_INTO_GENERAL_LINEAR_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(tate_module (jone (k:B ring) h M) p)
        ==> ?t'. t' IN group_carrier(tate_module (jone k h M) p) /\
                 (kap1:jfp_tate->C)
                  (rational_galois_rep
                    (\sg. IMAGE (frag_extend (frag_of o
                            IMAGE (laurent_coeffmap (k,k) sg)))) sg t) =
                 ring_add fK (kap1 t)
                  (ring_mul fK ((iota:R->C) (ring_of_num ro (p EXP n)))
                               (kap1 t')) /\
                 (kap2:jfp_tate->C)
                  (rational_galois_rep
                    (\sg. IMAGE (frag_extend (frag_of o
                            IMAGE (laurent_coeffmap (k,k) sg)))) sg t) =
                 ring_add fK (kap2 t)
                  (ring_mul fK (iota (ring_of_num ro (p EXP n)))
                               (kap2 t'))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    USE_THEN "cg" (MP_TAC o SPEC `t:jfp_tate`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t':jfp_tate` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(t:jfp_tate) IN
      group_carrier(FST(rational_tate_module (jone (k:B ring) h M) p)) /\
      (t':jfp_tate) IN
      group_carrier(FST(rational_tate_module (jone k h M) p))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN USE_THEN "sub" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "num" (fun th -> REWRITE_TAC[GSYM(MATCH_MP (SPEC `p EXP n` th)
     (ASSUME `(t':jfp_tate) IN
              group_carrier(FST(rational_tate_module
                                  (jone (k:B ring) h M) p))`))]) THEN
    USE_THEN "app" (MP_TAC o SPECL
     [`ring_of_num
        (rational_hecke_algebra_one (jone (k:B ring) h M) p
           (hecke_module_one_bar k h M)) (p EXP n)`; `t':jfp_tate`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    DISCH_THEN(fun th2 -> USE_THEN "p3" (fun th ->
      REWRITE_TAC[MATCH_MP th (CONJ
       (ASSUME `(t:jfp_tate) IN
                group_carrier(FST(rational_tate_module
                                    (jone (k:B ring) h M) p))`) th2)])) THEN
    USE_THEN "p4" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ISPECL
       [`rational_hecke_algebra_one (jone (k:B ring) h M) p
          (hecke_module_one_bar k h M)`; `p EXP n`] RING_OF_NUM)
     (ASSUME `(t':jfp_tate) IN
              group_carrier(FST(rational_tate_module
                                  (jone (k:B ring) h M) p))`))]) THEN
    USE_THEN "hlam" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`)];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `fK:C ring`; `iota:R->C`;
    `group_carrier(tate_module (jone (k:B ring) h M) p)`;
    `kap1:jfp_tate->C`; `kap2:jfp_tate->C`;
    `(rational_galois_rep
       (\sg. IMAGE (frag_extend (frag_of o
               IMAGE (laurent_coeffmap (k:B ring,k) sg)))) sg):
     jfp_tate->jfp_tate`;
    `(rep:(B->B)->R^2^2) sg`; `ring_of_num ro (p EXP n):R`]
   RING_FRACTION_MATRIX_CONGRUENT_1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN
    X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    USE_THEN "p8" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  MATCH_MP_TAC RING_MATRIX_MAP_COSET_EQ_1 THEN
  EXISTS_TAC `ring_of_num ro (p EXP n):R` THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[RING_OF_NUM_EXP] THEN
  MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MAXIMAL_IMP_RING_IDEAL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* In the tactics of the remaining lemmas the terms are written with the     *)
(* variables hk, vg, ts, gal, rgr for the rational Hecke algebra of J_1(M),  *)
(* its rational Tate module, the Tate module, the absolute Galois group and  *)
(* the Galois action on the rational Tate module; JFP_HK puts the terms in   *)
(* (in the variables k, h, M, p of the statements).                          *)
(* ------------------------------------------------------------------------- *)

let JFP_HK =
  let hk = `rational_hecke_algebra_one (jone (k:B ring) (h:real->B) M) p
              (hecke_module_one_bar k h M)`
  and vg = `FST(rational_tate_module (jone (k:B ring) (h:real->B) M) p)`
  and ts = `group_carrier(tate_module (jone (k:B ring) (h:real->B) M) p)`
  and gal = `galois_group (rational_field,(k:B ring)) (h:real->B)`
  and rgr = `(rational_galois_rep
               (\sg. IMAGE (frag_extend (frag_of o
                       IMAGE (laurent_coeffmap (k:B ring,k) sg))))):
             (B->B)->jfp_tate->jfp_tate` in
  vsubst [hk,`hk:(jfp_tate->jfp_tate)ring`; vg,`vg:jfp_tate group`;
          ts,`ts:jfp_tate->bool`; gal,`gal:(B->B)group`;
          rgr,`rgr:(B->B)->jfp_tate->jfp_tate`];;

(* ------------------------------------------------------------------------- *)
(* The determinant of the representation of the frame at a Frobenius element *)
(* at l not dividing M p is d l, for every d in ro with lam <l> iota d = 1:  *)
(* the determinant clause of the rank two family read through lam.           *)
(* ------------------------------------------------------------------------- *)

let JFP_DETERMINANT = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C)
    (M:num) (p:num) lam (rep:(B->B)->R^2^2) kap1 kap2 b0 b1 l d v m sg.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\
    field_of_fractions (ro,fK) iota /\
    prime l /\ ~(l divides M * p) /\ d IN ring_carrier ro /\
    valuation_lies_over k (v,m) l /\
    is_frobenius_at (rational_field,k) h (v,m) l sg
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let hk = rational_hecke_algebra_one jm p ee
        and vg = FST(rational_tate_module jm p)
        and ts = group_carrier(tate_module jm p)
        and gal = galois_group (rational_field,k) h
        and dia = rational_diamond_one jm p ee in
        ring_homomorphism(hk,fK) lam /\
        ~(b0 = b1) /\
        module_basis hk (vg,(\t y. t y)) {b0,b1} /\
        (!l. prime l /\ ~(l divides M * p)
             ==> !v m. valuation_lies_over k (v,m) l
                 ==> !s. s IN group_carrier gal /\
                         is_frobenius_at (rational_field,k) h
                           (v,m) l s
                         ==> !a b c d.
                               a IN ring_carrier hk /\
                               b IN ring_carrier hk /\
                               c IN ring_carrier hk /\
                               d IN ring_carrier hk /\
                               rational_galois_rep act s b0 =
                               group_mul vg (a b0) (c b1) /\
                               rational_galois_rep act s b1 =
                               group_mul vg (b b0) (d b1)
                               ==> ring_mul hk (dia l)
                                    (ring_sub hk (ring_mul hk a d)
                                                 (ring_mul hk b c)) =
                                   ring_of_num hk l) /\
        group_homomorphism (gal,general_linear_group ro) rep /\
        (!v. v IN group_carrier vg
             ==> kap1 v IN ring_carrier fK /\
                 kap2 v IN ring_carrier fK) /\
        (!v v'. v IN group_carrier vg /\ v' IN group_carrier vg
                ==> kap1 (group_mul vg v v') =
                    ring_add fK (kap1 v) (kap1 v') /\
                    kap2 (group_mul vg v v') =
                    ring_add fK (kap2 v) (kap2 v')) /\
        (!s v. s IN ring_carrier hk /\ v IN group_carrier vg
               ==> kap1 (s v) = ring_mul fK (lam s) (kap1 v) /\
                   kap2 (s v) = ring_mul fK (lam s) (kap2 v)) /\
        (!x0 x1. x0 IN ring_carrier hk /\ x1 IN ring_carrier hk /\
                 kap1 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK /\
                 kap2 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK
                 ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
        (!t. t IN ts
             ==> ?x1 x2. x1 IN ring_carrier ro /\
                         x2 IN ring_carrier ro /\
                         kap1 t = iota x1 /\ kap2 t = iota x2) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        (!x t. x IN group_carrier gal /\ t IN ts
               ==> kap1 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$1$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$1$2)) (kap2 t)) /\
                   kap2 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$2$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$2$2)) (kap2 t))) /\
        (!x a b c d.
             x IN group_carrier gal /\
             a IN ring_carrier hk /\ b IN ring_carrier hk /\
             c IN ring_carrier hk /\ d IN ring_carrier hk /\
             rational_galois_rep act x b0 =
             group_mul vg (a b0) (c b1) /\
             rational_galois_rep act x b1 =
             group_mul vg (b b0) (d b1)
             ==> iota (ring_matrix_det ro (rep x)) =
                 lam (ring_sub hk (ring_mul hk a d) (ring_mul hk b c)))
        ==> ring_mul fK (lam (dia l)) (iota d) = ring_1 fK
            ==> ring_matrix_det ro (rep sg) =
                ring_mul ro d (ring_of_num ro l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  JFP_FRAME_TAC ["hlam"; "bne"; "bas"; "rk"; "p9"] THEN
  DISCH_THEN(LABEL_TAC "inv") THEN
  JFP_SETTING_TAC THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (rational_field,k) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `is_frobenius_at (rational_field,k:B ring) h (v,m) l sg` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [JFP_HK `hk:(jfp_tate->jfp_tate)ring`; JFP_HK `vg:jfp_tate group`;
    `\(t:jfp_tate->jfp_tate) (y:jfp_tate). t y`;
    `b0:jfp_tate`; `b1:jfp_tate`] MODULE_BASIS_PAIR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    LABEL_TAC "span" (CONJUNCT1(CONJUNCT2(CONJUNCT2 th)))) THEN
  USE_THEN "lin" (MP_TAC o SPEC `sg:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET;
              FORALL_IN_IMAGE] THEN
  DISCH_THEN(LABEL_TAC "img" o CONJUNCT1 o CONJUNCT1) THEN
  USE_THEN "span" (MP_TAC o SPEC
   (JFP_HK `(rgr:(B->B)->jfp_tate->jfp_tate) sg b0`)) THEN
  ANTS_TAC THENL
   [USE_THEN "img" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:jfp_tate->jfp_tate`
   (X_CHOOSE_THEN `c:jfp_tate->jfp_tate` STRIP_ASSUME_TAC)) THEN
  USE_THEN "span" (MP_TAC o SPEC
   (JFP_HK `(rgr:(B->B)->jfp_tate->jfp_tate) sg b1`)) THEN
  ANTS_TAC THENL
   [USE_THEN "img" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:jfp_tate->jfp_tate`
   (X_CHOOSE_THEN `e:jfp_tate->jfp_tate` STRIP_ASSUME_TAC)) THEN
  USE_THEN "rk" (MP_TAC o SPEC `l:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `sg:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`a:jfp_tate->jfp_tate`; `b:jfp_tate->jfp_tate`;
    `c:jfp_tate->jfp_tate`; `e:jfp_tate->jfp_tate`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dt")] THEN
  USE_THEN "p9" (MP_TAC o SPECL
   [`sg:B->B`; `a:jfp_tate->jfp_tate`; `b:jfp_tate->jfp_tate`;
    `c:jfp_tate->jfp_tate`; `e:jfp_tate->jfp_tate`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "dr")] THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`;
    `l:num`] RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   (JFP_HK `ring_sub (hk:(jfp_tate->jfp_tate)ring) (ring_mul hk a e)
                     (ring_mul hk b c) IN ring_carrier hk`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_SUB THEN CONJ_TAC THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lam:(jfp_tate->jfp_tate)->C)
      (rational_diamond_one (jone (k:B ring) h M) p
         (hecke_module_one_bar k h M) l) IN ring_carrier fK /\
    (iota:R->C) (ring_matrix_det ro ((rep:(B->B)->R^2^2) sg)) IN
    ring_carrier fK /\
    iota (d:R) IN ring_carrier fK`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THENL
     [EXISTS_TAC (JFP_HK `hk:(jfp_tate->jfp_tate)ring`);
      EXISTS_TAC `ro:R ring`; EXISTS_TAC `ro:R ring`] THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET];
    ALL_TAC] THEN
  REMOVE_THEN "dt" (MP_TAC o AP_TERM `lam:(jfp_tate->jfp_tate)->C`) THEN
  USE_THEN "hlam" (fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th] THEN
    REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL th) (CONJ
     (ASSUME (JFP_HK
       `rational_diamond_one (jone (k:B ring) h M) p
          (hecke_module_one_bar k h M) l IN
        ring_carrier (hk:(jfp_tate->jfp_tate)ring)`))
     (ASSUME (JFP_HK
       `ring_sub (hk:(jfp_tate->jfp_tate)ring) (ring_mul hk a e)
                 (ring_mul hk b c) IN ring_carrier hk`)))]) THEN
  USE_THEN "dr" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `fK:C ring`; `iota:R->C`;
    `ring_matrix_det ro ((rep:(B->B)->R^2^2) sg)`;
    `ring_mul ro d (ring_of_num ro l):R`]
   RING_MONOMORPHISM_INJECTIVE_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_DET] THEN MATCH_MP_TAC RING_MUL THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL
    (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`))
    (CONJ (ASSUME `(d:R) IN ring_carrier ro`)
          (ISPECL [`ro:R ring`; `l:num`] RING_OF_NUM));
   MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
    (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`)] THEN
  REMOVE_THEN "inv" MP_TAC THEN
  JFP_RING_TAC `fK:C ring` [RING_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* A relation s1 x - s2 y + s3 z = 0 in a module goes over to every additive *)
(* semilinear function kf: lam s1 kf x + lam s3 kf z = lam s2 kf y.          *)
(* (General.)                                                                *)
(* ------------------------------------------------------------------------- *)

let MODULE_SEMILINEAR_QUADRATIC_RELATION = prove
 (`!(r:R ring) (G:B group) (ac:R->B->B) (fK:C ring) (lam:R->C) (kf:B->C)
    s1 s2 s3 x y z.
        module r (G,ac) /\ ring_homomorphism (r,fK) lam /\
        (!v. v IN group_carrier G ==> kf v IN ring_carrier fK) /\
        (!v v'. v IN group_carrier G /\ v' IN group_carrier G
                ==> kf (group_mul G v v') = ring_add fK (kf v) (kf v')) /\
        (!s v. s IN ring_carrier r /\ v IN group_carrier G
               ==> kf (ac s v) = ring_mul fK (lam s) (kf v)) /\
        s1 IN ring_carrier r /\ s2 IN ring_carrier r /\
        s3 IN ring_carrier r /\
        x IN group_carrier G /\ y IN group_carrier G /\
        z IN group_carrier G /\
        group_mul G (group_mul G (ac s1 x) (group_inv G (ac s2 y)))
                    (ac s3 z) = group_id G
        ==> ring_add fK (ring_mul fK (lam s1) (kf x))
                        (ring_mul fK (lam s3) (kf z)) =
            ring_mul fK (lam s2) (kf y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 2 ths)) THEN
    LABEL_TAC "kc" (el 2 ths) THEN LABEL_TAC "ka" (el 3 ths) THEN
    LABEL_TAC "ks" (el 4 ths) THEN
    MAP_EVERY ASSUME_TAC (fst(chop_list 6 (snd(chop_list 5 ths)))) THEN
    LABEL_TAC "rel" (el 11 ths)) THEN
  MP_TAC(ISPECL [`r:R ring`; `G:B group`; `ac:R->B->B`; `fK:C ring`;
                 `lam:R->C`; `kf:B->C`] MODULE_SEMILINEAR_ID_INV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kid") (LABEL_TAC "kinv")) THEN
  SUBGOAL_THEN
   `(ac:R->B->B) s1 x IN group_carrier G /\ ac s2 y IN group_carrier G /\
    ac s3 z IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP MODULE_SMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lam:R->C) s1 IN ring_carrier fK /\ lam s2 IN ring_carrier fK /\
    lam s3 IN ring_carrier fK /\
    (kf:B->C) x IN ring_carrier fK /\ kf y IN ring_carrier fK /\
    kf z IN ring_carrier fK`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (USE_THEN "kc" MATCH_MP_TAC ORELSE
     (MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `r:R ring`)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_inv G ((ac:R->B->B) s2 y) IN group_carrier G` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul G ((ac:R->B->B) s1 x) (group_inv G (ac s2 y)) IN
    group_carrier G`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "rel" (MP_TAC o AP_TERM `kf:B->C`) THEN
  USE_THEN "kid" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "ka" (fun th -> REWRITE_TAC
   [MATCH_MP th (CONJ
     (ASSUME `group_mul G ((ac:R->B->B) s1 x) (group_inv G (ac s2 y)) IN
              group_carrier G`)
     (ASSUME `(ac:R->B->B) s3 z IN group_carrier G`));
    MATCH_MP th (CONJ
     (ASSUME `(ac:R->B->B) s1 x IN group_carrier G`)
     (ASSUME `group_inv G ((ac:R->B->B) s2 y) IN group_carrier G`))]) THEN
  USE_THEN "kinv" (fun th -> REWRITE_TAC
   [MATCH_MP th (ASSUME `(ac:R->B->B) s2 y IN group_carrier G`)]) THEN
  USE_THEN "ks" (fun th -> REWRITE_TAC
   [MATCH_MP th (CONJ (ASSUME `(s1:R) IN ring_carrier r`)
                      (ASSUME `(x:B) IN group_carrier G`));
    MATCH_MP th (CONJ (ASSUME `(s2:R) IN ring_carrier r`)
                      (ASSUME `(y:B) IN group_carrier G`));
    MATCH_MP th (CONJ (ASSUME `(s3:R) IN ring_carrier r`)
                      (ASSUME `(z:B) IN group_carrier G`))]) THEN
  JFP_RING_TAC `fK:C ring` []);;

(* ------------------------------------------------------------------------- *)
(* Powers in the Tate module are powers in the rational Tate module.         *)
(* ------------------------------------------------------------------------- *)

let JFP_TATE_MODULE_POW = prove
 (`!(G:A group) p x n.
        group_pow (tate_module G p) x n =
        group_pow (FST(rational_tate_module G p)) x n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow; TATE_MODULE_RATIONAL_OPS]);;

(* ------------------------------------------------------------------------- *)
(* The two halves of a theorem "!x1 ... xn. P ==> A /\ B" (the clauses of    *)
(* the frame on kap1 and kap2 are of this form).                             *)
(* ------------------------------------------------------------------------- *)

let JFP_PROJ1,JFP_PROJ2 =
  let proj cj th =
    let vs,bod = strip_forall(concl th) in
    GENL vs (DISCH (lhand bod) (cj (UNDISCH (SPECL vs th)))) in
  proj CONJUNCT1,proj CONJUNCT2;;

(* ------------------------------------------------------------------------- *)
(* The characteristic polynomial of the representation of the frame at a     *)
(* Frobenius element at l not dividing M p, for a, d in ro with              *)
(* lam T_l = iota a and lam <l> iota d = 1, once the determinant is d l:     *)
(* the trace is d a by the quadratic relation of Frobenius on the Tate       *)
(* module, <l> F^2 - T_l F + l = 0, read through kap1 and kap2.              *)
(* ------------------------------------------------------------------------- *)

let JFP_CHARPOLY = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C)
    (M:num) (p:num) lam (rep:(B->B)->R^2^2) kap1 kap2 b0 b1 l a d v m sg.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\
    field_of_fractions (ro,fK) iota /\
    prime l /\ ~(l divides M * p) /\
    a IN ring_carrier ro /\ d IN ring_carrier ro /\
    valuation_lies_over k (v,m) l /\
    is_frobenius_at (rational_field,k) h (v,m) l sg
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let hk = rational_hecke_algebra_one jm p ee
        and vg = FST(rational_tate_module jm p)
        and ts = group_carrier(tate_module jm p)
        and gal = galois_group (rational_field,k) h
        and dia = rational_diamond_one jm p ee in
        ring_homomorphism(hk,fK) lam /\
        ~(b0 = b1) /\
        module_basis hk (vg,(\t y. t y)) {b0,b1} /\
        (!l. prime l /\ ~(l divides M * p)
             ==> !v m. valuation_lies_over k (v,m) l
                 ==> !s. s IN group_carrier gal /\
                         is_frobenius_at (rational_field,k) h
                           (v,m) l s
                         ==> !a b c d.
                               a IN ring_carrier hk /\
                               b IN ring_carrier hk /\
                               c IN ring_carrier hk /\
                               d IN ring_carrier hk /\
                               rational_galois_rep act s b0 =
                               group_mul vg (a b0) (c b1) /\
                               rational_galois_rep act s b1 =
                               group_mul vg (b b0) (d b1)
                               ==> ring_mul hk (dia l)
                                    (ring_sub hk (ring_mul hk a d)
                                                 (ring_mul hk b c)) =
                                   ring_of_num hk l) /\
        group_homomorphism (gal,general_linear_group ro) rep /\
        (!v. v IN group_carrier vg
             ==> kap1 v IN ring_carrier fK /\
                 kap2 v IN ring_carrier fK) /\
        (!v v'. v IN group_carrier vg /\ v' IN group_carrier vg
                ==> kap1 (group_mul vg v v') =
                    ring_add fK (kap1 v) (kap1 v') /\
                    kap2 (group_mul vg v v') =
                    ring_add fK (kap2 v) (kap2 v')) /\
        (!s v. s IN ring_carrier hk /\ v IN group_carrier vg
               ==> kap1 (s v) = ring_mul fK (lam s) (kap1 v) /\
                   kap2 (s v) = ring_mul fK (lam s) (kap2 v)) /\
        (!x0 x1. x0 IN ring_carrier hk /\ x1 IN ring_carrier hk /\
                 kap1 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK /\
                 kap2 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK
                 ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
        (!t. t IN ts
             ==> ?x1 x2. x1 IN ring_carrier ro /\
                         x2 IN ring_carrier ro /\
                         kap1 t = iota x1 /\ kap2 t = iota x2) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        (!x t. x IN group_carrier gal /\ t IN ts
               ==> kap1 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$1$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$1$2)) (kap2 t)) /\
                   kap2 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$2$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$2$2)) (kap2 t))) /\
        (!x a b c d.
             x IN group_carrier gal /\
             a IN ring_carrier hk /\ b IN ring_carrier hk /\
             c IN ring_carrier hk /\ d IN ring_carrier hk /\
             rational_galois_rep act x b0 =
             group_mul vg (a b0) (c b1) /\
             rational_galois_rep act x b1 =
             group_mul vg (b b0) (d b1)
             ==> iota (ring_matrix_det ro (rep x)) =
                 lam (ring_sub hk (ring_mul hk a d) (ring_mul hk b c)))
        ==> lam (rational_hecke_one jm p ee l) = iota a /\
            ring_mul fK (lam (dia l)) (iota d) = ring_1 fK /\
            ring_matrix_det ro (rep sg) = ring_mul ro d (ring_of_num ro l)
            ==> ring_matrix_charpoly ro (rep sg) =
                poly_add ro
                 (poly_sub ro (poly_pow ro (poly_var ro one) 2)
                   (poly_mul ro (poly_const ro (ring_mul ro d a))
                     (poly_var ro one)))
                 (poly_const ro (ring_mul ro d (ring_of_num ro l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  JFP_FRAME_TAC ["hlam"; "p1"; "p2"; "p3"; "p4"; "p7"; "p8"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ta")
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (LABEL_TAC "det"))) THEN
  JFP_SETTING_TAC THEN
  SUBGOAL_THEN
   `(sg:B->B) IN group_carrier(galois_group (rational_field,k) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `is_frobenius_at (rational_field,k:B ring) h (v,m) l sg` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group (rational_field,k:B ring) h`; `ro:R ring`;
    `rep:(B->B)->R^2^2`; `sg:B->B`]
   GROUP_HOMOMORPHISM_INTO_GENERAL_LINEAR_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_MATRIX_CHARPOLY_TRACE_DET_2 th]) THEN
  USE_THEN "det" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `ring_matrix_trace ro ((rep:(B->B)->R^2^2) sg) = ring_mul ro d a`
   (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `~(ring_matrix_det ro ((rep:(B->B)->R^2^2) sg) = ring_0 ro)`
  ASSUME_TAC THENL
   [DISCH_THEN(fun th ->
      UNDISCH_TAC
       `ring_unit ro (ring_matrix_det ro ((rep:(B->B)->R^2^2) sg))` THEN
      REWRITE_TAC[th]) THEN
    REWRITE_TAC[RING_UNIT_0] THEN
    MATCH_MP_TAC INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (JFP_HK
    `!t:jfp_tate. t IN ts
                  ==> (kap1:jfp_tate->C) t IN ring_carrier fK /\
                      (kap2:jfp_tate->C) t IN ring_carrier fK`)
  ASSUME_TAC THENL
   [X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    USE_THEN "p2" MATCH_MP_TAC THEN USE_THEN "sub" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (JFP_HK
    `!t:jfp_tate. t IN ts
                  ==> (rgr:(B->B)->jfp_tate->jfp_tate) sg t IN ts`)
  (LABEL_TAC "ft") THENL
   [X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    MATCH_MP_TAC JFP_GALOIS_TATE_MODULE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`;
    `l:num`] RATIONAL_DIAMOND_ONE_IN_HECKE_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`;
    `l:num`] JFC_RATIONAL_HECKE_ONE_IN_HECKE_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(lam:(jfp_tate->jfp_tate)->C)
      (rational_diamond_one (jone (k:B ring) h M) p
         (hecke_module_one_bar k h M) l) IN ring_carrier fK`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
    EXISTS_TAC (JFP_HK `hk:(jfp_tate->jfp_tate)ring`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `hecke_diamond_commute_bar (k:B ring) h M` ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_DIAMOND_COMMUTE_BAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (JFP_HK
    `!t:jfp_tate.
        t IN ts
        ==> group_mul vg
             (group_mul vg
               (rational_diamond_one (jone (k:B ring) h M) p
                  (hecke_module_one_bar k h M) l
                  ((rgr:(B->B)->jfp_tate->jfp_tate) sg (rgr sg t)))
               (group_inv vg
                 (rational_hecke_one (jone k h M) p
                    (hecke_module_one_bar k h M) l (rgr sg t))))
             (ring_of_num hk l t) = group_id vg`)
  (LABEL_TAC "rel") THENL
   [X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    USE_THEN "ft" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK `(t:jfp_tate) IN ts`)))) THEN
    USE_THEN "ft" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK
      `(rgr:(B->B)->jfp_tate->jfp_tate) sg t IN ts`)))) THEN
    USE_THEN "sub" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK `(t:jfp_tate) IN ts`))) THEN
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK
        `(rgr:(B->B)->jfp_tate->jfp_tate) sg t IN ts`))) THEN
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK
        `(rgr:(B->B)->jfp_tate->jfp_tate) sg (rgr sg t) IN ts`)))) THEN
    USE_THEN "num" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME (JFP_HK `(t:jfp_tate) IN group_carrier vg`))]) THEN
    MP_TAC(ISPECL [`k:B ring`; `h:real->B`]
      FROBENIUS_QUADRATIC_TATE_MODULE_JONE) THEN
    REWRITE_TAC[jone_frobenius_quadratic_hyp] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`M:num`; `p:num`; `l:num`; `v:B->bool`; `m:B->bool`; `sg:B->B`;
      `t:jfp_tate`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[TATE_MODULE_RATIONAL_OPS; JFP_TATE_MODULE_POW] THEN
    ASM_REWRITE_TAC[rational_diamond_one; rational_hecke_one;
                    RESTRICTION] THEN
    REWRITE_TAC[rational_hecke_rep_one; tate_hecke_rep_one;
                rational_galois_rep];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (JFP_HK
    `!t:jfp_tate.
        t IN ts
        ==> ring_add fK
             (ring_mul fK
               ((lam:(jfp_tate->jfp_tate)->C)
                  (rational_diamond_one (jone (k:B ring) h M) p
                     (hecke_module_one_bar k h M) l))
               ((kap1:jfp_tate->C)
                  ((rgr:(B->B)->jfp_tate->jfp_tate) sg (rgr sg t))))
             (ring_mul fK ((iota:R->C) (ring_of_num ro l)) (kap1 t)) =
            ring_mul fK (iota (a:R)) (kap1 (rgr sg t)) /\
            ring_add fK
             (ring_mul fK
               (lam (rational_diamond_one (jone k h M) p
                       (hecke_module_one_bar k h M) l))
               ((kap2:jfp_tate->C) (rgr sg (rgr sg t))))
             (ring_mul fK (iota (ring_of_num ro l)) (kap2 t)) =
            ring_mul fK (iota a) (kap2 (rgr sg t))`)
  ASSUME_TAC THENL
   [X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    USE_THEN "ft" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK `(t:jfp_tate) IN ts`)))) THEN
    USE_THEN "ft" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK
      `(rgr:(B->B)->jfp_tate->jfp_tate) sg t IN ts`)))) THEN
    USE_THEN "sub" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK `(t:jfp_tate) IN ts`))) THEN
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK
        `(rgr:(B->B)->jfp_tate->jfp_tate) sg t IN ts`))) THEN
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK
        `(rgr:(B->B)->jfp_tate->jfp_tate) sg (rgr sg t) IN ts`)))) THEN
    USE_THEN "rel" (fun th ->
      ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK `(t:jfp_tate) IN ts`)))) THEN
    USE_THEN "p2" (fun th ->
      ASSUME_TAC(JFP_PROJ1 th) THEN ASSUME_TAC(JFP_PROJ2 th)) THEN
    USE_THEN "p3" (fun th ->
      ASSUME_TAC(JFP_PROJ1 th) THEN ASSUME_TAC(JFP_PROJ2 th)) THEN
    USE_THEN "p4" (fun th ->
      ASSUME_TAC(JFP_PROJ1 th) THEN ASSUME_TAC(JFP_PROJ2 th)) THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
     (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`)] THEN
    USE_THEN "ta" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "hlam" (fun th ->
      REWRITE_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)]) THEN
    (let qtac kf =
       MP_TAC(ISPECL
        [JFP_HK `hk:(jfp_tate->jfp_tate)ring`; JFP_HK `vg:jfp_tate group`;
         `\(t:jfp_tate->jfp_tate) (y:jfp_tate). t y`; `fK:C ring`;
         `lam:(jfp_tate->jfp_tate)->C`; kf;
         `rational_diamond_one (jone (k:B ring) h M) p
            (hecke_module_one_bar k h M) l`;
         `rational_hecke_one (jone (k:B ring) h M) p
            (hecke_module_one_bar k h M) l`;
         JFP_HK `ring_of_num (hk:(jfp_tate->jfp_tate)ring) l`;
         JFP_HK `(rgr:(B->B)->jfp_tate->jfp_tate) sg (rgr sg t)`;
         JFP_HK `(rgr:(B->B)->jfp_tate->jfp_tate) sg t`; `t:jfp_tate`]
        MODULE_SEMILINEAR_QUADRATIC_RELATION) THEN
       BETA_TAC THEN ANTS_TAC THENL
        [ASM_REWRITE_TAC[RING_OF_NUM]; DISCH_THEN ACCEPT_TAC] in
     CONJ_TAC THENL [qtac `kap1:jfp_tate->C`; qtac `kap2:jfp_tate->C`]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ro:R ring`; `fK:C ring`; `iota:R->C`; JFP_HK `ts:jfp_tate->bool`;
    `kap1:jfp_tate->C`; `kap2:jfp_tate->C`;
    JFP_HK `(rgr:(B->B)->jfp_tate->jfp_tate) sg`;
    `(rep:(B->B)->R^2^2) sg`;
    `(lam:(jfp_tate->jfp_tate)->C)
       (rational_diamond_one (jone (k:B ring) h M) p
          (hecke_module_one_bar k h M) l)`;
    `d:R`; `a:R`; `ring_of_num ro l:R`]
   RING_FRACTION_MATRIX_TRACE_QUADRATIC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_NUM] THEN
    X_GEN_TAC `t:jfp_tate` THEN DISCH_TAC THEN
    USE_THEN "p8" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The fixed vector of the frame at a place (v,m) over q (q exactly divides  *)
(* M, 5 <= M DIV q, q not p), when lam kills the sum of the diamonds that    *)
(* are 1 modulo M DIV q: the vector y of JONE_FIXED_VECTOR, moved into the   *)
(* Tate module by a power p^c, has coordinates x = (x1,x2) in ro under kap1, *)
(* kap2; x is not 0 since y is not in (kernel of lam) vg, the inertia group  *)
(* fixes it, and lam T_q (rep fb x) = q x for the Frobenius elements fb.     *)
(* ------------------------------------------------------------------------- *)

let JFP_VECTOR = (CONV_RULE(TOP_DEPTH_CONV let_CONV) o prove)
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C)
    (M:num) (p:num) lam (rep:(B->B)->R^2^2) kap1 kap2 b0 b1 q v m.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\
    field_of_fractions (ro,fK) iota /\ ring_char ro = 0 /\
    prime q /\ q divides M /\ ~(q EXP 2 divides M) /\ 5 <= M DIV q /\
    ~(p = q) /\ valuation_lies_over k (v,m) q
    ==> let ee = hecke_module_one_bar k h M
        and jm = jone k h M
        and act = \sg. IMAGE (frag_extend (frag_of o
                          IMAGE (laurent_coeffmap (k,k) sg))) in
        let hk = rational_hecke_algebra_one jm p ee
        and vg = FST(rational_tate_module jm p)
        and ts = group_carrier(tate_module jm p)
        and gal = galois_group (rational_field,k) h
        and dia = rational_diamond_one jm p ee in
        ring_homomorphism(hk,fK) lam /\
        ~(b0 = b1) /\
        module_basis hk (vg,(\t y. t y)) {b0,b1} /\
        (!l. prime l /\ ~(l divides M * p)
             ==> !v m. valuation_lies_over k (v,m) l
                 ==> !s. s IN group_carrier gal /\
                         is_frobenius_at (rational_field,k) h
                           (v,m) l s
                         ==> !a b c d.
                               a IN ring_carrier hk /\
                               b IN ring_carrier hk /\
                               c IN ring_carrier hk /\
                               d IN ring_carrier hk /\
                               rational_galois_rep act s b0 =
                               group_mul vg (a b0) (c b1) /\
                               rational_galois_rep act s b1 =
                               group_mul vg (b b0) (d b1)
                               ==> ring_mul hk (dia l)
                                    (ring_sub hk (ring_mul hk a d)
                                                 (ring_mul hk b c)) =
                                   ring_of_num hk l) /\
        group_homomorphism (gal,general_linear_group ro) rep /\
        (!v. v IN group_carrier vg
             ==> kap1 v IN ring_carrier fK /\
                 kap2 v IN ring_carrier fK) /\
        (!v v'. v IN group_carrier vg /\ v' IN group_carrier vg
                ==> kap1 (group_mul vg v v') =
                    ring_add fK (kap1 v) (kap1 v') /\
                    kap2 (group_mul vg v v') =
                    ring_add fK (kap2 v) (kap2 v')) /\
        (!s v. s IN ring_carrier hk /\ v IN group_carrier vg
               ==> kap1 (s v) = ring_mul fK (lam s) (kap1 v) /\
                   kap2 (s v) = ring_mul fK (lam s) (kap2 v)) /\
        (!x0 x1. x0 IN ring_carrier hk /\ x1 IN ring_carrier hk /\
                 kap1 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK /\
                 kap2 (group_mul vg (x0 b0) (x1 b1)) = ring_0 fK
                 ==> lam x0 = ring_0 fK /\ lam x1 = ring_0 fK) /\
        (!t. t IN ts
             ==> ?x1 x2. x1 IN ring_carrier ro /\
                         x2 IN ring_carrier ro /\
                         kap1 t = iota x1 /\ kap2 t = iota x2) /\
        (!n1 n2 w.
             n1 IN ring_carrier ro /\ n2 IN ring_carrier ro /\
             w IN ring_carrier ro /\
             (!t. t IN ts
                  ==> ?e. e IN ring_carrier ro /\
                          ring_add fK (ring_mul fK (iota n1) (kap1 t))
                                      (ring_mul fK (iota n2) (kap2 t)) =
                          iota (ring_mul ro w e))
             ==> (?e. e IN ring_carrier ro /\ n1 = ring_mul ro w e) /\
                 (?e. e IN ring_carrier ro /\ n2 = ring_mul ro w e)) /\
        (!x t. x IN group_carrier gal /\ t IN ts
               ==> kap1 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$1$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$1$2)) (kap2 t)) /\
                   kap2 (rational_galois_rep act x t) =
                   ring_add fK
                    (ring_mul fK (iota (rep x$2$1)) (kap1 t))
                    (ring_mul fK (iota (rep x$2$2)) (kap2 t))) /\
        (!x a b c d.
             x IN group_carrier gal /\
             a IN ring_carrier hk /\ b IN ring_carrier hk /\
             c IN ring_carrier hk /\ d IN ring_carrier hk /\
             rational_galois_rep act x b0 =
             group_mul vg (a b0) (c b1) /\
             rational_galois_rep act x b1 =
             group_mul vg (b b0) (d b1)
             ==> iota (ring_matrix_det ro (rep x)) =
                 lam (ring_sub hk (ring_mul hk a d) (ring_mul hk b c)))
        ==> lam (ring_sum hk {d:num | d < M /\ coprime(d,M) /\
                                      (d == 1) (mod (M DIV q))} dia) =
            ring_0 fK
            ==> ?x:R^2.
                  ring_vector ro x /\
                  ~(x = group_id(ring_vector_group ro)) /\
                  (!sg. sg IN group_carrier
                               (inertia_group (rational_field,k) h
                                  (subring_generated k v) m)
                        ==> ring_matrix_vector_mul ro (rep sg) x = x) /\
                  (!fb n.
                      is_frobenius_at (rational_field,k) h (v,m) q fb /\
                      1 <= n /\ n <= 2
                      ==> ring_mul fK (lam (rational_hecke_one jm p ee q))
                           (iota (ring_matrix_vector_mul ro (rep fb) x$n)) =
                          iota (ring_mul ro (ring_of_num ro q) (x$n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  JFP_FRAME_TAC ["hlam"; "bne"; "bas"; "p1"; "p2"; "p4"; "p5"; "p6"; "p8"] THEN
  DISCH_THEN(LABEL_TAC "ds") THEN
  JFP_SETTING_TAC THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `fK:C ring`; `M:num`; `q:num`; `p:num`;
    `lam:(jfp_tate->jfp_tate)->C`; `v:B->bool`; `m:B->bool`]
   JONE_FIXED_VECTOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:jfp_tate` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "yfix")
     (CONJUNCTS_THEN2 (LABEL_TAC "ynot") (LABEL_TAC "yfrob")))))) THEN
  MP_TAC(ISPECL [`jone (k:B ring) h M`; `p:num`; `y:jfp_tate`]
    RATIONAL_TATE_MODULE_POW_IN_TATE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (MP_TAC o SPEC `c:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  USE_THEN "sub" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME (JFP_HK
    `group_pow (vg:jfp_tate group) y (p EXP c) IN ts`)))) THEN
  USE_THEN "num" (fun th ->
    LABEL_TAC "ny" (MATCH_MP th
      (ASSUME (JFP_HK `(y:jfp_tate) IN group_carrier vg`))) THEN
    LABEL_TAC "nyp" (MATCH_MP th (ASSUME (JFP_HK
      `group_pow (vg:jfp_tate group) y (p EXP c) IN group_carrier vg`)))) THEN
  MP_TAC(ISPECL
   [`jone (k:B ring) h M`; `p:num`; `hecke_module_one_bar (k:B ring) h M`;
    `q:num`] JFC_RATIONAL_HECKE_ONE_IN_HECKE_ALGEBRA) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  USE_THEN "app" (fun th -> ASSUME_TAC(MATCH_MP th (CONJ
   (ASSUME (JFP_HK
     `rational_hecke_one (jone (k:B ring) h M) p
        (hecke_module_one_bar k h M) q IN
      ring_carrier (hk:(jfp_tate->jfp_tate)ring)`))
   (ASSUME (JFP_HK `(y:jfp_tate) IN group_carrier vg`))))) THEN
  USE_THEN "p2" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME (JFP_HK `(y:jfp_tate) IN group_carrier vg`)))) THEN
  USE_THEN "p6" (MP_TAC o SPEC
   (JFP_HK `group_pow (vg:jfp_tate group) y (p EXP c)`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:R` (X_CHOOSE_THEN `x2:R`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "k1") (LABEL_TAC "k2")))))) THEN
  ABBREV_TAC `xv:R^2 = lambda i. if i = 1 then x1 else x2` THEN
  EXISTS_TAC `xv:R^2` THEN
  SUBGOAL_THEN `(xv:R^2)$1 = x1 /\ xv$2 = x2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "xv" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_vector ro (xv:R^2)` ASSUME_TAC THENL
   [REWRITE_TAC[ring_vector; DIMINDEX_2; FORALL_1_2] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x1 = ring_0 ro /\ x2 = ring_0 ro:R)` ASSUME_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~(ring_of_num fK (p EXP c) = ring_0 fK:C)` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP RING_CHAR_MONOMORPHIC_IMAGE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SYM) THEN
      REWRITE_TAC[RING_CHAR_EQ_0] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th; EXP_EQ_0]) THEN
      MP_TAC(SPEC `p:num` PRIME_IMP_NZ) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!z:C. z IN ring_carrier fK /\
            ring_mul fK (ring_of_num fK (p EXP c)) z = ring_0 fK
            ==> z = ring_0 fK`
    (LABEL_TAC "dom") THENL
     [X_GEN_TAC `z:C` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`fK:C ring`; `ring_of_num fK (p EXP c):C`; `z:C`]
        INTEGRAL_DOMAIN_MUL_EQ_0) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[RING_OF_NUM] THEN
        MATCH_MP_TAC FIELD_IMP_INTEGRAL_DOMAIN THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "p4" (MP_TAC o SPECL
     [JFP_HK `ring_of_num (hk:(jfp_tate->jfp_tate)ring) (p EXP c)`;
      `y:jfp_tate`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_NUM]; ALL_TAC] THEN
    USE_THEN "ny" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "hlam" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]) THEN
    REMOVE_THEN "k1" (fun th -> REWRITE_TAC[th]) THEN
    REMOVE_THEN "k2" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_0
     (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`)] THEN
    DISCH_THEN(fun th ->
      REMOVE_THEN "dom" (fun dom ->
        ASSUME_TAC(MATCH_MP dom (CONJ
          (ASSUME `(kap1:jfp_tate->C) y IN ring_carrier fK`)
          (SYM(CONJUNCT1 th)))) THEN
        ASSUME_TAC(MATCH_MP dom (CONJ
          (ASSUME `(kap2:jfp_tate->C) y IN ring_carrier fK`)
          (SYM(CONJUNCT2 th)))))) THEN
    MP_TAC(ISPECL
     [JFP_HK `hk:(jfp_tate->jfp_tate)ring`; JFP_HK `vg:jfp_tate group`;
      `\(t:jfp_tate->jfp_tate) (y:jfp_tate). t y`;
      `b0:jfp_tate`; `b1:jfp_tate`] MODULE_BASIS_PAIR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `y:jfp_tate` o CONJUNCT1 o CONJUNCT2 o
               CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a0:jfp_tate->jfp_tate`
     (X_CHOOSE_THEN `a1:jfp_tate->jfp_tate`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (LABEL_TAC "yeq" o SYM))))) THEN
    USE_THEN "p5" (fun p5 -> USE_THEN "yeq" (fun th ->
      MP_TAC(REWRITE_RULE[th] (SPECL
       [`a0:jfp_tate->jfp_tate`; `a1:jfp_tate->jfp_tate`] p5)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "hlam" (ASSUME_TAC o MATCH_MP RING_IDEAL_RING_KERNEL) THEN
    REMOVE_THEN "ynot" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "yeq" (SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [JFP_HK `hk:(jfp_tate->jfp_tate)ring`; JFP_HK `vg:jfp_tate group`;
      `\(t:jfp_tate->jfp_tate) (y:jfp_tate). t y`;
      `b0:jfp_tate`; `b1:jfp_tate`;
      JFP_HK `ring_kernel ((hk:(jfp_tate->jfp_tate)ring),(fK:C ring))
                          (lam:(jfp_tate->jfp_tate)->C)`;
      `a0:jfp_tate->jfp_tate`; `a1:jfp_tate->jfp_tate`]
     MODULE_IDEAL_PRODUCT_BASIS_PAIR_COORDINATES) THEN
    BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ring_kernel; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (JFP_HK
    `!ge. ge IN group_carrier gal
         ==> ring_matrix_vector_mul ro ((rep:(B->B)->R^2^2) ge) xv$1 IN
             ring_carrier ro /\
             ring_matrix_vector_mul ro (rep ge) xv$2 IN ring_carrier ro /\
             (iota:R->C) (ring_matrix_vector_mul ro (rep ge) xv$1) =
             (kap1:jfp_tate->C)
               ((rgr:(B->B)->jfp_tate->jfp_tate) ge
                  (group_pow vg y (p EXP c))) /\
             iota (ring_matrix_vector_mul ro (rep ge) xv$2) =
             (kap2:jfp_tate->C) (rgr ge (group_pow vg y (p EXP c)))`)
  (LABEL_TAC "mat") THENL
   [X_GEN_TAC `ge:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`galois_group (rational_field,k:B ring) h`; `ro:R ring`;
      `rep:(B->B)->R^2^2`; `ge:B->B`]
     GROUP_HOMOMORPHISM_INTO_GENERAL_LINEAR_GROUP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      GEN_REWRITE_RULE I [RING_MATRIX_2_IN_CARRIER]) THEN
    MP_TAC(ISPECL [`ro:R ring`; `(rep:(B->B)->R^2^2) ge`; `xv:R^2`]
      RING_MATRIX_VECTOR_MUL_COMPONENTS_2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ASSUME `(xv:R^2)$1 = x1`; ASSUME `(xv:R^2)$2 = x2`] THEN
    USE_THEN "p8" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME (JFP_HK `(ge:B->B) IN group_carrier gal`))
     (ASSUME (JFP_HK
       `group_pow (vg:jfp_tate group) y (p EXP c) IN ts`)))]) THEN
    USE_THEN "k1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "k2" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD
              (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`);
             MATCH_MP RING_HOMOMORPHISM_MUL
              (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`);
             RING_ADD; RING_MUL;
             ASSUME `(x1:R) IN ring_carrier ro`;
             ASSUME `(x2:R) IN ring_carrier ro`;
             ASSUME `((rep:(B->B)->R^2^2) ge)$1$1 IN ring_carrier ro`;
             ASSUME `((rep:(B->B)->R^2^2) ge)$1$2 IN ring_carrier ro`;
             ASSUME `((rep:(B->B)->R^2^2) ge)$2$1 IN ring_carrier ro`;
             ASSUME `((rep:(B->B)->R^2^2) ge)$2$2 IN ring_carrier ro`];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[RING_VECTOR_GROUP; CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `sg:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(sg:B->B) IN group_carrier(galois_group (rational_field,k) h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(sg:B->B) IN group_carrier
          (inertia_group (rational_field,k) h (subring_generated k v) m)` THEN
      REWRITE_TAC[inertia_group] THEN
      SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (JFP_HK
      `(rgr:(B->B)->jfp_tate->jfp_tate) sg (group_pow vg y (p EXP c)) =
       group_pow vg y (p EXP c)`)
    (LABEL_TAC "fx") THENL
     [USE_THEN "lin" (MP_TAC o SPEC `sg:B->B`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[module_homomorphism] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP
       (MATCH_MP GROUP_HOMOMORPHISM_POW (CONJUNCT1 th))
       (ASSUME (JFP_HK `(y:jfp_tate) IN group_carrier vg`))]) THEN
      USE_THEN "yfix" (fun th -> REWRITE_TAC[MATCH_MP th
       (ASSUME `(sg:B->B) IN group_carrier
                 (inertia_group (rational_field,k) h
                    (subring_generated k v) m)`)]);
      ALL_TAC] THEN
    USE_THEN "mat" (MP_TAC o SPEC `sg:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "fx" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "k1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "k2" (fun th -> REWRITE_TAC[th]) THEN
    STRIP_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    REWRITE_TAC[ASSUME `(xv:R^2)$1 = x1`; ASSUME `(xv:R^2)$2 = x2`] THEN
    CONJ_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`fb:B->B`; `n:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "nn" o MATCH_MP
     (ARITH_RULE `1 <= n /\ n <= 2 ==> n = 1 \/ n = 2`))) THEN
  SUBGOAL_THEN
   `(fb:B->B) IN group_carrier(galois_group (rational_field,k) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `is_frobenius_at (rational_field,k:B ring) h (v,m) q fb` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M:num`; `p:num`; `fb:B->B`;
                 JFP_HK `group_pow (vg:jfp_tate group) y (p EXP c)`]
    JFP_GALOIS_TATE_MODULE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "sub" (fun sub ->
    ASSUME_TAC(MATCH_MP sub th))) THEN
  SUBGOAL_THEN
   (JFP_HK
    `rational_hecke_one (jone (k:B ring) h M) p
       (hecke_module_one_bar k h M) q
       ((rgr:(B->B)->jfp_tate->jfp_tate) fb (group_pow vg y (p EXP c))) =
     ring_of_num hk q (group_pow vg y (p EXP c))`)
  (LABEL_TAC "kk") THENL
   [USE_THEN "lin" (MP_TAC o SPEC `fb:B->B`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[module_homomorphism] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gh") (LABEL_TAC "ml")) THEN
    USE_THEN "ml" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
     (ASSUME (JFP_HK
       `rational_hecke_one (jone (k:B ring) h M) p
          (hecke_module_one_bar k h M) q IN
        ring_carrier (hk:(jfp_tate->jfp_tate)ring)`))
     (ASSUME (JFP_HK
       `group_pow (vg:jfp_tate group) y (p EXP c) IN
        group_carrier vg`))))]) THEN
    USE_THEN "pw" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ASSUME (JFP_HK
       `rational_hecke_one (jone (k:B ring) h M) p
          (hecke_module_one_bar k h M) q IN
        ring_carrier (hk:(jfp_tate->jfp_tate)ring)`))
     (ASSUME (JFP_HK `(y:jfp_tate) IN group_carrier vg`)))]) THEN
    USE_THEN "gh" (fun th -> REWRITE_TAC[MATCH_MP
     (MATCH_MP GROUP_HOMOMORPHISM_POW th)
     (ASSUME (JFP_HK
       `rational_hecke_one (jone (k:B ring) h M) p
          (hecke_module_one_bar k h M) q (y:jfp_tate) IN
        group_carrier vg`))]) THEN
    USE_THEN "yfrob" (fun th -> REWRITE_TAC[MATCH_MP th
     (ASSUME `is_frobenius_at (rational_field,k:B ring) h (v,m) q fb`)]) THEN
    USE_THEN "nyp" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MATCH_MP GROUP_POW_POW
     (ASSUME (JFP_HK `(y:jfp_tate) IN group_carrier vg`))] THEN
    AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM;
    ALL_TAC] THEN
  USE_THEN "mat" (MP_TAC o SPEC `fb:B->B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "m1") (LABEL_TAC "m2")))) THEN
  SUBGOAL_THEN
   `ring_mul fK
     ((lam:(jfp_tate->jfp_tate)->C)
        (rational_hecke_one (jone (k:B ring) h M) p
           (hecke_module_one_bar k h M) q))
     ((iota:R->C)
        (ring_matrix_vector_mul ro ((rep:(B->B)->R^2^2) fb) xv$1)) =
    iota (ring_mul ro (ring_of_num ro q) x1) /\
    ring_mul fK
     (lam (rational_hecke_one (jone k h M) p
             (hecke_module_one_bar k h M) q))
     (iota (ring_matrix_vector_mul ro (rep fb) xv$2)) =
    iota (ring_mul ro (ring_of_num ro q) x2)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "m1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "m2" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC
     [MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`))
        (CONJ (ISPECL [`ro:R ring`; `q:num`] RING_OF_NUM)
              (ASSUME `(x1:R) IN ring_carrier ro`));
      MATCH_MP (MATCH_MP RING_HOMOMORPHISM_MUL
        (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`))
        (CONJ (ISPECL [`ro:R ring`; `q:num`] RING_OF_NUM)
              (ASSUME `(x2:R) IN ring_carrier ro`));
      MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
        (ASSUME `ring_homomorphism (ro:R ring,fK:C ring) iota`)] THEN
    USE_THEN "k1" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "k2" (fun th -> REWRITE_TAC[GSYM th]) THEN
    USE_THEN "p4" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
     (ASSUME (JFP_HK
       `rational_hecke_one (jone (k:B ring) h M) p
          (hecke_module_one_bar k h M) q IN
        ring_carrier (hk:(jfp_tate->jfp_tate)ring)`))
     (ASSUME (JFP_HK
       `(rgr:(B->B)->jfp_tate->jfp_tate) fb (group_pow vg y (p EXP c)) IN
        group_carrier vg`))))]) THEN
    USE_THEN "kk" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "p4" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
     (ISPECL [JFP_HK `hk:(jfp_tate->jfp_tate)ring`; `q:num`] RING_OF_NUM)
     (ASSUME (JFP_HK
       `group_pow (vg:jfp_tate group) y (p EXP c) IN
        group_carrier vg`)))]) THEN
    USE_THEN "hlam" (fun th ->
      REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th]);
    ALL_TAC] THEN
  REMOVE_THEN "nn" (DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ASSUME `(xv:R^2)$1 = x1`; ASSUME `(xv:R^2)$2 = x2`] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* A lemma on the frame applied at the variables of the frame (extras: its   *)
(* further arguments): its hypotheses, then the frame itself, are discharged *)
(* from the assumptions.                                                     *)
(* ------------------------------------------------------------------------- *)

let JFP_CLAUSE_TAC extras th : tactic =
  MP_TAC(ISPECL
   ([`k:B ring`; `h:real->B`; `ro:R ring`; `fK:C ring`; `iota:R->C`;
     `M:num`; `p:num`; `lam:(jfp_tate->jfp_tate)->C`;
     `rep:(B->B)->R^2^2`; `kap1:jfp_tate->C`; `kap2:jfp_tate->C`;
     `b0:jfp_tate`; `b1:jfp_tate`] @ extras) th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The point form. In the setting of the theorem on the fixed vector, for a  *)
(* discrete valuation ring ro of characteristic 0 with field of fractions fK *)
(* (by iota) over the p-adic integers (by i0) in which p is not a unit, and  *)
(* lam a ring homomorphism of hk into fK that is iota o i0 on the p-adic     *)
(* integers and kills the sum of the diamonds = 1 modulo M DIV q: a          *)
(* representation r of the absolute Galois group in GL_2(ro), adic for the   *)
(* maximal ideal, unramified at the primes l not dividing M p, with          *)
(* determinant d l at a Frobenius element at such l when lam <l> iota d = 1, *)
(* and characteristic polynomial X^2 - d a X + d l when also                 *)
(* lam T_l = iota a; and at every place over q a nonzero vector x of ro^2    *)
(* fixed by the inertia group with lam T_q (r fb x) = q x, component by      *)
(* component in fK, for the Frobenius elements fb. The representation is     *)
(* the one of the lattice spanned by the Tate module in the plane fK^2.      *)
(* ------------------------------------------------------------------------- *)

let JONE_FIXED_POINT = prove
 (`!(k:B ring) (h:real->B) (ro:R ring) (fK:C ring) (iota:R->C)
   (M:num) (q:num) (p:num) i0 lam.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ prime p /\ prime q /\ q divides M /\
    ~(q EXP 2 divides M) /\ 5 <= M DIV q /\ ~(p = q) /\
    DVR ro /\ ring_char ro = 0 /\ field_of_fractions (ro,fK) iota /\
    ring_homomorphism(padic_integer_ring p,ro) i0 /\
    ~(ring_unit ro (ring_of_num ro p))
    ==> let ee = hecke_module_one_bar k h M
        and vm = rational_tate_module (jone k h M) p
        and ds = {d:num | d < M /\ coprime(d,M) /\
                          (d == 1) (mod (M DIV q))} in
        let hk = rational_hecke_algebra_one (jone k h M) p ee
        and dia = rational_diamond_one (jone k h M) p ee
        and tl = rational_hecke_one (jone k h M) p ee in
        ring_homomorphism(hk,fK) lam /\
        (!z. z IN ring_carrier(padic_integer_ring p)
             ==> lam (RESTRICTION (group_carrier(FST vm))
                       (SND vm (padic_integer_inclusion p z))) =
                 iota (i0 z)) /\
        lam (ring_sum hk ds dia) = ring_0 fK
        ==> ?r:(B->B)->R^2^2.
             (!j. maximal_ideal ro j
                  ==> galois_rep_adic (rational_field,k) h ro j r) /\
             (!l a d v m sg.
                prime l /\ ~(l divides M * p) /\
                a IN ring_carrier ro /\ d IN ring_carrier ro /\
                lam (tl l) = iota a /\
                ring_mul fK (lam (dia l)) (iota d) = ring_1 fK /\
                valuation_lies_over k (v,m) l /\
                is_frobenius_at (rational_field,k) h (v,m) l sg
                ==> ring_matrix_charpoly ro (r sg) =
                    poly_add ro
                     (poly_sub ro (poly_pow ro (poly_var ro one) 2)
                       (poly_mul ro (poly_const ro (ring_mul ro d a))
                         (poly_var ro one)))
                     (poly_const ro (ring_mul ro d (ring_of_num ro l)))) /\
             (!l. prime l /\ ~(l divides M * p)
                  ==> galois_rep_unramified_at (rational_field,k) h
                        (general_linear_group ro) r l) /\
             (!l d v m sg.
                prime l /\ ~(l divides M * p) /\
                d IN ring_carrier ro /\
                ring_mul fK (lam (dia l)) (iota d) = ring_1 fK /\
                valuation_lies_over k (v,m) l /\
                is_frobenius_at (rational_field,k) h (v,m) l sg
                ==> ring_matrix_det ro (r sg) =
                    ring_mul ro d (ring_of_num ro l)) /\
             (!v m. valuation_lies_over k (v,m) q
                    ==> ?x:R^2.
                          ring_vector ro x /\
                          ~(x = group_id(ring_vector_group ro)) /\
                          (!sg. sg IN group_carrier
                                       (inertia_group (rational_field,k) h
                                          (subring_generated k v) m)
                                ==> ring_matrix_vector_mul ro (r sg) x = x) /\
                          (!fb n.
                              is_frobenius_at (rational_field,k) h
                                (v,m) q fb /\
                              1 <= n /\ n <= 2
                              ==> ring_mul fK (lam (tl q))
                                   (iota (ring_matrix_vector_mul ro
                                            (r fb) x$n)) =
                                  iota (ring_mul ro (ring_of_num ro q)
                                                    (x$n))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cmp") (LABEL_TAC "ds"))) THEN
  SUBGOAL_THEN `PID (ro:R ring) /\ local_ring ro` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `DVR (ro:R ring)` THEN SIMP_TAC[DVR]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:B ring`; `h:real->B`; `ro:R ring`; `fK:C ring`; `iota:R->C`;
    `M:num`; `p:num`; `i0:(num->int->bool)->R`;
    `lam:(jfp_tate->jfp_tate)->C`] JFP_REPRESENTATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rep:(B->B)->R^2^2`
   (X_CHOOSE_THEN `kap1:jfp_tate->C` (X_CHOOSE_THEN `kap2:jfp_tate->C`
     (X_CHOOSE_THEN `b0:jfp_tate` (X_CHOOSE_THEN `b1:jfp_tate`
       (LABEL_TAC "fr")))))) THEN
  EXISTS_TAC `rep:(B->B)->R^2^2` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:R->bool` THEN DISCH_TAC THEN
    JFP_CLAUSE_TAC [`j:R->bool`] JFP_ADIC THEN
    DISCH_THEN ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
     [`l:num`; `a:R`; `d:R`; `v:B->bool`; `m:B->bool`; `sg:B->B`] THEN
    STRIP_TAC THEN
    JFP_CLAUSE_TAC
     [`l:num`; `d:R`; `v:B->bool`; `m:B->bool`; `sg:B->B`]
     JFP_DETERMINANT THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    JFP_CLAUSE_TAC
     [`l:num`; `a:R`; `d:R`; `v:B->bool`; `m:B->bool`; `sg:B->B`]
     JFP_CHARPOLY THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    JFP_CLAUSE_TAC [`l:num`] JFP_UNRAMIFIED THEN
    DISCH_THEN ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
     [`l:num`; `d:R`; `v:B->bool`; `m:B->bool`; `sg:B->B`] THEN
    STRIP_TAC THEN
    JFP_CLAUSE_TAC
     [`l:num`; `d:R`; `v:B->bool`; `m:B->bool`; `sg:B->B`]
     JFP_DETERMINANT THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
    JFP_CLAUSE_TAC [`q:num`; `v:B->bool`; `m:B->bool`] JFP_VECTOR THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

remove_type_abbrev "jfp_tate";;
the_interface := mg_jone_fixed_point_saved_interface;;
type_invention_error := mg_jone_fixed_point_saved_tie;;
