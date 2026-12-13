(* ========================================================================= *)
(* Slices, separation, saturation and compactness for the twisted            *)
(* conjugation of GL2 over a cyclic pair of local fields of degree 2 or 3    *)
(* (the matching functions at the non-split bad places of GL2;               *)
(* Langlands-Tunnell).                                                       *)
(*                                                                           *)
(* Notation: (rk,fk), (rl,fl), j, s, n a local_cyclic_pair; GL = GL2(rl),    *)
(* SM = ring_matrix_map s, JM = ring_matrix_map j, N = the twisted norm      *)
(* sigma_norm_pow GL SM n, TC(d) = twisted_centralizer GL SM d, OM(e) =      *)
(* gl2_unipotent_tube (rl,fl) e, X_c(e) = twisted_norm_tube (rl,fl) s n c e. *)
(*                                                                           *)
(* Proved here (the eight main theorems):                                    *)
(*  TWISTED_NORM_TUBE_CLOPEN     X_c(e) is open, closed, invariant under     *)
(*                               twisted conjugation, monotone in e.         *)
(*  CENTRAL_SLICE_SEPARATION     for N(d0) = the scalar j z: two points of   *)
(*  CENTRAL_SLICE_CENTRALIZER    the slice u d0 (u in TC(d0) meet OM(r)) are *)
(*  CENTRAL_SLICE_SATURATION     twisted conjugate only by elements of       *)
(*  CENTRAL_SLICE_COMPACT        TC(d0); TC(u d0); X_(j z)(r |n|) is the set *)
(*                               of the twisted conjugates of the slice;     *)
(*                               compactness modulo TC(d0).                  *)
(*  REGULAR_SLICE_CHART          for N(d0) = JM c0, c0 regular: continuous   *)
(*  REGULAR_SLICE_SEPARATION     b, t near d0 with d = b (JM (t d) d0)       *)
(*                               SM(b)^-1; TC(d0) = JM(centralizer of c0);   *)
(*                               separation on a neighbourhood of 1 there.   *)
(*  GL2_REGULAR_CONJUGATION_CHART  a continuous conjugation of the elements  *)
(*                               near a regular t0 into the centralizer.     *)
(*                                                                           *)
(* How. Central case: N(u d0) = z u^n for u in TC(d0); the n-th power is     *)
(* injective on OM(r) and maps it onto OM(r |n|) (root of cbd_bad_root.ml),  *)
(* so norms separate the points of the slice and ta = root(z^-1 N d) lies in *)
(* TC(d) with N(ta^-1 d) = z; equal norms are twisted conjugate              *)
(* (cbd_bad_normclass.ml), which gives the saturation. The local slices are  *)
(* explicit: Hilbert 90 by averaging, b = (1/n) sum_i N_i(d') N_i(d0)^-1, is *)
(* continuous in d' = ta^-1 d and satisfies d' s(b) = b d0; compactness      *)
(* follows by a finite subcover. Regular case: the square root near 1 comes  *)
(* from the root of cbd_bad_root.ml at                                       *)
(* exponent 2 on scalar matrices; the chart of GL2 at a regular t0 is        *)
(* g |-> (t, y) with t = al + w t0 (w the square root of disc g / disc t0)   *)
(* and y = m(t0)^-1 m for the intertwiner m = t + g - trace g; the slice     *)
(* chart combines this chart at N(d), the n-th root and the averaging map    *)
(* on the commutative centralizer; uniqueness uses the coordinate            *)
(* B(x) = (x11 - x22)(p11 - p22) + 2 (x12 p21 + x21 p12) of the commutant.   *)
(*                                                                           *)
(* The theorems of cbd_bad_localpair.ml, cbd_bad_root.ml and                 *)
(* cbd_bad_normclass.ml are used.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 68 of the 69 theorems of this file are kept.  *)

let cbd_bad_slice_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_bad_defs.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_localpair.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_root.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_normclass.ml";;
type_invention_error := false;;
needs "FLT/cbd_bad_descent.ml";;
type_invention_error := true;;
let cbd_bad_slice_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Tactics for instances of implications. An instance of an assumption that  *)
(* is put in front of the goal is rewritten to T by ASM_REWRITE_TAC (the     *)
(* assumption itself matches it), so the antecedent is proved as a subgoal   *)
(* and only the consequent is put in front of the goal.                      *)
(* ------------------------------------------------------------------------- *)

let cbdsl_ants_tac (tac:tactic) th : tactic =
  SUBGOAL_THEN (lhand(concl th)) (fun ath -> MP_TAC(MP th ath)) THENL
   [tac; ALL_TAC];;

let cbdsl_asm_tac th : tactic =
  cbdsl_ants_tac (ASM_REWRITE_TAC[] THEN NO_TAC) th;;

let cbdsl_inst lab tms : tactic =
  USE_THEN lab (cbdsl_asm_tac o SPECL tms);;

let cbdsl_inst_gen lab tms (tac:tactic) : tactic =
  USE_THEN lab (cbdsl_ants_tac tac o SPECL tms);;

(* ------------------------------------------------------------------------- *)
(* Carrier memberships in a group from the assumptions, by GROUP_MUL,        *)
(* GROUP_INV, GROUP_POW, GROUP_ID and the implications among the             *)
(* assumptions (the simplifier proves side conditions to depth 3 only).      *)
(* ------------------------------------------------------------------------- *)

let rec (cbdsl_mem_tac:tactic) = fun g ->
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   MATCH_ACCEPT_TAC GROUP_ID ORELSE
   (MATCH_MP_TAC GROUP_MUL THEN CONJ_TAC THEN cbdsl_mem_tac) ORELSE
   (MATCH_MP_TAC GROUP_INV THEN cbdsl_mem_tac) ORELSE
   (MATCH_MP_TAC GROUP_POW THEN cbdsl_mem_tac) ORELSE
   FIRST_ASSUM(fun th ->
     if is_imp(snd(strip_forall(concl th)))
     then MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN cbdsl_mem_tac
     else NO_TAC)) g;;

(* ------------------------------------------------------------------------- *)
(* GROUP_TAC proves u = v ==> s = t only when the two relations are          *)
(* equivalent; this variant also covers the case that s = t is an identity.  *)
(* ------------------------------------------------------------------------- *)

let (cbdsl_group_tac:tactic) =
  GROUP_TAC ORELSE (DISCH_THEN(K ALL_TAC) THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* Substitute the assumption with the given left side; generalize compound   *)
(* terms of a group (their carrier memberships must be among the             *)
(* assumptions) before GROUP_TAC.                                            *)
(* ------------------------------------------------------------------------- *)

let cbdsl_subst1_tac tm : tactic =
  FIRST_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = tm));;

let cbdsl_atoms_tac (atoms:(term*term)list) : tactic =
  MAP_EVERY (fun (t,v) ->
    W(fun (asl,w) ->
      let th = snd(find (fun (_,th) ->
        let c = concl th in
        is_binary "IN" c && lhand c = t &&
        can (term_match [] `group_carrier (G:Z group)`) (rand c)) asl) in
      MP_TAC th THEN SPEC_TAC(t,v))) atoms THEN
  REPEAT(GEN_TAC ORELSE DISCH_TAC);;

(* ========================================================================= *)
(* General lemmas (no constant of cbd_bad_defs.ml). Groups and twisted       *)
(* norms.                                                                    *)
(* ========================================================================= *)

(* What a group homomorphism does with the carrier, the identity,            *)
(* inverses and products.                                                    *)

let CBDSL_HOM = prove
 (`!G G' (f:A->B).
        group_homomorphism (G,G') f
        ==> (!x. x IN group_carrier G ==> f x IN group_carrier G') /\
            f (group_id G) = group_id G' /\
            (!x. x IN group_carrier G
                 ==> f(group_inv G x) = group_inv G' (f x)) /\
            (!x y. x IN group_carrier G /\ y IN group_carrier G
                   ==> f(group_mul G x y) = group_mul G' (f x) (f y))`,
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[]);;

(* The twisted norm of length 2 and 3.                                       *)

let CBDSL_SIGMA_NORM_POW_2_3 = prove
 (`!G (s:A->A) x.
        group_homomorphism (G,G) s /\ x IN group_carrier G
        ==> sigma_norm_pow G s 2 x = group_mul G x (s x) /\
            sigma_norm_pow G s 3 x =
            group_mul G x (s (group_mul G x (s x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; sigma_norm_pow] THEN
  ASM_SIMP_TAC[GROUP_MUL_RID]);;

(* The twisted norm is multiplicative on a commutative s-stable subgroup.    *)

let CBDSL_SIGMA_NORM_POW_MUL_COMMUTING = prove
 (`!G (s:A->A) (c:A->bool) n x y.
        group_homomorphism (G,G) s /\ c subgroup_of G /\
        (!x. x IN c ==> s x IN c) /\ x IN c /\ y IN c /\
        (!x y. x IN c /\ y IN c ==> group_mul G x y = group_mul G y x)
        ==> sigma_norm_pow G s n x IN c /\
            sigma_norm_pow G s n y IN c /\
            sigma_norm_pow G s n (group_mul G x y) =
            group_mul G (sigma_norm_pow G s n x) (sigma_norm_pow G s n y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let comm = last(CONJUNCTS th) in
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
    SUBGOAL_THEN `!x:A. x IN c ==> x IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[sigma_norm_pow] THENL
     [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
    FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `(s:A->A) (sigma_norm_pow G s n x) IN c /\
      (s:A->A) (sigma_norm_pow G s n y) IN c`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`y:A`; `(s:A->A) (sigma_norm_pow G s n x)`] comm) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G /\
      (s:A->A) (sigma_norm_pow G s n x) IN group_carrier G /\
      (s:A->A) (sigma_norm_pow G s n y) IN group_carrier G`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`(s:A->A) (sigma_norm_pow G s n y)`,`sy:A`) THEN
    SPEC_TAC(`(s:A->A) (sigma_norm_pow G s n x)`,`sx:A`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN GROUP_TAC));;

(* ------------------------------------------------------------------------- *)
(* The general linear group; sums of matrices; the averaging                 *)
(* elements of Hilbert's theorem 90.                                         *)
(* ------------------------------------------------------------------------- *)

(* The operations of the general linear group; scalar matrices;              *)
(* conjugation invariance of trace and determinant.                          *)

let CBDSL_GL_OPS = prove
 (`(!r:A ring. group_id(general_linear_group r:(A^N^N)group) =
               ring_matrix_1 r) /\
   (!r:A ring. group_inv(general_linear_group r:(A^N^N)group) =
               ring_matrix_inv r) /\
   (!r:A ring. group_mul(general_linear_group r:(A^N^N)group) =
               ring_matrix_mul r)`,
  REWRITE_TAC[GENERAL_LINEAR_GROUP]);;

let CBDSL_SCALAR_GL = prove
 (`!r (c:A).
        ring_unit r c
        ==> (ring_matrix_scalar r c:A^N^N) IN
            group_carrier(general_linear_group r) /\
            group_inv (general_linear_group r) (ring_matrix_scalar r c:A^N^N) =
            ring_matrix_scalar r (ring_inv r c) /\
            (!y:A^N^N.
                y IN group_carrier(general_linear_group r)
                ==> group_mul (general_linear_group r)
                      (ring_matrix_scalar r c) y =
                    group_mul (general_linear_group r)
                      y (ring_matrix_scalar r c))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_INV) THEN
  ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_LINV_UNIQUE THEN
    ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
    REWRITE_TAC[CBDSL_GL_OPS] THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_INV; RING_MUL_RINV;
                 RING_MATRIX_SCALAR_1];
    X_GEN_TAC `y:A^N^N` THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP; CBDSL_GL_OPS] THEN
    STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_SCALAR_CENTRAL THEN
    ASM_REWRITE_TAC[]]);;

(* Sums of matrices.                                                         *)

let CBDSL_RING_MATRIX_ADD_SYM = prove
 (`!r (m1:A^N^M) (m2:A^N^M).
        ring_matrix r m1 /\ ring_matrix r m2
        ==> ring_matrix_add r m1 m2 = ring_matrix_add r m2 m1`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_ADD_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[]);;

let CBDSL_RING_MATRIX_ADD_ASSOC = prove
 (`!r (m1:A^N^M) (m2:A^N^M) (m3:A^N^M).
        ring_matrix r m1 /\ ring_matrix r m2 /\ ring_matrix r m3
        ==> ring_matrix_add r m1 (ring_matrix_add r m2 m3) =
            ring_matrix_add r (ring_matrix_add r m1 m2) m3`,
  REWRITE_TAC[ring_matrix] THEN REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_ADD_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_ADD_ASSOC THEN ASM_SIMP_TAC[]);;

(* The rules for ring_matrix_map of a ring endomorphism, from the            *)
(* homomorphism theorem hom.                                                 *)

let cbdsl_map_rules hom =
  [MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_MAP_MUL) hom;
   MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_MAP_ADD) hom;
   MATCH_MP RING_MATRIX_MAP_SCALAR hom;
   MATCH_MP RING_MATRIX_MAP_1 hom];;

(* Hilbert 90 by averaging, degree 2: if d = e1 d0 and d s(e1) = d0, then    *)
(* b = c (1 + e1) satisfies d s(b) = b d0 (c a scalar fixed by s).           *)

let CBDSL_HILBERT90_2 = prove
 (`!r (s:A->A) c (d:A^N^N) (d0:A^N^N) (e1:A^N^N).
        ring_homomorphism (r,r) s /\ c IN ring_carrier r /\ s c = c /\
        ring_matrix r d /\ ring_matrix r d0 /\ ring_matrix r e1 /\
        ring_matrix_mul r e1 d0 = d /\
        ring_matrix_mul r d (ring_matrix_map s e1) = d0
        ==> ring_matrix_mul r d
              (ring_matrix_map s
                (ring_matrix_mul r (ring_matrix_scalar r c)
                  (ring_matrix_add r (ring_matrix_1 r) e1))) =
            ring_matrix_mul r
              (ring_matrix_mul r (ring_matrix_scalar r c)
                (ring_matrix_add r (ring_matrix_1 r) e1)) d0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix r (ring_matrix_map (s:A->A) (e1:A^N^N):A^N^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `r:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun hom ->
    ASM_SIMP_TAC(cbdsl_map_rules hom @
     [RING_MATRIX_1; RING_MATRIX_SCALAR; RING_MATRIX_ADD;
      RING_MATRIX_MUL])) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_RSCALAR; RING_MATRIX_ADD; RING_MATRIX_1;
               RING_MATRIX_MUL_ADD; RING_MATRIX_MUL_RID;
               RING_MATRIX_MUL_LID; GSYM RING_MATRIX_MUL_ASSOC;
               RING_MATRIX_SCALAR] THEN
  MATCH_MP_TAC CBDSL_RING_MATRIX_ADD_SYM THEN
  REWRITE_TAC[RING_MATRIX_MUL]);;

(* Degree 3: if d = e1 d0, d s(e1) = e2 d0 and d s(e2) = d0, then            *)
(* b = c (1 + e1 + e2) satisfies d s(b) = b d0.                              *)

let CBDSL_HILBERT90_3 = prove
 (`!r (s:A->A) c (d:A^N^N) (d0:A^N^N) (e1:A^N^N) (e2:A^N^N).
        ring_homomorphism (r,r) s /\ c IN ring_carrier r /\ s c = c /\
        ring_matrix r d /\ ring_matrix r d0 /\ ring_matrix r e1 /\
        ring_matrix r e2 /\
        ring_matrix_mul r e1 d0 = d /\
        ring_matrix_mul r d (ring_matrix_map s e1) =
        ring_matrix_mul r e2 d0 /\
        ring_matrix_mul r d (ring_matrix_map s e2) = d0
        ==> ring_matrix_mul r d
              (ring_matrix_map s
                (ring_matrix_mul r (ring_matrix_scalar r c)
                  (ring_matrix_add r (ring_matrix_1 r)
                    (ring_matrix_add r e1 e2)))) =
            ring_matrix_mul r
              (ring_matrix_mul r (ring_matrix_scalar r c)
                (ring_matrix_add r (ring_matrix_1 r)
                  (ring_matrix_add r e1 e2))) d0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix r (ring_matrix_map (s:A->A) (e1:A^N^N):A^N^N) /\
    ring_matrix r (ring_matrix_map (s:A->A) (e2:A^N^N):A^N^N)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun hom ->
    ASM_SIMP_TAC(cbdsl_map_rules hom @
     [RING_MATRIX_1; RING_MATRIX_SCALAR; RING_MATRIX_ADD;
      RING_MATRIX_MUL])) THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_RSCALAR; RING_MATRIX_ADD; RING_MATRIX_1;
               RING_MATRIX_MUL_ADD; RING_MATRIX_MUL_RID;
               RING_MATRIX_MUL_LID; GSYM RING_MATRIX_MUL_ASSOC;
               RING_MATRIX_SCALAR; RING_MATRIX_MUL] THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `ring_matrix_mul r (ring_matrix_scalar r c) (d:A^N^N):A^N^N`;
    `ring_matrix_mul r (ring_matrix_scalar r c)
       (ring_matrix_mul r (e2:A^N^N) (d0:A^N^N)):A^N^N`;
    `ring_matrix_mul r (ring_matrix_scalar r c) (d0:A^N^N):A^N^N`]
   CBDSL_RING_MATRIX_ADD_ASSOC) THEN
  REWRITE_TAC[RING_MATRIX_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CBDSL_RING_MATRIX_ADD_SYM THEN
  SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_MUL]);;

(* A matrix that commutes with m commutes with c (1 + m); sums.              *)

let CBDSL_COMMUTES_ADD = prove
 (`!r (x:A^N^N) (m1:A^N^N) (m2:A^N^N).
        ring_matrix r x /\ ring_matrix r m1 /\ ring_matrix r m2 /\
        ring_matrix_mul r x m1 = ring_matrix_mul r m1 x /\
        ring_matrix_mul r x m2 = ring_matrix_mul r m2 x
        ==> ring_matrix_mul r x (ring_matrix_add r m1 m2) =
            ring_matrix_mul r (ring_matrix_add r m1 m2) x`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_MUL_ADD]);;

let CBDSL_COMMUTES_AVERAGE = prove
 (`!r c (x:A^N^N) (m:A^N^N).
        c IN ring_carrier r /\ ring_matrix r x /\ ring_matrix r m /\
        ring_matrix_mul r x m = ring_matrix_mul r m x
        ==> ring_matrix_mul r x
              (ring_matrix_mul r (ring_matrix_scalar r c)
                (ring_matrix_add r (ring_matrix_1 r) m)) =
            ring_matrix_mul r
              (ring_matrix_mul r (ring_matrix_scalar r c)
                (ring_matrix_add r (ring_matrix_1 r) m)) x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_RSCALAR; RING_MATRIX_ADD; RING_MATRIX_1;
               RING_MATRIX_MUL_ADD; RING_MATRIX_MUL_RID;
               RING_MATRIX_MUL_LID; GSYM RING_MATRIX_MUL_ASSOC;
               RING_MATRIX_SCALAR]);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices: the entries of c (1 + m); c (1 + 1) = 1 for 2 c = 1 and   *)
(* c (1 + (1 + 1)) = 1 for 3 c = 1.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_AVERAGE_MAT2 = prove
 (`!r c (m:A^2^2).
        c IN ring_carrier r /\ ring_matrix r m
        ==> ring_matrix_mul r (ring_matrix_scalar r c)
              (ring_matrix_add r (ring_matrix_1 r) m) =
            ring_mat2 (ring_mul r c (ring_add r (ring_1 r) (m$1$1)))
                      (ring_mul r c (m$1$2))
                      (ring_mul r c (m$2$1))
                      (ring_mul r c (ring_add r (ring_1 r) (m$2$2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_1_MAT2;
              CBDROOT_RING_MATRIX_ADD_MAT2] THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let CBDSL_AVERAGE_ONE = prove
 (`(!r c:A.
        c IN ring_carrier r /\ ring_mul r (ring_of_num r 2) c = ring_1 r
        ==> ring_matrix_mul r (ring_matrix_scalar r c)
              (ring_matrix_add r (ring_matrix_1 r) (ring_matrix_1 r)) =
            (ring_matrix_1 r:A^2^2)) /\
   (!r c:A.
        c IN ring_carrier r /\ ring_mul r (ring_of_num r 3) c = ring_1 r
        ==> ring_matrix_mul r (ring_matrix_scalar r c)
              (ring_matrix_add r (ring_matrix_1 r)
                (ring_matrix_add r (ring_matrix_1 r) (ring_matrix_1 r))) =
            (ring_matrix_1 r:A^2^2))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2; RING_MATRIX_1_MAT2;
              CBDROOT_RING_MATRIX_ADD_MAT2] THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* 2 x 2 matrices: two matrices t, g with the same trace and determinant are *)
(* intertwined by m = t + g - trace g; the element al + w p of the algebra   *)
(* generated by p, its trace and determinant, what commutes with p commutes  *)
(* with it; the coordinate B(x) of a matrix x that commutes with p.          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_INTERTWINE_MAT2 = prove
 (`!r a b c d a' b' c' d':A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r /\
        a' IN ring_carrier r /\ b' IN ring_carrier r /\
        c' IN ring_carrier r /\ d' IN ring_carrier r /\
        ring_add r a d = ring_add r a' d' /\
        ring_sub r (ring_mul r a d) (ring_mul r b c) =
        ring_sub r (ring_mul r a' d') (ring_mul r b' c')
        ==> ring_matrix_mul r (ring_mat2 a b c d)
              (ring_mat2 (ring_sub r (ring_add r a a') (ring_add r a' d'))
                         (ring_add r b b') (ring_add r c c')
                         (ring_sub r (ring_add r d d') (ring_add r a' d'))) =
            ring_matrix_mul r
              (ring_mat2 (ring_sub r (ring_add r a a') (ring_add r a' d'))
                         (ring_add r b b') (ring_add r c c')
                         (ring_sub r (ring_add r d d') (ring_add r a' d')))
              (ring_mat2 a' b' c' d')`,
  REPEAT STRIP_TAC THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC);;

let CBDSL_TORUS_TRACE_DET = prove
 (`!r h w a a' al D0 p11 p12 p21 p22:A.
        h IN ring_carrier r /\ w IN ring_carrier r /\
        a IN ring_carrier r /\ a' IN ring_carrier r /\
        al IN ring_carrier r /\ D0 IN ring_carrier r /\
        p11 IN ring_carrier r /\ p12 IN ring_carrier r /\
        p21 IN ring_carrier r /\ p22 IN ring_carrier r /\
        ring_mul r (ring_of_num r 2) h = ring_1 r /\
        ring_sub r (ring_mul r (ring_add r p11 p22) (ring_add r p11 p22))
          (ring_mul r (ring_of_num r 4)
            (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21))) = D0 /\
        ring_mul r (ring_mul r w w) D0 =
        ring_sub r (ring_mul r a a) (ring_mul r (ring_of_num r 4) a') /\
        ring_mul r h (ring_sub r a (ring_mul r w (ring_add r p11 p22))) = al
        ==> ring_add r (ring_add r al (ring_mul r w p11))
                       (ring_add r al (ring_mul r w p22)) = a /\
            ring_sub r
             (ring_mul r (ring_add r al (ring_mul r w p11))
                         (ring_add r al (ring_mul r w p22)))
             (ring_mul r (ring_mul r w p12) (ring_mul r w p21)) = a'`,
  let l0 = RING_RULE
   `ring_mul r (ring_of_num r 2) h = ring_1 r /\
    ring_mul r h (ring_sub r a (ring_mul r w (ring_add r p11 p22))) = al
    ==> ring_add r (ring_add r al (ring_mul r w p11))
                   (ring_add r al (ring_mul r w p22)) = a:A`
  and l1 = RING_RULE
   `ring_mul r (ring_of_num r 2) h = ring_1 r /\
    ring_mul r h (ring_sub r a (ring_mul r w (ring_add r p11 p22))) = al
    ==> ring_mul r (ring_of_num r 2) al =
        ring_sub r a (ring_mul r w (ring_add r p11 p22)):A`
  and l2 = RING_RULE
   `ring_mul r (ring_of_num r 2) al =
    ring_sub r a (ring_mul r w (ring_add r p11 p22)) /\
    ring_sub r (ring_mul r (ring_add r p11 p22) (ring_add r p11 p22))
            (ring_mul r (ring_of_num r 4)
              (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21))) = D0 /\
    ring_mul r (ring_mul r w w) D0 =
          ring_sub r (ring_mul r a a) (ring_mul r (ring_of_num r 4) a')
    ==> ring_mul r (ring_of_num r 4)
         (ring_sub r
               (ring_mul r (ring_add r al (ring_mul r w p11))
                           (ring_add r al (ring_mul r w p22)))
               (ring_mul r (ring_mul r w p12) (ring_mul r w p21))) =
        ring_mul r (ring_of_num r 4) a':A`
  and l3 = RING_RULE
   `ring_mul r (ring_of_num r 2) h = ring_1 r
    ==> ring_mul r (ring_mul r h h) (ring_mul r (ring_of_num r 4) x) = x:A`
  and xt =
   `ring_sub r
     (ring_mul r (ring_add r al (ring_mul r w p11))
                 (ring_add r al (ring_mul r w p22)))
     (ring_mul r (ring_mul r w p12) (ring_mul r w p21)):A` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC l0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC l1 THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC l2 THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(IN):A->(A->bool)->bool`,xt),
                        `ring_carrier (r:A ring)`))
  ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC] THEN
  MP_TAC(INST [xt,`x:A`] l3) THEN MP_TAC(INST [`a':A`,`x:A`] l3) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    ACCEPT_TAC(TRANS (SYM th2) th1))));;

let CBDSL_TORUS_COMMUTES = prove
 (`!r (x:A^2^2) (p:A^2^2) al w.
        ring_matrix r x /\ ring_matrix r p /\
        al IN ring_carrier r /\ w IN ring_carrier r /\
        ring_matrix_mul r x p = ring_matrix_mul r p x
        ==> ring_matrix_mul r x
              (ring_mat2 (ring_add r al (ring_mul r w (p$1$1)))
                         (ring_mul r w (p$1$2)) (ring_mul r w (p$2$1))
                         (ring_add r al (ring_mul r w (p$2$2)))) =
            ring_matrix_mul r
              (ring_mat2 (ring_add r al (ring_mul r w (p$1$1)))
                         (ring_mul r w (p$1$2)) (ring_mul r w (p$2$1))
                         (ring_add r al (ring_mul r w (p$2$2)))) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ABBREV_TAC `p11:A = (p:A^2^2)$1$1` THEN
  ABBREV_TAC `p12:A = (p:A^2^2)$1$2` THEN
  ABBREV_TAC `p21:A = (p:A^2^2)$2$1` THEN
  ABBREV_TAC `p22:A = (p:A^2^2)$2$2` THEN
  SUBGOAL_THEN `p:A^2^2 = ring_mat2 p11 p12 p21 p22` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `x11:A = (x:A^2^2)$1$1` THEN
  ABBREV_TAC `x12:A = (x:A^2^2)$1$2` THEN
  ABBREV_TAC `x21:A = (x:A^2^2)$2$1` THEN
  ABBREV_TAC `x22:A = (x:A^2^2)$2$2` THEN
  SUBGOAL_THEN `x:A^2^2 = ring_mat2 x11 x12 x21 x22` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* The matrix m(p) = 2 p - trace p commutes with p and has determinant       *)
(* -disc(p).                                                                 *)

let CBDSL_DELTA_MAT2 = prove
 (`!r (p:A^2^2).
        ring_matrix r p
        ==> ring_matrix_mul r
              (ring_mat2
                (ring_sub r (ring_add r (p$1$1) (p$1$1))
                            (ring_add r (p$1$1) (p$2$2)))
                (ring_add r (p$1$2) (p$1$2)) (ring_add r (p$2$1) (p$2$1))
                (ring_sub r (ring_add r (p$2$2) (p$2$2))
                            (ring_add r (p$1$1) (p$2$2))))
              p =
            ring_matrix_mul r p
              (ring_mat2
                (ring_sub r (ring_add r (p$1$1) (p$1$1))
                            (ring_add r (p$1$1) (p$2$2)))
                (ring_add r (p$1$2) (p$1$2)) (ring_add r (p$2$1) (p$2$1))
                (ring_sub r (ring_add r (p$2$2) (p$2$2))
                            (ring_add r (p$1$1) (p$2$2)))) /\
            ring_sub r
             (ring_mul r
               (ring_sub r (ring_add r (p$1$1) (p$1$1))
                           (ring_add r (p$1$1) (p$2$2)))
               (ring_sub r (ring_add r (p$2$2) (p$2$2))
                           (ring_add r (p$1$1) (p$2$2))))
             (ring_mul r (ring_add r (p$1$2) (p$1$2))
                         (ring_add r (p$2$1) (p$2$1))) =
            ring_neg r
             (ring_sub r
               (ring_mul r (ring_add r (p$1$1) (p$2$2))
                           (ring_add r (p$1$1) (p$2$2)))
               (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r (p$1$1) (p$2$2))
                             (ring_mul r (p$1$2) (p$2$1)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN
  STRIP_TAC THEN
  ABBREV_TAC `p11:A = (p:A^2^2)$1$1` THEN
  ABBREV_TAC `p12:A = (p:A^2^2)$1$2` THEN
  ABBREV_TAC `p21:A = (p:A^2^2)$2$1` THEN
  ABBREV_TAC `p22:A = (p:A^2^2)$2$2` THEN
  SUBGOAL_THEN `p:A^2^2 = ring_mat2 p11 p12 p21 p22` SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl))) THEN
  CONJ_TAC THENL
   [cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
    REWRITE_TAC[RING_MAT2_EQ] THEN REPEAT CONJ_TAC THEN RING_TAC;
    RING_TAC]);;

(* For x commuting with p: with B = (x11 - x22)(p11 - p22) + 2 (x12 p21 +    *)
(* x21 p12) and D = disc p: D (x11 - x22) = B (p11 - p22), D x12 = B p12,    *)
(* D x21 = B p21 and D disc(x) = B^2.                                        *)

let CBDSL_COMMUTANT_MAT2 = prove
 (`!r p11 p12 p21 p22 x11 x12 x21 x22:A.
        p11 IN ring_carrier r /\ p12 IN ring_carrier r /\
        p21 IN ring_carrier r /\ p22 IN ring_carrier r /\
        x11 IN ring_carrier r /\ x12 IN ring_carrier r /\
        x21 IN ring_carrier r /\ x22 IN ring_carrier r /\
        ring_matrix_mul r (ring_mat2 x11 x12 x21 x22)
                          (ring_mat2 p11 p12 p21 p22) =
        ring_matrix_mul r (ring_mat2 p11 p12 p21 p22)
                          (ring_mat2 x11 x12 x21 x22)
        ==> ring_mul r
             (ring_sub r
               (ring_mul r (ring_add r p11 p22) (ring_add r p11 p22))
               (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21))))
             (ring_sub r x11 x22) =
            ring_mul r
             (ring_add r (ring_mul r (ring_sub r x11 x22) (ring_sub r p11 p22))
               (ring_mul r (ring_of_num r 2)
                 (ring_add r (ring_mul r x12 p21) (ring_mul r x21 p12))))
             (ring_sub r p11 p22) /\
            ring_mul r
             (ring_sub r
               (ring_mul r (ring_add r p11 p22) (ring_add r p11 p22))
               (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21))))
             x12 =
            ring_mul r
             (ring_add r (ring_mul r (ring_sub r x11 x22) (ring_sub r p11 p22))
               (ring_mul r (ring_of_num r 2)
                 (ring_add r (ring_mul r x12 p21) (ring_mul r x21 p12))))
             p12 /\
            ring_mul r
             (ring_sub r
               (ring_mul r (ring_add r p11 p22) (ring_add r p11 p22))
               (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21))))
             x21 =
            ring_mul r
             (ring_add r (ring_mul r (ring_sub r x11 x22) (ring_sub r p11 p22))
               (ring_mul r (ring_of_num r 2)
                 (ring_add r (ring_mul r x12 p21) (ring_mul r x21 p12))))
             p21 /\
            ring_mul r
             (ring_sub r
               (ring_mul r (ring_add r p11 p22) (ring_add r p11 p22))
               (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21))))
             (ring_sub r
               (ring_mul r (ring_add r x11 x22) (ring_add r x11 x22))
               (ring_mul r (ring_of_num r 4)
                 (ring_sub r (ring_mul r x11 x22) (ring_mul r x12 x21)))) =
            ring_mul r
             (ring_add r (ring_mul r (ring_sub r x11 x22) (ring_sub r p11 p22))
               (ring_mul r (ring_of_num r 2)
                 (ring_add r (ring_mul r x12 p21) (ring_mul r x21 p12))))
             (ring_add r (ring_mul r (ring_sub r x11 x22) (ring_sub r p11 p22))
               (ring_mul r (ring_of_num r 2)
                 (ring_add r (ring_mul r x12 p21) (ring_mul r x21 p12))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  cbdroot_mat2_tac RING_MATRIX_MUL_MAT2 THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

(* The coordinate B at the element p itself is disc p.                       *)

let CBDSL_COMMUTANT_COORD_SELF = RING_RULE
 `ring_add r (ring_mul r (ring_sub r p11 p22) (ring_sub r p11 p22))
             (ring_mul r (ring_of_num r 2)
               (ring_add r (ring_mul r p12 p21) (ring_mul r p21 p12))):A =
  ring_sub r (ring_mul r (ring_add r p11 p22) (ring_add r p11 p22))
             (ring_mul r (ring_of_num r 4)
               (ring_sub r (ring_mul r p11 p22) (ring_mul r p12 p21)))`;;

(* Two elimination steps for the coordinates of the commutant.               *)

let CBDSL_COMMUTANT_EQ_LEMMA = prove
 (`!f D B P q r x11 x12 x21 x22 y11 y12 y21 y22:A.
        field f /\
        D IN ring_carrier f /\ B IN ring_carrier f /\ P IN ring_carrier f /\
        q IN ring_carrier f /\ r IN ring_carrier f /\
        x11 IN ring_carrier f /\ x12 IN ring_carrier f /\
        x21 IN ring_carrier f /\ x22 IN ring_carrier f /\
        y11 IN ring_carrier f /\ y12 IN ring_carrier f /\
        y21 IN ring_carrier f /\ y22 IN ring_carrier f /\
        ~(ring_char f divides 2) /\ ~(D = ring_0 f) /\
        ring_mul f D (ring_sub f x11 x22) = ring_mul f B P /\
        ring_mul f D x12 = ring_mul f B q /\
        ring_mul f D x21 = ring_mul f B r /\
        ring_mul f D (ring_sub f y11 y22) = ring_mul f B P /\
        ring_mul f D y12 = ring_mul f B q /\
        ring_mul f D y21 = ring_mul f B r /\
        ring_add f x11 x22 = ring_add f y11 y22
        ==> x11 = y11 /\ x12 = y12 /\ x21 = y21 /\ x22 = y22`,
  FIELD_TAC THEN ASM_REWRITE_TAC[]);;

let CBDSL_SQUARE_EQ_LEMMA = prove
 (`!f a b:A.
        field f /\ a IN ring_carrier f /\ b IN ring_carrier f /\
        ring_mul f a a = ring_mul f b b
        ==> a = b \/ a = ring_neg f b`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* Ring endomorphisms; balls around 1 for an absolute value; small           *)
(* elements of a local field.                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Ring expressions fixed by an endomorphism a: for a goal a E = E with E    *)
(* built by ring_add, ring_sub, ring_mul from terms t with a t = t among     *)
(* the assumptions.                                                          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_RING_HOMOMORPHISM_FIXED = prove
 (`(!r (a:A->A) x y.
        ring_homomorphism (r,r) a /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ a x = x /\ a y = y
        ==> a (ring_add r x y) = ring_add r x y) /\
   (!r (a:A->A) x y.
        ring_homomorphism (r,r) a /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ a x = x /\ a y = y
        ==> a (ring_sub r x y) = ring_sub r x y) /\
   (!r (a:A->A) x y.
        ring_homomorphism (r,r) a /\
        x IN ring_carrier r /\ y IN ring_carrier r /\ a x = x /\ a y = y
        ==> a (ring_mul r x y) = ring_mul r x y)`,
  REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th]);
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th]);
    FIRST_ASSUM(fun th ->
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th])]);;

let (cbdsl_fixed_tac:tactic) =
  let mem_tac =
    RING_CARRIER_TAC THEN
    REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER; RING_MATRIX_DET] THEN NO_TAC in
  let ths = CONJUNCTS CBDSL_RING_HOMOMORPHISM_FIXED in
  let rec tac g =
   (FIRST_ASSUM ACCEPT_TAC ORELSE
    FIRST(map (fun th ->
      MATCH_MP_TAC th THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; mem_tac; mem_tac; tac; tac]) ths)) g in
  tac;;

(* Closed and open balls around 1 for an absolute value.                     *)

let CBDSL_MCBALL_ONE = prove
 (`!(k:A ring) f e x.
        field k /\ absolute_value k f
        ==> (x IN mcball (absolute_value_metric k f) (ring_1 k,e) <=>
             x IN ring_carrier k /\ f(ring_sub k x (ring_1 k)) <= e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_MCBALL] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_1] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_SUB THEN
  ASM_REWRITE_TAC[RING_1]);;

let CBDSL_MBALL_ONE = prove
 (`!(k:A ring) f e x.
        field k /\ absolute_value k f
        ==> (x IN mball (absolute_value_metric k f) (ring_1 k,e) <=>
             x IN ring_carrier k /\ f(ring_sub k x (ring_1 k)) < e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_MBALL] THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_METRIC_FIELD; RING_1] THEN
  ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_SUB THEN
  ASM_REWRITE_TAC[RING_1]);;

(* If b i and b' i are nearer to 1 than |2|, then b' is not -b.              *)

let CBDSL_NEAR_ONE_NEG = prove
 (`!(k:A ring) f b b' i.
        field k /\ nonarchimedean_absolute_value k f /\
        b IN ring_carrier k /\ b' IN ring_carrier k /\ i IN ring_carrier k /\
        f(ring_sub k (ring_mul k b i) (ring_1 k)) < f(ring_of_num k 2) /\
        f(ring_sub k (ring_mul k b' i) (ring_1 k)) < f(ring_of_num k 2)
        ==> ~(b' = ring_neg k b)`,
  let lemma = RING_RULE
   `ring_add r (ring_sub r (ring_mul r b i) (ring_1 r))
               (ring_sub r (ring_mul r (ring_neg r b) i) (ring_1 r)):A =
    ring_neg r (ring_of_num r 2)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `f:A->real`;
    `ring_sub k (ring_mul k (b:A) i) (ring_1 k)`;
    `ring_sub k (ring_mul k (ring_neg k (b:A)) i) (ring_1 k)`]
   NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE) THEN
  ASM_SIMP_TAC[lemma; RING_SUB; RING_MUL; RING_NEG; RING_1;
               ABSOLUTE_VALUE_NEG; RING_OF_NUM] THEN
  ASM_REAL_ARITH_TAC);;

(* A nonzero element of a local field of characteristic 0 with absolute      *)
(* value below |2|^2.                                                        *)

let CBDSL_SMALL_ELEMENT = prove
 (`!(k:A ring) f.
        local_field_absolute_value k f /\ ring_char k = 0
        ==> ?c. c IN ring_carrier k /\ ~(c = ring_0 k) /\
                f c < f(ring_of_num k 2) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `t:A` o MATCH_MP LOCAL_UNIFORMIZER_EXISTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LOCAL_UNIFORMIZER_IN_MAXIMAL_IDEAL) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:A`] LOCAL_UNIFORMIZER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDROOT_LOCAL_INTEGERS_CARRIER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:A` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_of_num k 2:A = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (f:A->real) t /\ &0 < f(ring_of_num k 2:A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN
    EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul k (ring_mul k (ring_of_num k 2) (ring_of_num k 2)) (t:A)` THEN
  SUBGOAL_THEN
   `(f:A->real)
      (ring_mul k (ring_mul k (ring_of_num k 2) (ring_of_num k 2)) t) =
    f(ring_of_num k 2) pow 2 * f t`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_MUL; RING_OF_NUM; REAL_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_binary "real_mul" (rand(concl th)))) THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&0 = x)`) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_POW_LT]]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of the entries of maps into GL2 and of averages;               *)
(* continuity of group expressions.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_CONTINUOUS_ENTRY = prove
 (`!(k:A ring) f (top':B topology) (h:B->A^2^2).
        field k /\ absolute_value k f /\
        continuous_map
         (top',general_linear_topology k
                 (mtopology(absolute_value_metric k f))) h
        ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> continuous_map
                       (top',mtopology(absolute_value_metric k f))
                       (\x. (h x)$i$j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:B. ((h:B->A^2^2) x)$i$j) = (\g:A^2^2. g$i$j) o h`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology k
     (mtopology(absolute_value_metric k (f:A->real))):(A^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDROOT_CONTINUOUS_GL2) THEN
  ASM_SIMP_TAC[]);;

let CBDSL_CONTINUOUS_ENTRY_ADD = prove
 (`!(k:A ring) f (top':B topology) (m1:B->A^2^2) (m2:B->A^2^2).
        field k /\ absolute_value k f /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> continuous_map
                    (top',mtopology(absolute_value_metric k f))
                    (\x. (m1 x)$i$j)) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> continuous_map
                    (top',mtopology(absolute_value_metric k f))
                    (\x. (m2 x)$i$j))
        ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> continuous_map
                       (top',mtopology(absolute_value_metric k f))
                       (\x. (ring_matrix_add k (m1 x) (m2 x))$i$j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_RING_ADD THEN ASM_SIMP_TAC[]);;

let CBDSL_CONTINUOUS_AVERAGE = prove
 (`!(k:A ring) f (top':B topology) c (m:B->A^2^2).
        field k /\ absolute_value k f /\ c IN ring_carrier k /\
        (!x. x IN topspace top' ==> ring_matrix k (m x)) /\
        (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> continuous_map
                    (top',mtopology(absolute_value_metric k f))
                    (\x. (m x)$i$j))
        ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                  ==> continuous_map
                       (top',mtopology(absolute_value_metric k f))
                       (\x. (ring_matrix_mul k (ring_matrix_scalar k c)
                              (ring_matrix_add k (ring_matrix_1 k)
                                                 (m x)))$i$j)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THENL
   [EXISTS_TAC
     `\x:B. ring_mul k c
             (ring_add k (ring_1 k) (((m:B->A^2^2) x)$1$1))`;
    EXISTS_TAC `\x:B. ring_mul k c (((m:B->A^2^2) x)$1$2)`;
    EXISTS_TAC `\x:B. ring_mul k c (((m:B->A^2^2) x)$2$1)`;
    EXISTS_TAC
     `\x:B. ring_mul k c
             (ring_add k (ring_1 k) (((m:B->A^2^2) x)$2$2))`] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
     ASM_SIMP_TAC[CBDSL_AVERAGE_MAT2; RING_MAT2_COMPONENT];
     cbdroot_cont_tac]));;

(* ------------------------------------------------------------------------- *)
(* Continuity of group expressions in a topological group: for a goal        *)
(* continuous_map (top',top) (\x. E[x]) with E built by group_mul and        *)
(* group_inv from maps whose continuity is among the assumptions, the        *)
(* identity map and constants. The assumptions must contain                  *)
(* topological_group G top and topspace top = group_carrier G, and the       *)
(* carrier memberships of the constants must follow from the assumptions by  *)
(* GROUP_MUL, GROUP_INV, GROUP_ID.                                           *)
(* ------------------------------------------------------------------------- *)

let rec (cbdsl_gcont_tac:tactic) = fun g ->
  (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
   (GEN_REWRITE_TAC RAND_CONV [ETA_AX] THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC) ORELSE
   MATCH_ACCEPT_TAC CONTINUOUS_MAP_ID ORELSE
   (MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; cbdsl_gcont_tac; cbdsl_gcont_tac]) ORELSE
   (MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; cbdsl_gcont_tac]) ORELSE
   (GEN_REWRITE_TAC I [CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
    ASM_REWRITE_TAC[] THEN TRY cbdsl_mem_tac THEN NO_TAC)) g;;

(* ========================================================================= *)
(* THE PACKAGE. Twisted centralizers in a group with an endomorphism s.      *)
(* ========================================================================= *)

let CBDSL_IN_TWISTED_CENTRALIZER = prove
 (`!G (s:A->A) d t.
        d IN group_carrier G /\ t IN group_carrier G /\
        s t IN group_carrier G
        ==> (t IN twisted_centralizer G s d <=>
             s t = group_mul G (group_inv G d) (group_mul G t d))`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[twisted_centralizer; IN_ELIM_THM] THEN
  UNDISCH_TAC `(s:A->A) t IN group_carrier G` THEN
  SPEC_TAC(`(s:A->A) t`,`st:A`) THEN GEN_TAC THEN DISCH_TAC THEN
  GROUP_TAC);;

let CBDSL_TWISTED_CENTRALIZER_IMP = prove
 (`!G (s:A->A) d t.
        group_homomorphism (G,G) s /\ d IN group_carrier G /\
        t IN twisted_centralizer G s d
        ==> t IN group_carrier G /\
            s t = group_mul G (group_inv G d) (group_mul G t d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
  SUBGOAL_THEN `(t:A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(t:A) IN twisted_centralizer G s d` THEN
    SIMP_TAC[twisted_centralizer; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `t:A`]
    CBDSL_IN_TWISTED_CENTRALIZER) THEN
  ASM_SIMP_TAC[]);;

let CBDSL_TWISTED_CENTRALIZER_INV = prove
 (`!G (s:A->A) d t.
        group_homomorphism (G,G) s /\ d IN group_carrier G /\
        t IN twisted_centralizer G s d
        ==> group_inv G t IN twisted_centralizer G s d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `t:A`]
    CBDSL_TWISTED_CENTRALIZER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `group_inv G (t:A)`]
    CBDSL_IN_TWISTED_CENTRALIZER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[] THEN GROUP_TAC);;

(* N(t d) = t^n N(d) for t in the twisted centralizer of d.                  *)

let CBDSL_SIGMA_NORM_POW_CENTRALIZER_MUL = prove
 (`!G (s:A->A) n d t.
        group_homomorphism (G,G) s /\ d IN group_carrier G /\
        t IN twisted_centralizer G s d
        ==> sigma_norm_pow G s n (group_mul G t d) =
            group_mul G (group_pow G t n) (sigma_norm_pow G s n d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
  MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `t:A`]
    CBDSL_TWISTED_CENTRALIZER_IMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  REWRITE_TAC[sigma_norm_pow; group_pow] THENL
   [SIMP_TAC[GROUP_MUL_LID; GROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_pow G (t:A) n IN group_carrier G /\
    sigma_norm_pow G s n (d:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SIGMA_NORM_POW_IN_CARRIER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(s:A->A) (sigma_norm_pow G s n (group_mul G t d)) =
    group_mul G
     (group_mul G (group_inv G d) (group_mul G (group_pow G t n) d))
     (s (sigma_norm_pow G s n d))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      can (find_term (fun u -> u = `group_mul G (t:A) d`))
          (lhand(concl th)))) THEN
    ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `G:A group`; `s:A->A`]
      GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC CBDROOT_GROUP_POW_CONJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:A->A) (sigma_norm_pow G s n d) IN group_carrier G`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `group_pow G (t:A) n IN group_carrier G` THEN
  SPEC_TAC(`(s:A->A) (sigma_norm_pow G s n d)`,`sq:A`) THEN
  SPEC_TAC(`group_pow G (t:A) n`,`p:A`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN GROUP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The slice through a point d0 whose twisted norm is a central element z,   *)
(* for a set w (the tube) that is invariant under conjugation and on which   *)
(* the n-th power map is injective: abstract forms of the separation, of the *)
(* centralizer and of the two halves of the saturation.                      *)
(* ------------------------------------------------------------------------- *)

let CBDSL_SLICE_NORM0 = prove
 (`!G (s:A->A) n z d0 u.
        group_homomorphism (G,G) s /\
        z IN group_carrier G /\ d0 IN group_carrier G /\
        sigma_norm_pow G s n d0 = z /\
        u IN twisted_centralizer G s d0 /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z)
        ==> u IN group_carrier G /\
            sigma_norm_pow G s n (group_mul G u d0) =
            group_mul G z (group_pow G u n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let zcen = last(CONJUNCTS th) in
    MAP_EVERY ASSUME_TAC (butlast(CONJUNCTS th)) THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `u:A`]
      CBDSL_TWISTED_CENTRALIZER_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `d0:A`; `u:A`]
      CBDSL_SIGMA_NORM_POW_CENTRALIZER_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC zcen THEN
    ASM_SIMP_TAC[GROUP_POW]));;

let CBDSL_SLICE_NORM = prove
 (`!G (s:A->A) n z d0 u x.
        group_homomorphism (G,G) s /\
        z IN group_carrier G /\ d0 IN group_carrier G /\
        sigma_norm_pow G s n d0 = z /\
        u IN twisted_centralizer G s d0 /\ x IN group_carrier G /\
        (!d y. d IN group_carrier G /\ y IN group_carrier G
               ==> sigma_norm_pow G s n
                     (group_mul G (group_inv G y) (group_mul G d (s y))) =
                   group_mul G (group_inv G y)
                     (group_mul G (sigma_norm_pow G s n d) y)) /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z)
        ==> group_mul G (group_inv G z)
              (sigma_norm_pow G s n
                (group_mul G (group_inv G x)
                  (group_mul G (group_mul G u d0) (s x)))) =
            group_mul G (group_inv G x) (group_mul G (group_pow G u n) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let nconj = el 6 hs and zcen = el 7 hs in
    MAP_EVERY ASSUME_TAC [el 0 hs; el 1 hs; el 2 hs; el 3 hs; el 4 hs;
                          el 5 hs] THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `z:A`; `d0:A`; `u:A`]
      CBDSL_SLICE_NORM0) THEN
    ASM_REWRITE_TAC[zcen] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`group_mul G (u:A) d0`; `x:A`] nconj) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `x:A` zcen) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_pow G (u:A) n IN group_carrier G` MP_TAC THENL
     [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
    SPEC_TAC(`group_pow G (u:A) n`,`p:A`) THEN
    GEN_TAC THEN DISCH_TAC THEN GROUP_TAC));;

let CBDSL_SLICE_SEPARATION = prove
 (`!G (s:A->A) n (w:A->bool) z d0 u u' x x'.
        group_homomorphism (G,G) s /\
        (!d y. d IN group_carrier G /\ y IN group_carrier G
               ==> sigma_norm_pow G s n
                     (group_mul G (group_inv G y) (group_mul G d (s y))) =
                   group_mul G (group_inv G y)
                     (group_mul G (sigma_norm_pow G s n d) y)) /\
        (!g y. g IN w /\ y IN group_carrier G
               ==> group_mul G (group_inv G y) (group_mul G g y) IN w) /\
        w SUBSET group_carrier G /\
        z IN group_carrier G /\
        d0 IN group_carrier G /\ sigma_norm_pow G s n d0 = z /\
        u IN twisted_centralizer G s d0 /\ u IN w /\
        u' IN twisted_centralizer G s d0 /\ u' IN w /\
        x IN group_carrier G /\ x' IN group_carrier G /\
        group_mul G (group_inv G x)
          (group_mul G (group_mul G u d0) (s x)) =
        group_mul G (group_inv G x')
          (group_mul G (group_mul G u' d0) (s x')) /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z) /\
        (!g g'. g IN w /\ g' IN w /\ group_pow G g n = group_pow G g' n
                ==> g = g')
        ==> group_mul G x' (group_inv G x) IN twisted_centralizer G s d0 /\
            u' = group_mul G (group_mul G x' (group_inv G x))
                   (group_mul G u
                      (group_inv G (group_mul G x' (group_inv G x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let nconj = el 1 hs and eq = el 13 hs and zcen = el 14 hs
    and winj = el 15 hs in
    MAP_EVERY ASSUME_TAC
     [el 0 hs; el 2 hs; el 3 hs; el 4 hs; el 5 hs; el 6 hs; el 7 hs;
      el 8 hs; el 9 hs; el 10 hs; el 11 hs; el 12 hs] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `z:A`; `d0:A`; `u:A`]
      CBDSL_SLICE_NORM0) THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `z:A`; `d0:A`; `u':A`]
      CBDSL_SLICE_NORM0) THEN
    ASM_REWRITE_TAC[zcen] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (x:A) (group_inv G x') IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->A) x IN group_carrier G /\ (s:A->A) x' IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    (* the point u' d0 is the twisted conjugate of u d0 by x x'^-1 *)
    SUBGOAL_THEN
     `group_mul G (u':A) d0 =
      group_mul G (group_inv G (group_mul G x (group_inv G x')))
       (group_mul G (group_mul G u d0)
                    (s (group_mul G x (group_inv G x'))))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV] THEN MP_TAC eq THEN
      UNDISCH_TAC `(s:A->A) x' IN group_carrier G` THEN
      UNDISCH_TAC `(s:A->A) x IN group_carrier G` THEN
      SPEC_TAC(`(s:A->A) x'`,`sx':A`) THEN
      SPEC_TAC(`(s:A->A) x`,`sx:A`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC;
      ALL_TAC] THEN
    (* norms *)
    MP_TAC(ISPECL [`group_mul G (u:A) d0`;
                   `group_mul G (x:A) (group_inv G x')`] nconj) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `group_mul G (u':A) d0`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `group_pow G (u':A) n =
      group_mul G (group_inv G (group_mul G x (group_inv G x')))
       (group_mul G (group_pow G u n) (group_mul G x (group_inv G x')))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `group_mul G (z:A) (group_pow G u' n)`)) THEN
      MP_TAC(ISPEC `group_mul G (x:A) (group_inv G x')` zcen) THEN
      SUBGOAL_THEN
       `group_pow G (u:A) n IN group_carrier G /\
        group_pow G (u':A) n IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `group_pow G (u':A) n IN group_carrier G` THEN
      UNDISCH_TAC `group_pow G (u:A) n IN group_carrier G` THEN
      UNDISCH_TAC
       `group_mul G (x:A) (group_inv G x') IN group_carrier G` THEN
      SPEC_TAC(`group_pow G (u':A) n`,`p':A`) THEN
      SPEC_TAC(`group_pow G (u:A) n`,`p:A`) THEN
      SPEC_TAC(`group_mul G (x:A) (group_inv G x')`,`yi:A`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      (* z yi = yi z and z p' = yi^-1 ((z p) yi) *)
      SUBGOAL_THEN
       `p':A = group_mul G (group_inv G z)
                (group_mul G (group_inv G yi)
                  (group_mul G (group_mul G z p) yi))`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) = `group_mul G (z:A) p'`)) THEN
        GROUP_TAC;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `group_mul G (z:A) yi`)) THEN
      GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u':A) =
      group_mul G (group_inv G (group_mul G x (group_inv G x')))
       (group_mul G u (group_mul G x (group_inv G x')))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC winj THEN ASM_SIMP_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDROOT_GROUP_POW_CONJ THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`;
                     `group_mul G (x':A) (group_inv G x)`]
        CBDSL_IN_TWISTED_CENTRALIZER) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC[GROUP_INV] THEN MP_TAC eq THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `u':A`)) THEN
      UNDISCH_TAC `(s:A->A) x' IN group_carrier G` THEN
      UNDISCH_TAC `(s:A->A) x IN group_carrier G` THEN
      SPEC_TAC(`(s:A->A) x'`,`sx':A`) THEN
      SPEC_TAC(`(s:A->A) x`,`sx:A`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `u':A`)) THEN
      GROUP_TAC]));;

let CBDSL_SLICE_CENTRALIZER = prove
 (`!G (s:A->A) n (w:A->bool) z d0 u.
        group_homomorphism (G,G) s /\
        (!d y. d IN group_carrier G /\ y IN group_carrier G
               ==> sigma_norm_pow G s n
                     (group_mul G (group_inv G y) (group_mul G d (s y))) =
                   group_mul G (group_inv G y)
                     (group_mul G (sigma_norm_pow G s n d) y)) /\
        (!g y. g IN w /\ y IN group_carrier G
               ==> group_mul G (group_inv G y) (group_mul G g y) IN w) /\
        w SUBSET group_carrier G /\
        z IN group_carrier G /\
        d0 IN group_carrier G /\ sigma_norm_pow G s n d0 = z /\
        u IN twisted_centralizer G s d0 /\ u IN w /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z) /\
        (!g g'. g IN w /\ g' IN w /\ group_pow G g n = group_pow G g' n
                ==> g = g')
        ==> twisted_centralizer G s (group_mul G u d0) =
            {t | t IN twisted_centralizer G s d0 /\
                 group_mul G t u = group_mul G u t}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 hs; el 3 hs; el 4 hs; el 5 hs; el 6 hs; el 7 hs; el 8 hs] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `u:A`]
      CBDSL_TWISTED_CENTRALIZER_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul G (u:A) d0 IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `t:A` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `s:A->A`; `group_mul G (u:A) d0`; `t:A`]
        CBDSL_TWISTED_CENTRALIZER_IMP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_inv G (t:A) IN group_carrier G /\
        (s:A->A) t IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`G:A group`; `s:A->A`; `n:num`; `w:A->bool`; `z:A`; `d0:A`;
        `u:A`; `u:A`; `group_inv G (t:A)`; `group_id G:A`]
       CBDSL_SLICE_SEPARATION) THEN
      ANTS_TAC THENL
       [REWRITE_TAC hs THEN ASM_REWRITE_TAC[GROUP_ID] THEN
        ASM_SIMP_TAC[] THEN GROUP_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_id G) (group_inv G (group_inv G (t:A))) = t`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_INV_INV]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `u:A`)) THEN
      GROUP_TAC;
      STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `t:A`]
        CBDSL_TWISTED_CENTRALIZER_IMP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `s:A->A`; `group_mul G (u:A) d0`; `t:A`]
        CBDSL_IN_TWISTED_CENTRALIZER) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `(s:A->A) t`)) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `group_mul G (t:A) u`)) THEN
      GROUP_TAC]));;

(* The element ta = root(z^-1 N d) lies in the twisted centralizer of d,     *)
(* and N(ta^-1 d) = z.                                                       *)

let CBDSL_SLICE_ROOT = prove
 (`!G (s:A->A) n (w:A->bool) z d ta.
        group_homomorphism (G,G) s /\
        (!d. d IN group_carrier G
             ==> sigma_norm_pow G s n d IN group_carrier G) /\
        (!d. d IN group_carrier G
             ==> s(sigma_norm_pow G s n d) =
                 group_mul G (group_inv G d)
                   (group_mul G (sigma_norm_pow G s n d) d)) /\
        (!g y. g IN w /\ y IN group_carrier G
               ==> group_mul G (group_inv G y) (group_mul G g y) IN w) /\
        (!g. g IN w ==> s g IN w) /\
        w SUBSET group_carrier G /\
        z IN group_carrier G /\ s z = z /\
        d IN group_carrier G /\ ta IN w /\
        group_pow G ta n =
        group_mul G (group_inv G z) (sigma_norm_pow G s n d) /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z) /\
        (!g g'. g IN w /\ g' IN w /\ group_pow G g n = group_pow G g' n
                ==> g = g')
        ==> ta IN twisted_centralizer G s d /\
            sigma_norm_pow G s n (group_mul G (group_inv G ta) d) = z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let zcen = el 11 hs and winj = el 12 hs in
    MAP_EVERY ASSUME_TAC
     [el 0 hs; el 1 hs; el 2 hs; el 3 hs; el 4 hs; el 5 hs; el 6 hs;
      el 7 hs; el 8 hs; el 9 hs; el 10 hs] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    SUBGOAL_THEN `(ta:A) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->A) ta = group_mul G (group_inv G d) (group_mul G ta d)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC winj THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `G:A group`; `s:A->A`]
        GROUP_HOMOMORPHISM_POW) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[GSYM th; CBDROOT_GROUP_POW_CONJ; GROUP_INV]) THEN
      MP_TAC(ISPEC `d:A` zcen) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `sigma_norm_pow G s n (d:A) IN group_carrier G`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SPEC_TAC(`sigma_norm_pow G s n (d:A)`,`m:A`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(ta:A) IN twisted_centralizer G s d` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `ta:A`]
        CBDSL_IN_TWISTED_CENTRALIZER) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `d:A`;
                   `group_inv G (ta:A)`]
      CBDSL_SIGMA_NORM_POW_CENTRALIZER_MUL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CBDSL_TWISTED_CENTRALIZER_INV THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GSYM GROUP_INV_POW] THEN
    SUBGOAL_THEN `sigma_norm_pow G s n (d:A) IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `sigma_norm_pow G s n (d:A)` zcen) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `sigma_norm_pow G s n (d:A) IN group_carrier G` THEN
    SPEC_TAC(`sigma_norm_pow G s n (d:A)`,`m:A`) THEN
    GEN_TAC THEN DISCH_TAC THEN GROUP_TAC));;

(* From ta^-1 d = c^-1 d0 s(c): d is the twisted conjugate by c of           *)
(* (c ta c^-1) d0, and c ta c^-1 lies in the twisted centralizer of d0.      *)

let CBDSL_SLICE_CONJUGATE = prove
 (`!G (s:A->A) (w:A->bool) d0 d ta c.
        group_homomorphism (G,G) s /\
        (!g y. g IN w /\ y IN group_carrier G
               ==> group_mul G (group_inv G y) (group_mul G g y) IN w) /\
        w SUBSET group_carrier G /\
        d0 IN group_carrier G /\ d IN group_carrier G /\
        ta IN w /\ ta IN twisted_centralizer G s d /\
        c IN group_carrier G /\
        group_mul G (group_inv G ta) d =
        group_mul G (group_inv G c) (group_mul G d0 (s c))
        ==> group_mul G c (group_mul G ta (group_inv G c)) IN
            twisted_centralizer G s d0 /\
            group_mul G c (group_mul G ta (group_inv G c)) IN w /\
            d = group_mul G (group_inv G c)
                 (group_mul G
                   (group_mul G
                     (group_mul G c (group_mul G ta (group_inv G c))) d0)
                   (s c))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let winv = el 1 hs and eq = el 8 hs in
    MAP_EVERY ASSUME_TAC (butlast hs) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d:A`; `ta:A`]
      CBDSL_TWISTED_CENTRALIZER_IMP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:A->A) c IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ta
        (group_mul G (group_inv G c) (group_mul G d0 (s c))) = d:A`
    (LABEL_TAC "deq") THENL
     [MP_TAC eq THEN
      UNDISCH_TAC `(s:A->A) c IN group_carrier G` THEN
      SPEC_TAC(`(s:A->A) c`,`sc:A`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_inv G (c:A) IN group_carrier G /\
      group_mul G ta (group_inv G c) IN group_carrier G /\
      group_mul G c (group_mul G ta (group_inv G c)) IN group_carrier G /\
      (s:A->A) (group_mul G c (group_mul G ta (group_inv G c))) IN
      group_carrier G`
    STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN cbdsl_mem_tac; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`;
                     `group_mul G c (group_mul G (ta:A) (group_inv G c))`]
        CBDSL_IN_TWISTED_CENTRALIZER) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[] THEN
      USE_THEN "deq" (SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(s:A->A) c IN group_carrier G` THEN
      SPEC_TAC(`(s:A->A) c`,`sc:A`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
      SUBGOAL_THEN
       `group_mul G c (group_mul G (ta:A) (group_inv G c)) =
        group_mul G (group_inv G (group_inv G c))
                    (group_mul G ta (group_inv G c))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[GROUP_INV_INV]; ALL_TAC] THEN
      MATCH_MP_TAC winv THEN ASM_SIMP_TAC[GROUP_INV];
      USE_THEN "deq" (fun th -> GEN_REWRITE_TAC LAND_CONV [SYM th]) THEN
      UNDISCH_TAC `(s:A->A) c IN group_carrier G` THEN
      SPEC_TAC(`(s:A->A) c`,`sc:A`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC]));;

(* The saturation: the points d with z^-1 N(d) in the tube w' of the n-th    *)
(* powers are the twisted conjugates of the points u d0 of the slice. The    *)
(* hypotheses are: the n-th power maps w onto w', and equal twisted norms    *)
(* are twisted conjugate.                                                    *)

let CBDSL_SLICE_SATURATION = prove
 (`!G (s:A->A) n (w:A->bool) (w':A->bool) z d0 d.
        group_homomorphism (G,G) s /\
        (!d. d IN group_carrier G
             ==> sigma_norm_pow G s n d IN group_carrier G) /\
        (!d. d IN group_carrier G
             ==> s(sigma_norm_pow G s n d) =
                 group_mul G (group_inv G d)
                   (group_mul G (sigma_norm_pow G s n d) d)) /\
        (!d y. d IN group_carrier G /\ y IN group_carrier G
               ==> sigma_norm_pow G s n
                     (group_mul G (group_inv G y) (group_mul G d (s y))) =
                   group_mul G (group_inv G y)
                     (group_mul G (sigma_norm_pow G s n d) y)) /\
        (!g y. g IN w /\ y IN group_carrier G
               ==> group_mul G (group_inv G y) (group_mul G g y) IN w) /\
        (!g. g IN w ==> s g IN w) /\
        w SUBSET group_carrier G /\
        z IN group_carrier G /\ s z = z /\
        d0 IN group_carrier G /\ sigma_norm_pow G s n d0 = z /\
        (!g. g IN w ==> group_pow G g n IN w') /\
        (!h. h IN w' ==> ?g. g IN w /\ group_pow G g n = h) /\
        (!g y. g IN w' /\ y IN group_carrier G
               ==> group_mul G (group_inv G y) (group_mul G g y) IN w') /\
        (!d2. d2 IN group_carrier G /\ sigma_norm_pow G s n d2 = z
              ==> ?c. c IN group_carrier G /\
                      d2 = group_mul G (group_inv G c)
                             (group_mul G d0 (s c))) /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z) /\
        (!g g'. g IN w /\ g' IN w /\ group_pow G g n = group_pow G g' n
                ==> g = g')
        ==> (d IN group_carrier G /\
             group_mul G (group_inv G z) (sigma_norm_pow G s n d) IN w' <=>
             ?x u. x IN group_carrier G /\
                   u IN twisted_centralizer G s d0 /\ u IN w /\
                   d = group_mul G (group_inv G x)
                         (group_mul G (group_mul G u d0) (s x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let root = el 12 hs and winv' = el 13 hs and n4 = el 14 hs
    and zcen = el 15 hs and winj = el 16 hs in
    MAP_EVERY ASSUME_TAC (butlast(butlast hs)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      cbdsl_asm_tac(SPEC
       `group_mul G (group_inv G z) (sigma_norm_pow G s n (d:A))` root) THEN
      DISCH_THEN(X_CHOOSE_THEN `ta:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`G:A group`; `s:A->A`; `n:num`; `w:A->bool`; `z:A`; `d:A`; `ta:A`]
       CBDSL_SLICE_ROOT) THEN
      ASM_REWRITE_TAC[zcen; winj] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(ta:A) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      MP_TAC(SPEC `group_mul G (group_inv G ta) (d:A)` n4) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL
       [`G:A group`; `s:A->A`; `w:A->bool`; `d0:A`; `d:A`; `ta:A`; `c:A`]
       CBDSL_SLICE_CONJUGATE) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC
       [`c:A`; `group_mul G c (group_mul G (ta:A) (group_inv G c))`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `u:A`
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))))) THEN
      MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `u:A`]
        CBDSL_TWISTED_CENTRALIZER_IMP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`G:A group`; `s:A->A`; `n:num`; `z:A`; `d0:A`; `u:A`; `x:A`]
       CBDSL_SLICE_NORM) THEN
      ASM_REWRITE_TAC[zcen] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC winv' THEN ASM_SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The local slice at one point, abstract form: from d' s(b) = b d0 for      *)
(* d' = ta^-1 d and an invertible b, the point d is the twisted conjugate    *)
(* by b^-1 of a point of the slice.                                          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_SLICE_LOCAL = prove
 (`!G (s:A->A) n (w:A->bool) z d0 d ta b.
        group_homomorphism (G,G) s /\
        (!d. d IN group_carrier G
             ==> sigma_norm_pow G s n d IN group_carrier G) /\
        (!d. d IN group_carrier G
             ==> s(sigma_norm_pow G s n d) =
                 group_mul G (group_inv G d)
                   (group_mul G (sigma_norm_pow G s n d) d)) /\
        (!g y. g IN w /\ y IN group_carrier G
               ==> group_mul G (group_inv G y) (group_mul G g y) IN w) /\
        (!g. g IN w ==> s g IN w) /\
        w SUBSET group_carrier G /\
        z IN group_carrier G /\ s z = z /\
        d0 IN group_carrier G /\ d IN group_carrier G /\ ta IN w /\
        group_pow G ta n =
        group_mul G (group_inv G z) (sigma_norm_pow G s n d) /\
        b IN group_carrier G /\
        group_mul G (group_mul G (group_inv G ta) d) (s b) =
        group_mul G b d0 /\
        (!y. y IN group_carrier G ==> group_mul G z y = group_mul G y z) /\
        (!g g'. g IN w /\ g' IN w /\ group_pow G g n = group_pow G g' n
                ==> g = g')
        ==> ?u. u IN twisted_centralizer G s d0 /\ u IN w /\
                d = group_mul G (group_inv G (group_inv G b))
                      (group_mul G (group_mul G u d0)
                                   (s (group_inv G b)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let eq = el 13 hs and zcen = el 14 hs and winj = el 15 hs in
    MAP_EVERY ASSUME_TAC
     [el 0 hs; el 1 hs; el 2 hs; el 3 hs; el 4 hs; el 5 hs; el 6 hs;
      el 7 hs; el 8 hs; el 9 hs; el 10 hs; el 11 hs; el 12 hs] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    MP_TAC(ISPECL
     [`G:A group`; `s:A->A`; `n:num`; `w:A->bool`; `z:A`; `d:A`; `ta:A`]
     CBDSL_SLICE_ROOT) THEN
    ASM_REWRITE_TAC[zcen; winj] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(ta:A) IN group_carrier G /\ (s:A->A) b IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[SUBSET]; ASM_SIMP_TAC[]]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:A group`; `s:A->A`; `w:A->bool`; `d0:A`; `d:A`; `ta:A`;
      `group_inv G (b:A)`] CBDSL_SLICE_CONJUGATE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV] THEN MP_TAC eq THEN
      UNDISCH_TAC `(s:A->A) b IN group_carrier G` THEN
      SPEC_TAC(`(s:A->A) b`,`sb:A`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
      STRIP_TAC THEN
      EXISTS_TAC
       `group_mul G (group_inv G b)
         (group_mul G (ta:A) (group_inv G (group_inv G b)))` THEN
      ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Compactness modulo the twisted centralizer from local slices: abstract    *)
(* form. wsl is the slice W = H meet w, xx the closed set of its twisted     *)
(* conjugates, x0 an open set containing W d0 on which a continuous map csl  *)
(* brings every point back to the slice.                                     *)
(* ------------------------------------------------------------------------- *)

let CBDSL_SLICE_COMPACT = prove
 (`!G (top:A topology) (s:A->A) d0 (wsl:A->bool) (xx:A->bool) (x0:A->bool)
     (csl:A->A) (c:A->bool).
        topological_group G top /\ hausdorff_space top /\
        (!v. open_in top v /\ group_id G IN v
             ==> ?k. open_in top k /\ compact_in top k /\
                     group_id G IN k /\ k SUBSET v) /\
        group_homomorphism (G,G) s /\
        d0 IN group_carrier G /\ wsl SUBSET group_carrier G /\
        closed_in top xx /\
        (!d. d IN xx
             ==> ?x u. x IN group_carrier G /\ u IN wsl /\
                       d = group_mul G (group_inv G x)
                             (group_mul G (group_mul G u d0) (s x))) /\
        (!x u. x IN group_carrier G /\ u IN wsl
               ==> group_mul G (group_inv G x)
                     (group_mul G (group_mul G u d0) (s x)) IN xx) /\
        open_in top x0 /\
        (!u. u IN wsl ==> group_mul G u d0 IN x0) /\
        continuous_map (subtopology top x0,top) csl /\
        (!d. d IN x0
             ==> ?u. u IN wsl /\
                     d = group_mul G (group_inv G (csl d))
                           (group_mul G (group_mul G u d0) (s (csl d)))) /\
        (!u u' x x'.
             u IN wsl /\ u' IN wsl /\
             x IN group_carrier G /\ x' IN group_carrier G /\
             group_mul G (group_inv G x)
               (group_mul G (group_mul G u d0) (s x)) =
             group_mul G (group_inv G x')
               (group_mul G (group_mul G u' d0) (s x'))
             ==> group_mul G x' (group_inv G x) IN
                 twisted_centralizer G s d0) /\
        compact_in top c
        ==> ?w. compact_in top w /\
                !x u. x IN group_carrier G /\ u IN wsl /\
                      group_mul G (group_inv G x)
                        (group_mul G (group_mul G u d0) (s x)) IN c
                      ==> ?h y. h IN twisted_centralizer G s d0 /\
                                y IN w /\ x = group_mul G h y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let kbase = el 2 hs and sat = el 7 hs and slice = el 12 hs
    and sep = el 13 hs in
    MAP_EVERY ASSUME_TAC
     [el 0 hs; el 1 hs; el 3 hs; el 4 hs; el 5 hs; el 6 hs; el 8 hs;
      el 9 hs; el 10 hs; el 11 hs; el 14 hs] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_group]) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    SUBGOAL_THEN `!u:A. u IN wsl ==> u IN group_carrier G` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!d:A. d IN x0 ==> d IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!d:A. d IN x0 ==> (csl:A->A) d IN group_carrier G`
    ASSUME_TAC THENL
     [UNDISCH_TAC `continuous_map (subtopology top x0,top) (csl:A->A)` THEN
      ASM_REWRITE_TAC[continuous_map; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] sat) THEN
    DISCH_THEN(X_CHOOSE_THEN `xf:A->A` (X_CHOOSE_THEN `uf:A->A`
      (LABEL_TAC "sat"))) THEN
    SUBGOAL_THEN `compact_in top (c INTER xx:A->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC CLOSED_COMPACT_IN THEN EXISTS_TAC `c:A->bool` THEN
      ASM_REWRITE_TAC[INTER_SUBSET] THEN MATCH_MP_TAC CLOSED_IN_INTER THEN
      ASM_SIMP_TAC[COMPACT_IN_IMP_CLOSED_IN];
      ALL_TAC] THEN
    (* compact open neighbourhoods of 1 that keep (uf d) d0 inside x0 *)
    SUBGOAL_THEN
     `!d:A. d IN c INTER xx
            ==> ?k. open_in top k /\ compact_in top k /\ group_id G IN k /\
                    !g. g IN k
                        ==> group_mul G (group_mul G ((uf:A->A) d) d0) g
                            IN x0`
    (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THENL
     [X_GEN_TAC `d:A` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      cbdsl_inst "sat" [`d:A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul G ((uf:A->A) d) d0 IN group_carrier G /\
        group_mul G ((uf:A->A) d) d0 IN x0`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MP_TAC(SPEC
       `{g:A | g IN topspace top /\
               group_mul G (group_mul G ((uf:A->A) d) d0) g IN x0}`
       kbase) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
          EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
          cbdsl_gcont_tac;
          REWRITE_TAC[IN_ELIM_THM] THEN
          ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID]];
        MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `kf:A->A->bool` (LABEL_TAC "kf"))] THEN
    (* the finite subcover *)
    MP_TAC(ISPECL
     [`top:A topology`; `c INTER xx:A->bool`;
      `\a:A. {d':A | d' IN topspace top /\
                     group_mul G
                      (group_inv G (group_mul G ((uf:A->A) a) d0))
                      (group_mul G ((xf:A->A) a)
                        (group_mul G d' (group_inv G ((s:A->A) ((xf:A->A)
                            a)))))
                     IN (kf:A->A->bool) a}`]
     COMPACT_IN_IMP_FINITE_POINTED_SUBCOVER) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      cbdsl_inst "kf" [`a:A`] THEN
      STRIP_TAC THEN
      UNDISCH_TAC `(a:A) IN c INTER xx` THEN REWRITE_TAC[IN_INTER] THEN
      STRIP_TAC THEN
      cbdsl_inst "sat" [`a:A`] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(xf:A->A) a IN group_carrier G /\ (uf:A->A) a IN group_carrier G /\
        (s:A->A) ((xf:A->A) a) IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(a:A) IN group_carrier G` ASSUME_TAC THENL
       [FIRST_X_ASSUM(fun th ->
          if is_eq(concl th) && lhand(concl th) = `a:A`
          then SUBST1_TAC th else NO_TAC) THEN
        ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
        EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
        cbdsl_gcont_tac;
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `group_mul G (group_inv G (group_mul G ((uf:A->A) a) d0))
           (group_mul G ((xf:A->A) a)
             (group_mul G a (group_inv G ((s:A->A) ((xf:A->A) a))))) =
          group_id G`
         (fun th -> ASM_REWRITE_TAC[th]) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) && lhand(concl th) = `a:A`)) THEN
        UNDISCH_TAC `(s:A->A) ((xf:A->A) a) IN group_carrier G` THEN
        UNDISCH_TAC `(uf:A->A) a IN group_carrier G` THEN
        UNDISCH_TAC `(xf:A->A) a IN group_carrier G` THEN
        SPEC_TAC(`(s:A->A) ((xf:A->A) a)`,`sxa:A`) THEN
        SPEC_TAC(`(uf:A->A) a`,`ua:A`) THEN
        SPEC_TAC(`(xf:A->A) a`,`xa:A`) THEN
        REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `kk:A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!a:A. a IN kk ==> a IN c /\ a IN xx` ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBSET; IN_INTER]; ALL_TAC] THEN
    EXISTS_TAC
     `UNIONS (IMAGE
        (\a:A. IMAGE
           (\k:A. group_mul G
                   ((csl:A->A)
                     (group_mul G (group_mul G ((uf:A->A) a) d0) k))
                   ((xf:A->A) a))
           ((kf:A->A->bool) a)) kk)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IN_UNIONS THEN
      ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(a:A) IN c INTER xx` ASSUME_TAC THENL
       [ASM_SIMP_TAC[IN_INTER]; ALL_TAC] THEN
      cbdsl_inst "kf" [`a:A`] THEN
      STRIP_TAC THEN
      cbdsl_inst_gen "sat" [`a:A`] (ASM_SIMP_TAC[] THEN NO_TAC) THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `(xf:A->A) a IN group_carrier G /\
        group_mul G ((uf:A->A) a) d0 IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC IMAGE_COMPACT_IN THEN
      EXISTS_TAC `subtopology top ((kf:A->A->bool) a)` THEN
      ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; SUBSET_REFL] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_MUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         `(\k:A. (csl:A->A) (group_mul G (group_mul G ((uf:A->A) a) d0) k)) =
          csl o (\k. group_mul G (group_mul G ((uf:A->A) a) d0) k)`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `subtopology top (x0:A->bool)` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
          cbdsl_gcont_tac;
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                      IN_INTER] THEN
          ASM_SIMP_TAC[]];
        REWRITE_TAC[CONTINUOUS_MAP_CONST] THEN DISJ2_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `u:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(s:A->A) x IN group_carrier G /\ (u:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G x)
        (group_mul G (group_mul G u d0) ((s:A->A) x)) IN xx /\
      group_mul G (group_inv G x)
        (group_mul G (group_mul G u d0) ((s:A->A) x)) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    ABBREV_TAC
     `dpt:A = group_mul G (group_inv G x)
               (group_mul G (group_mul G u d0) ((s:A->A) x))` THEN
    SUBGOAL_THEN `(dpt:A) IN c INTER xx` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `dpt:A` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> t = `kk:A->bool`)) (concl th) &&
      can (find_term (fun t -> t = `kf:A->A->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(a:A) IN c INTER xx` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_INTER]; ALL_TAC] THEN
    cbdsl_inst "kf" [`a:A`] THEN
    STRIP_TAC THEN
    cbdsl_inst_gen "sat" [`a:A`] (ASM_SIMP_TAC[] THEN NO_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
    SUBGOAL_THEN
     `(uf:A->A) a IN group_carrier G /\
      (s:A->A) ((xf:A->A) a) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `kt:A = group_mul G (group_inv G (group_mul G ((uf:A->A) a) d0))
              (group_mul G ((xf:A->A) a)
                (group_mul G dpt (group_inv G ((s:A->A) ((xf:A->A) a)))))` THEN
    SUBGOAL_THEN `(kt:A) IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "kt" THEN cbdsl_mem_tac; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G ((uf:A->A) a) d0) kt IN x0`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `group_mul G (group_mul G ((uf:A->A) a) d0) kt` slice) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u'':A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(csl:A->A) (group_mul G (group_mul G ((uf:A->A) a) d0) kt)
      IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC
     `cq:A = (csl:A->A) (group_mul G (group_mul G ((uf:A->A) a) d0) kt)` THEN
    SUBGOAL_THEN
     `(s:A->A) cq IN group_carrier G /\ (u'':A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`u:A`; `u'':A`; `x:A`; `group_mul G (cq:A) ((xf:A->A) a)`]
      sep) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        rand(concl th) =
        `group_mul G (group_inv G cq)
          (group_mul G (group_mul G u'' d0) ((s:A->A) cq)):A`)) THEN
      EXPAND_TAC "kt" THEN
      UNDISCH_TAC `(s:A->A) cq IN group_carrier G` THEN
      UNDISCH_TAC `(s:A->A) ((xf:A->A) a) IN group_carrier G` THEN
      UNDISCH_TAC `(uf:A->A) a IN group_carrier G` THEN
      UNDISCH_TAC `(xf:A->A) a IN group_carrier G` THEN
      SPEC_TAC(`(s:A->A) cq`,`scq:A`) THEN
      SPEC_TAC(`(s:A->A) ((xf:A->A) a)`,`sxa:A`) THEN
      SPEC_TAC(`(uf:A->A) a`,`ua:A`) THEN
      SPEC_TAC(`(xf:A->A) a`,`xa:A`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `group_inv G (group_mul G (group_mul G (cq:A) ((xf:A->A) a))
                               (group_inv G x))` THEN
    EXISTS_TAC `group_mul G (cq:A) ((xf:A->A) a)` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CBDSL_TWISTED_CENTRALIZER_INV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN
      EXISTS_TAC `a:A` THEN ASM_REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `kt:A` THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(xf:A->A) a IN group_carrier G` THEN
      SPEC_TAC(`(xf:A->A) a`,`xa:A`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The cyclic pair: what the theorems of bp1 and bp3 give.                   *)
(* Regularity with the square written as a product.                          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_REGULAR = prove
 (`!r (g:A^2^2).
        gl2_regular_semisimple r g <=>
        ring_unit r
         (ring_sub r
           (ring_mul r (ring_matrix_trace r g) (ring_matrix_trace r g))
           (ring_mul r (ring_of_num r 4) (ring_matrix_det r g)))`,
  REWRITE_TAC[gl2_regular_semisimple] THEN
  SIMP_TAC[RING_POW_2; RING_MATRIX_TRACE_IN_CARRIER]);;

let CBDSL_PAIR = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num).
        local_cyclic_pair (rk,fk) (rl,fl) j s n
        ==> local_field_absolute_value rk fk /\
            local_field_absolute_value rl fl /\
            field rk /\ field rl /\
            ring_char rk = 0 /\ ring_char rl = 0 /\
            ring_monomorphism (rk,rl) j /\ ring_homomorphism (rk,rl) j /\
            ring_automorphism rl s /\ ring_homomorphism (rl,rl) s /\
            (!a. a IN ring_carrier rk ==> s(j a) = j a) /\
            (!x. x IN ring_carrier rl ==> fl(s x) = fl x) /\
            group_homomorphism
             (general_linear_group rl:(B^2^2)group,general_linear_group rl)
             (ring_matrix_map s) /\
            group_monomorphism
             (general_linear_group rk:(A^2^2)group,
              general_linear_group rl:(B^2^2)group)
             (ring_matrix_map j) /\
            group_homomorphism
             (general_linear_group rk:(A^2^2)group,
              general_linear_group rl:(B^2^2)group)
             (ring_matrix_map j) /\
            (!g:B^2^2.
                g IN group_carrier(general_linear_group rl)
                ==> (ring_matrix_map s g = g <=>
                     ?c:A^2^2. c IN group_carrier(general_linear_group rk) /\
                               g = ring_matrix_map j c)) /\
            continuous_map
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology,
              general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)))
             (ring_matrix_map s) /\
            embedding_map
             (general_linear_topology rk
               (mtopology(absolute_value_metric rk fk)):(A^2^2)topology,
              general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
             (ring_matrix_map j) /\
            topological_group (general_linear_group rl:(B^2^2)group)
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl))) /\
            topspace(general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) =
            group_carrier(general_linear_group rl) /\
            hausdorff_space
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) /\
            (!v:B^2^2->bool.
                open_in (general_linear_topology rl
                          (mtopology(absolute_value_metric rl fl))) v /\
                group_id(general_linear_group rl) IN v
                ==> ?k. open_in (general_linear_topology rl
                                  (mtopology(absolute_value_metric rl fl))) k
                                      /\
                        compact_in (general_linear_topology rl
                                  (mtopology(absolute_value_metric rl fl))) k
                                      /\
                        group_id(general_linear_group rl) IN k /\
                        k SUBSET v) /\
            topological_group (general_linear_group rk:(A^2^2)group)
             (general_linear_topology rk
               (mtopology(absolute_value_metric rk fk))) /\
            topspace(general_linear_topology rk
               (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) =
            group_carrier(general_linear_group rk) /\
            (!d:B^2^2.
                d IN group_carrier(general_linear_group rl)
                ==> sigma_norm_pow (general_linear_group rl)
                      (ring_matrix_map s) n d IN
                    group_carrier(general_linear_group rl)) /\
            (!(d:B^2^2) x.
                d IN group_carrier(general_linear_group rl) /\
                x IN group_carrier(general_linear_group rl)
                ==> sigma_norm_pow (general_linear_group rl)
                      (ring_matrix_map s) n
                      (group_mul (general_linear_group rl)
                        (group_inv (general_linear_group rl) x)
                        (group_mul (general_linear_group rl) d
                          (ring_matrix_map s x))) =
                    group_mul (general_linear_group rl)
                      (group_inv (general_linear_group rl) x)
                      (group_mul (general_linear_group rl)
                        (sigma_norm_pow (general_linear_group rl)
                          (ring_matrix_map s) n d) x)) /\
            (!d:B^2^2.
                d IN group_carrier(general_linear_group rl)
                ==> ring_matrix_map s
                      (sigma_norm_pow (general_linear_group rl)
                        (ring_matrix_map s) n d) =
                    group_mul (general_linear_group rl)
                      (group_inv (general_linear_group rl) d)
                      (group_mul (general_linear_group rl)
                        (sigma_norm_pow (general_linear_group rl)
                          (ring_matrix_map s) n d) d)) /\
            continuous_map
             (general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)):(B^2^2)topology,
              general_linear_topology rl
               (mtopology(absolute_value_metric rl fl)))
             (\d. sigma_norm_pow (general_linear_group rl)
                    (ring_matrix_map s) n d) /\
            (!d:B^2^2.
                d IN group_carrier(general_linear_group rl)
                ==> ?a b. a IN ring_carrier rk /\ ring_unit rk b /\
                          ring_matrix_trace rl
                           (sigma_norm_pow (general_linear_group rl)
                             (ring_matrix_map s) n d) = j a /\
                          ring_matrix_det rl
                           (sigma_norm_pow (general_linear_group rl)
                             (ring_matrix_map s) n d) = j b)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_CYCLIC_PAIR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_CYCLIC_PAIR_ABSOLUTE_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) THEN
  MP_TAC(SPEC_ALL LOCAL_CYCLIC_PAIR_GL2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o last o CONJUNCTS))) THEN
  DISCH_THEN(LABEL_TAC "kb") THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] LOCAL_FIELD_GL2_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`] TWISTED_NORM_SIGMA_CONJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nc") THEN
  MP_TAC(SPEC_ALL TWISTED_NORM_CONTINUOUS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`] TWISTED_NORM_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM ring_endomorphism] THEN
    MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC GROUP_MONOMORPHISM_IMP_HOMOMORPHISM THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `v:B^2^2->bool` THEN STRIP_TAC THEN
    REMOVE_THEN "kb" (MP_TAC o SPEC `v:B^2^2->bool`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "nc" (MP_TAC o SPECL [`d:B^2^2`; `d:B^2^2`]) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`d:B^2^2`; `x:B^2^2`] THEN STRIP_TAC THEN
    REMOVE_THEN "nc" (MP_TAC o SPECL [`d:B^2^2`; `x:B^2^2`]) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "nc" (MP_TAC o SPECL [`d:B^2^2`; `d:B^2^2`]) THEN
    ASM_SIMP_TAC[]]);;

(* The k-th conjunct of CBDSL_PAIR for the pair among the assumptions.       *)

let cbdsl_pair_el k (asl,w) =
  let th = snd(find (fun (_,th) ->
    can (term_match []
          `local_cyclic_pair (rk:A ring,fk:A->real) (rl:B ring,fl:B->real)
                             j s n`) (concl th)) asl) in
  el k (CONJUNCTS(MATCH_MP CBDSL_PAIR th));;

(* ------------------------------------------------------------------------- *)
(* The tube X_c(e) = {d | c^-1 N(d) in the unipotent tube of radius e} is    *)
(* open, closed and invariant under twisted conjugation.                     *)
(* ------------------------------------------------------------------------- *)

let CBDSL_IN_TWISTED_NORM_TUBE = prove
 (`!(rl:B ring) (fl:B->real) (s:B->B) n c e (d:B^2^2).
        ring_unit rl c
        ==> (d IN twisted_norm_tube (rl,fl) s n c e <=>
             d IN group_carrier(general_linear_group rl) /\
             group_mul (general_linear_group rl)
               (group_inv (general_linear_group rl)
                 (ring_matrix_scalar rl c))
               (sigma_norm_pow (general_linear_group rl)
                 (ring_matrix_map s) n d) IN
             gl2_unipotent_tube (rl,fl) e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT1(CONJUNCT2(MATCH_MP CBDSL_SCALAR_GL th))]) THEN
  REWRITE_TAC[twisted_norm_tube; IN_ELIM_THM; CBDSL_GL_OPS]);;

let TWISTED_NORM_TUBE_CLOPEN = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) c (e:real).
        local_cyclic_pair (rk,fk) (rl,fl) j s n /\ ring_unit rl c /\ &0 < e
        ==> open_in (general_linear_topology rl
                      (mtopology(absolute_value_metric rl fl)):
                     (B^2^2)topology)
                    (twisted_norm_tube (rl,fl) s n (c) (e)) /\
            closed_in (general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl)):
                       (B^2^2)topology)
                      (twisted_norm_tube (rl,fl) s n (c) (e)) /\
            (!d x. d IN twisted_norm_tube (rl,fl) s n (c) (e) /\
                   x IN group_carrier(general_linear_group rl:(B^2^2)group)
                   ==> group_mul (general_linear_group rl:(B^2^2)group)
                         (group_inv (general_linear_group rl:(B^2^2)group)
                                    (x))
                         (group_mul (general_linear_group rl:(B^2^2)group)
                            (d) ((ring_matrix_map s:B^2^2->B^2^2) (x))) IN
                       twisted_norm_tube (rl,fl) s n (c) (e)) /\
            (!e'. e <= e'
                  ==> twisted_norm_tube (rl,fl) s n (c) (e) SUBSET
                      twisted_norm_tube (rl,fl) s n (c) (e'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM o check (fun th ->
    can (term_match [] `group_homomorphism (G:(B^2^2)group,G) f`)
        (concl th))) THEN
  MP_TAC(ISPECL [`rl:B ring`; `c:B`]
    (INST_TYPE [`:B`,`:A`; `:2`,`:N`] CBDSL_SCALAR_GL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cen"))) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `e:real`]
    GL2_UNIPOTENT_TUBE_CLOPEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `e:real`]
    GL2_UNIPOTENT_TUBE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "mono") (K ALL_TAC)))) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP CBDSL_IN_TWISTED_NORM_TUBE th; SUBSET]) THEN
  ABBREV_TAC `G = general_linear_group rl:(B^2^2)group` THEN
  ABBREV_TAC `sm = ring_matrix_map (s:B->B):B^2^2->B^2^2` THEN
  ABBREV_TAC
   `top = general_linear_topology rl
           (mtopology(absolute_value_metric rl fl)):(B^2^2)topology` THEN
  ABBREV_TAC `zc:B^2^2 = ring_matrix_scalar rl c` THEN
  SUBGOAL_THEN `group_inv G (zc:B^2^2) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (top,top)
      (\d:B^2^2. group_mul G (group_inv G zc) (sigma_norm_pow G sm n d))`
  ASSUME_TAC THENL [cbdsl_gcont_tac; ALL_TAC] THEN
  SUBGOAL_THEN
   `twisted_norm_tube (rl,fl) s n c e =
    {d:B^2^2 | d IN topspace top /\
               group_mul G (group_inv G zc) (sigma_norm_pow G sm n d) IN
               gl2_unipotent_tube (rl,fl) e}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    MAP_EVERY EXPAND_TAC ["zc"; "sm"; "top"; "G"] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP CBDSL_IN_TWISTED_NORM_TUBE th;
                  TOPSPACE_GENERAL_LINEAR_TOPOLOGY]);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CLOSED_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`d:B^2^2`; `x:B^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(sm:B^2^2->B^2^2) x IN group_carrier G /\
      sigma_norm_pow G sm n (d:B^2^2) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN
     `group_mul G (group_inv G zc)
       (group_mul G (group_inv G x)
         (group_mul G (sigma_norm_pow G sm n (d:B^2^2)) x)) =
      group_mul G (group_inv G x)
       (group_mul G
         (group_mul G (group_inv G zc) (sigma_norm_pow G sm n d)) x)`
    SUBST1_TAC THENL
     [REMOVE_THEN "cen" (MP_TAC o SPEC `x:B^2^2`) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `sigma_norm_pow G sm n (d:B^2^2) IN group_carrier G` THEN
      SPEC_TAC(`sigma_norm_pow G sm n (d:B^2^2)`,`m:B^2^2`) THEN
      GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
      REMOVE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `e':real` THEN DISCH_TAC THEN X_GEN_TAC `d:B^2^2` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "mono" (MP_TAC o SPEC `e':real`) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The central setting: d0 with N(d0) = the scalar j z, 0 < r < |n|^2 in     *)
(* the value group. What the tube of radius r and the scalar give.           *)
(* ------------------------------------------------------------------------- *)

let CBDSL_CENTRAL_SETUP = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z (r:real).
        local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
        ring_unit rk z /\
        &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
        (?c. c IN ring_carrier rl /\ fl c = r)
        ==> ring_unit rl (j z) /\
            (ring_matrix_scalar rl (j z):B^2^2) IN
            group_carrier(general_linear_group rl) /\
            ring_matrix_map s (ring_matrix_scalar rl (j z):B^2^2) =
            ring_matrix_scalar rl (j z) /\
            gl2_unipotent_tube (rl,fl) r SUBSET
            group_carrier(general_linear_group rl) /\
            (!(g:B^2^2) y.
                g IN gl2_unipotent_tube (rl,fl) r /\
                y IN group_carrier(general_linear_group rl)
                ==> group_mul (general_linear_group rl)
                      (group_inv (general_linear_group rl) y)
                      (group_mul (general_linear_group rl) g y) IN
                    gl2_unipotent_tube (rl,fl) r) /\
            (!g:B^2^2.
                g IN gl2_unipotent_tube (rl,fl) r
                ==> ring_matrix_map s g IN gl2_unipotent_tube (rl,fl) r) /\
            (!g:B^2^2.
                g IN gl2_unipotent_tube (rl,fl) r
                ==> group_pow (general_linear_group rl) g n IN
                    gl2_unipotent_tube (rl,fl)
                      (r * fl(ring_of_num rl n))) /\
            (!h:B^2^2.
                h IN gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))
                ==> ?g. g IN gl2_unipotent_tube (rl,fl) r /\
                        group_pow (general_linear_group rl) g n = h) /\
            (!(g:B^2^2) y.
                g IN gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n)) /\
                y IN group_carrier(general_linear_group rl)
                ==> group_mul (general_linear_group rl)
                      (group_inv (general_linear_group rl) y)
                      (group_mul (general_linear_group rl) g y) IN
                    gl2_unipotent_tube (rl,fl)
                      (r * fl(ring_of_num rl n))) /\
            &0 < r * fl(ring_of_num rl n) /\
            (!y:B^2^2.
                y IN group_carrier(general_linear_group rl)
                ==> group_mul (general_linear_group rl)
                      (ring_matrix_scalar rl (j z)) y =
                    group_mul (general_linear_group rl)
                      y (ring_matrix_scalar rl (j z))) /\
            (!(g:B^2^2) g'.
                g IN gl2_unipotent_tube (rl,fl) r /\
                g' IN gl2_unipotent_tube (rl,fl) r /\
                group_pow (general_linear_group rl) g n =
                group_pow (general_linear_group rl) g' n
                ==> g = g')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(c:B = ring_0 rl)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(fl:B->real) (ring_0 rl) = r` THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
    CBDROOT_LAMBDA) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit rl ((j:A->B) z)` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `rk:A ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check (fun th ->
    concl th = `ring_unit rk (z:A)`)) THEN
  MP_TAC(ISPECL [`rl:B ring`; `(j:A->B) z`]
    (INST_TYPE [`:B`,`:A`; `:2`,`:N`] CBDSL_SCALAR_GL)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r:real`]
    GL2_UNIPOTENT_TUBE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "aut") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`;
                 `r * (fl:B->real)(ring_of_num rl n)`]
    GL2_UNIPOTENT_TUBE_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`; `(j:A->B) z`]
      (INST_TYPE [`:B`,`:A`; `:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[SUBSET; CBDROOT_IN_TUBE] THEN SIMP_TAC[];
    X_GEN_TAC `g:B^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "aut" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `g:B^2^2` THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `r:real`)) THEN
    DISCH_TAC THEN MATCH_MP_TAC CBDROOT_TUBE_POWER THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `h:B^2^2` THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `r:real`)) THEN
    DISCH_TAC THEN MATCH_MP_TAC CBDROOT_TUBE_ROOT_EXISTS THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CBDROOT_POWER_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Separation, the twisted centralizers of the points of the slice, and      *)
(* saturation (S2 and S3 of the design study).                               *)
(* ------------------------------------------------------------------------- *)

let CENTRAL_SLICE_SEPARATION = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
     z (d0:B^2^2) (r:real) (u:B^2^2) (u':B^2^2) (x:B^2^2) (x':B^2^2).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\ ring_unit rk
       z /\ d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
   sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d0) = ring_matrix_scalar rl (j z) /\ &0 < r /\ r <
       fl(ring_of_num rl n) pow 2 /\ (?c. c IN ring_carrier rl /\ fl c = r) /\
   u IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d0) /\ u IN gl2_unipotent_tube (rl,fl)
       (r) /\ u' IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d0) /\ u' IN gl2_unipotent_tube
       (rl,fl) (r) /\
   x IN group_carrier(general_linear_group rl:(B^2^2)group) /\ x' IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\
   group_mul (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group) (x)) (group_mul
       (general_linear_group rl:(B^2^2)group) (group_mul (general_linear_group
       rl:(B^2^2)group) u d0) ((ring_matrix_map s:B^2^2->B^2^2) (x))) =
       group_mul (general_linear_group rl:(B^2^2)group) (group_inv
       (general_linear_group rl:(B^2^2)group) (x')) (group_mul
       (general_linear_group rl:(B^2^2)group) (group_mul (general_linear_group
       rl:(B^2^2)group) u' d0) ((ring_matrix_map s:B^2^2->B^2^2) (x')))
   ==> group_mul (general_linear_group rl:(B^2^2)group) x' (group_inv
       (general_linear_group rl:(B^2^2)group) x) IN twisted_centralizer
       (general_linear_group rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2)
       (d0) /\
       u' = group_mul (general_linear_group rl:(B^2^2)group) (group_mul
           (general_linear_group rl:(B^2^2)group) x' (group_inv
           (general_linear_group rl:(B^2^2)group) x))
              (group_mul (general_linear_group rl:(B^2^2)group) u (group_inv
                  (general_linear_group rl:(B^2^2)group) (group_mul
                  (general_linear_group rl:(B^2^2)group) x' (group_inv
                  (general_linear_group rl:(B^2^2)group) x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `z:A`; `r:real`] CBDSL_CENTRAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let zcen = el 10 hs and winj = el 11 hs in
    MAP_EVERY ASSUME_TAC (butlast(butlast hs)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
    MP_TAC(ISPECL
     [`general_linear_group rl:(B^2^2)group`;
      `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `n:num`;
      `gl2_unipotent_tube (rl:B ring,fl:B->real) r`;
      `ring_matrix_scalar rl ((j:A->B) z):B^2^2`; `d0:B^2^2`;
      `u:B^2^2`; `u':B^2^2`; `x:B^2^2`; `x':B^2^2`]
     CBDSL_SLICE_SEPARATION) THEN
    ASM_REWRITE_TAC[zcen; winj]));;

let CENTRAL_SLICE_CENTRALIZER = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
     z (d0:B^2^2) (r:real) (u:B^2^2).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\ ring_unit rk
       z /\ d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
   sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d0) = ring_matrix_scalar rl (j z) /\ &0 < r /\ r <
       fl(ring_of_num rl n) pow 2 /\ (?c. c IN ring_carrier rl /\ fl c = r) /\
   u IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d0) /\ u IN gl2_unipotent_tube (rl,fl)
       (r)
   ==> sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (group_mul (general_linear_group rl:(B^2^2)group) u
       d0) =
       ring_matrix_mul rl (ring_matrix_scalar rl (j z)) (group_pow
           (general_linear_group rl:(B^2^2)group) u n) /\
       twisted_centralizer (general_linear_group rl:(B^2^2)group)
           (ring_matrix_map s:B^2^2->B^2^2) (group_mul (general_linear_group
           rl:(B^2^2)group) u d0) =
       {t | t IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
           (ring_matrix_map s:B^2^2->B^2^2) (d0) /\ group_mul
           (general_linear_group rl:(B^2^2)group) t u = group_mul
           (general_linear_group rl:(B^2^2)group) u t}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `z:A`; `r:real`] CBDSL_CENTRAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let zcen = el 10 hs and winj = el 11 hs in
    MAP_EVERY ASSUME_TAC (butlast(butlast hs)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `ring_matrix_mul rl (ring_matrix_scalar rl ((j:A->B) z))
          (group_pow (general_linear_group rl:(B^2^2)group) u n) =
        group_mul (general_linear_group rl)
          (ring_matrix_scalar rl (j z)) (group_pow (general_linear_group rl) u
              n)`
      SUBST1_TAC THENL [REWRITE_TAC[CBDSL_GL_OPS]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`general_linear_group rl:(B^2^2)group`;
        `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `n:num`;
        `ring_matrix_scalar rl ((j:A->B) z):B^2^2`; `d0:B^2^2`; `u:B^2^2`]
       CBDSL_SLICE_NORM0) THEN
      ASM_REWRITE_TAC[zcen] THEN SIMP_TAC[];
      MP_TAC(ISPECL
       [`general_linear_group rl:(B^2^2)group`;
        `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `n:num`;
        `gl2_unipotent_tube (rl:B ring,fl:B->real) r`;
        `ring_matrix_scalar rl ((j:A->B) z):B^2^2`; `d0:B^2^2`; `u:B^2^2`]
       CBDSL_SLICE_CENTRALIZER) THEN
      ASM_REWRITE_TAC[zcen; winj]]));;

let CENTRAL_SLICE_SATURATION = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
     z (d0:B^2^2) (r:real) (d:B^2^2).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\ ring_unit rk
       z /\ d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
   sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d0) = ring_matrix_scalar rl (j z) /\ &0 < r /\ r <
       fl(ring_of_num rl n) pow 2 /\ (?c. c IN ring_carrier rl /\ fl c = r)
   ==> (d IN twisted_norm_tube (rl,fl) s n (j z) (r * fl(ring_of_num rl n)) <=>
        ?x u. x IN group_carrier(general_linear_group rl:(B^2^2)group) /\ u IN
            twisted_centralizer (general_linear_group rl:(B^2^2)group)
            (ring_matrix_map s:B^2^2->B^2^2) (d0) /\ u IN gl2_unipotent_tube
            (rl,fl) (r) /\
              d = group_mul (general_linear_group rl:(B^2^2)group) (group_inv
                  (general_linear_group rl:(B^2^2)group) (x)) (group_mul
                  (general_linear_group rl:(B^2^2)group) (group_mul
                  (general_linear_group rl:(B^2^2)group) u d0)
                  ((ring_matrix_map s:B^2^2->B^2^2) (x))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `z:A`; `r:real`] CBDSL_CENTRAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let zcen = el 10 hs and winj = el 11 hs in
    MAP_EVERY ASSUME_TAC (butlast(butlast hs)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM o check (fun th ->
      can (term_match [] `group_homomorphism (G:(B^2^2)group,G) f`)
          (concl th))) THEN
    SUBGOAL_THEN
     `!e (d:B^2^2).
         d IN twisted_norm_tube (rl,fl) s n ((j:A->B) z) e <=>
         d IN group_carrier(general_linear_group rl) /\
         group_mul (general_linear_group rl)
           (group_inv (general_linear_group rl)
             (ring_matrix_scalar rl (j z)))
           (sigma_norm_pow (general_linear_group rl)
             (ring_matrix_map s) n d) IN
         gl2_unipotent_tube (rl,fl) e`
     (fun th -> REWRITE_TAC[th])
    THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC CBDSL_IN_TWISTED_NORM_TUBE THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* equal norms are twisted conjugate, in group form *)
    SUBGOAL_THEN
     `!d2:B^2^2.
         d2 IN group_carrier(general_linear_group rl) /\
         sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d2 =
         ring_matrix_scalar rl ((j:A->B) z)
         ==> ?c. c IN group_carrier(general_linear_group rl) /\
                 d2 = group_mul (general_linear_group rl)
                       (group_inv (general_linear_group rl) c)
                       (group_mul (general_linear_group rl) d0
                         (ring_matrix_map s c))`
    ASSUME_TAC THENL
     [X_GEN_TAC `d2:B^2^2` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
        `s:B->B`; `n:num`; `d0:B^2^2`; `d2:B^2^2`]
       TWISTED_NORM_EQ_SIGMA_CONJ) THEN
      ASM_REWRITE_TAC[is_sigma_conj] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:B^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `ring_matrix_mul rl
          (ring_matrix_mul rl (group_inv (general_linear_group rl) c)
                              (d0:B^2^2))
          (ring_matrix_map (s:B->B) c) =
        group_mul (general_linear_group rl)
          (group_mul (general_linear_group rl)
             (group_inv (general_linear_group rl) c) d0)
          (ring_matrix_map s c)`
      SUBST1_TAC THENL [REWRITE_TAC[CBDSL_GL_OPS]; ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_MUL_ASSOC THEN
      ASM_SIMP_TAC[GROUP_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group rl:(B^2^2)group`;
      `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `n:num`;
      `gl2_unipotent_tube (rl:B ring,fl:B->real) r`;
      `gl2_unipotent_tube (rl:B ring,fl:B->real)
         (r * fl(ring_of_num rl n))`;
      `ring_matrix_scalar rl ((j:A->B) z):B^2^2`; `d0:B^2^2`; `d:B^2^2`]
     CBDSL_SLICE_SATURATION) THEN
    ASM_REWRITE_TAC[zcen; winj]));;

(* ------------------------------------------------------------------------- *)
(* The local slices near the points of W d0 (S1 of the design study), for    *)
(* any continuous averaging map bf with d' s(bf d') = bf d' d0 on the points *)
(* d' with N(d') = N(d0), and bf d0 = 1.                                     *)
(* ------------------------------------------------------------------------- *)

let CBDSL_CENTRAL_SLICE_GEN = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z (d0:B^2^2) (r:real) (bf:B^2^2->B^2^2).
        local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
        ring_unit rk z /\
        d0 IN group_carrier(general_linear_group rl) /\
        sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d0 =
        ring_matrix_scalar rl (j z) /\
        &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
        (?c. c IN ring_carrier rl /\ fl c = r) /\
        (!d':B^2^2.
            d' IN group_carrier(general_linear_group rl) /\
            sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d' =
            ring_matrix_scalar rl (j z)
            ==> ring_matrix rl (bf d') /\
                group_mul (general_linear_group rl) d'
                  (ring_matrix_map s (bf d')) =
                group_mul (general_linear_group rl) (bf d') d0) /\
        (!i k. 1 <= i /\ i <= 2 /\ 1 <= k /\ k <= 2
               ==> continuous_map
                    (general_linear_topology rl
                      (mtopology(absolute_value_metric rl fl)),
                     mtopology(absolute_value_metric rl fl))
                    (\d':B^2^2. (bf d')$i$k)) /\
        bf d0 = ring_matrix_1 rl
        ==> ?x0 csl.
              open_in (general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) x0 /\
              (!u. u IN twisted_centralizer (general_linear_group rl)
                          (ring_matrix_map s) d0 /\
                   u IN gl2_unipotent_tube (rl,fl) r
                   ==> group_mul (general_linear_group rl) u d0 IN x0) /\
              continuous_map
               (subtopology
                 (general_linear_topology rl
                   (mtopology(absolute_value_metric rl fl))) x0,
                general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl))) csl /\
              (!d. d IN x0
                   ==> ?u. u IN twisted_centralizer (general_linear_group rl)
                                  (ring_matrix_map s) d0 /\
                           u IN gl2_unipotent_tube (rl,fl) r /\
                           d = group_mul (general_linear_group rl)
                                (group_inv (general_linear_group rl) (csl d))
                                (group_mul (general_linear_group rl)
                                  (group_mul (general_linear_group rl) u d0)
                                  (ring_matrix_map s (csl d))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs0 = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 hs0; el 1 hs0; el 2 hs0; el 3 hs0; el 4 hs0; el 5 hs0;
      el 6 hs0; el 7 hs0; el 10 hs0] THEN
    LABEL_TAC "bi" (el 8 hs0) THEN LABEL_TAC "bii" (el 9 hs0)) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `z:A`; `r:real`] CBDSL_CENTRAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast(butlast hs)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM o check (fun th ->
      can (term_match [] `group_homomorphism (G:(B^2^2)group,G) f`)
          (concl th))) THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
      CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
      TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [topological_ring]) THEN
    (* the root *)
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
      GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `rt:B^2^2->B^2^2`) THEN
    FIRST_ASSUM(fun th ->
      let th' = MATCH_MP CBDROOT_HOMEOMORPHIC_MAPS_ROOT th in
      LABEL_TAC "rt1" (CONJUNCT1 th') THEN
      LABEL_TAC "rt2" (CONJUNCT2 th')) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    (* the tube X *)
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `(j:A->B) z`;
      `r * (fl:B->real)(ring_of_num rl n)`] TWISTED_NORM_TUBE_CLOPEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MP_TAC(GEN `d:B^2^2` (ISPECL
     [`rl:B ring`; `fl:B->real`; `s:B->B`; `n:num`; `(j:A->B) z`;
      `r * (fl:B->real)(ring_of_num rl n)`; `d:B^2^2`]
     CBDSL_IN_TWISTED_NORM_TUBE)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      LABEL_TAC "x1" (GEN `d:B^2^2` (fst(EQ_IMP_RULE(SPEC `d:B^2^2` th)))) THEN
      LABEL_TAC "x2"
       (GEN `d:B^2^2` (snd(EQ_IMP_RULE(SPEC `d:B^2^2` th))))) THEN
    MP_TAC(el 11 hs) THEN MP_TAC(el 10 hs) THEN
    ABBREV_TAC `G = general_linear_group rl:(B^2^2)group` THEN
    ABBREV_TAC `sm = ring_matrix_map (s:B->B):B^2^2->B^2^2` THEN
    ABBREV_TAC
     `top = general_linear_topology rl
             (mtopology(absolute_value_metric rl fl)):(B^2^2)topology` THEN
    ABBREV_TAC `tr = mtopology(absolute_value_metric rl (fl:B->real))` THEN
    ABBREV_TAC `zsc:B^2^2 = ring_matrix_scalar rl ((j:A->B) z)` THEN
    ABBREV_TAC `w = gl2_unipotent_tube (rl:B ring,fl:B->real) r` THEN
    ABBREV_TAC
     `w' = gl2_unipotent_tube (rl:B ring,fl:B->real)
             (r * fl(ring_of_num rl n))` THEN
    ABBREV_TAC
     `xs = twisted_norm_tube (rl:B ring,fl:B->real) s n ((j:A->B) z)
             (r * fl(ring_of_num rl n))` THEN
    DISCH_THEN(fun zcen -> DISCH_THEN(fun winj ->
    SUBGOAL_THEN `group_inv G (zsc:B^2^2) IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
    (* the map d |-> d' = ta(d)^-1 d and what is used of it *)
    SUBGOAL_THEN
     `?dp:B^2^2->B^2^2.
         !d. dp d =
             group_mul G
              (group_inv G
                (rt (group_mul G (group_inv G zsc)
                                 (sigma_norm_pow G sm n d)))) d`
    (X_CHOOSE_THEN `dp:B^2^2->B^2^2` (LABEL_TAC "dp")) THENL
     [EXISTS_TAC
       `\d:B^2^2.
           group_mul G
            (group_inv G
              ((rt:B^2^2->B^2^2)
                (group_mul G (group_inv G zsc)
                             (sigma_norm_pow G sm n d)))) d` THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (subtopology top xs,top) (dp:B^2^2->B^2^2)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `dp = \d:B^2^2.
               group_mul G
                (group_inv G
                  ((rt:B^2^2->B^2^2)
                    (group_mul G (group_inv G zsc)
                                 (sigma_norm_pow G sm n d)))) d`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `continuous_map (subtopology top xs,top)
          (\d:B^2^2. (rt:B^2^2->B^2^2)
                      (group_mul G (group_inv G zsc)
                                   (sigma_norm_pow G sm n d)))`
      ASSUME_TAC THENL
       [SUBGOAL_THEN
         `(\d:B^2^2. (rt:B^2^2->B^2^2)
                      (group_mul G (group_inv G zsc)
                                   (sigma_norm_pow G sm n d))) =
          rt o (\d. group_mul G (group_inv G zsc) (sigma_norm_pow G sm n d))`
        SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
        EXISTS_TAC `subtopology top (w':B^2^2->bool)` THEN
        ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
          cbdsl_gcont_tac;
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                      IN_INTER] THEN
          ASM_SIMP_TAC[]];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `continuous_map (subtopology top xs,top) (\d:B^2^2. d)`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        REWRITE_TAC[CONTINUOUS_MAP_ID];
        ALL_TAC] THEN
      cbdsl_gcont_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d:B^2^2.
         d IN xs
         ==> ?ta. ta IN w /\
                  group_pow G ta n =
                  group_mul G (group_inv G zsc) (sigma_norm_pow G sm n d) /\
                  dp d = group_mul G (group_inv G ta) d`
    (LABEL_TAC "p2") THENL
     [X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
      EXISTS_TAC
       `(rt:B^2^2->B^2^2)
         (group_mul G (group_inv G zsc) (sigma_norm_pow G sm n d))` THEN
      ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "rt1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!u:B^2^2.
         u IN twisted_centralizer G sm d0 /\ u IN w
         ==> group_mul G u d0 IN xs /\ dp (group_mul G u d0) = d0`
    (LABEL_TAC "p3") THENL
     [X_GEN_TAC `u:B^2^2` THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`G:(B^2^2)group`; `sm:B^2^2->B^2^2`; `n:num`; `zsc:B^2^2`;
        `d0:B^2^2`; `u:B^2^2`] CBDSL_SLICE_NORM0) THEN
      ASM_REWRITE_TAC[zcen] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G zsc)
          (sigma_norm_pow G sm n (group_mul G (u:B^2^2) d0)) =
        group_pow G u n`
      ASSUME_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `group_pow G (u:B^2^2) n IN group_carrier G`
        MP_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
        SPEC_TAC(`group_pow G (u:B^2^2) n`,`p:B^2^2`) THEN
        GEN_TAC THEN DISCH_TAC THEN GROUP_TAC;
        ALL_TAC] THEN
      CONJ_TAC THENL
       [REMOVE_THEN "x2" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_MUL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN GROUP_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "dp" (K ALL_TAC) THEN
    REMOVE_THEN "rt1" (K ALL_TAC) THEN REMOVE_THEN "rt2" (K ALL_TAC) THEN
    (* the properties of bf (dp d) on xs *)
    SUBGOAL_THEN
     `!d:B^2^2.
         d IN xs
         ==> d IN group_carrier G /\
             dp d IN group_carrier G /\
             ring_matrix rl ((bf:B^2^2->B^2^2) (dp d)) /\
             group_mul G (dp d) (sm (bf (dp d))) =
             group_mul G (bf (dp d)) d0`
    (LABEL_TAC "q1") THENL
     [X_GEN_TAC `d:B^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(d:B^2^2) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      cbdsl_inst "p2" [`d:B^2^2`] THEN
      DISCH_THEN(X_CHOOSE_THEN `ta:B^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      MP_TAC(ISPECL
       [`G:(B^2^2)group`; `sm:B^2^2->B^2^2`; `n:num`; `w:B^2^2->bool`;
        `zsc:B^2^2`; `d:B^2^2`; `ta:B^2^2`] CBDSL_SLICE_ROOT) THEN
      ASM_REWRITE_TAC[zcen; winj] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(ta:B^2^2) IN group_carrier G` ASSUME_TAC THENL
       [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G ta) (d:B^2^2) IN group_carrier G`
      ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "bi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    (* continuity of the entries and of the determinant *)
    SUBGOAL_THEN
     `!i k. 1 <= i /\ i <= 2 /\ 1 <= k /\ k <= 2
            ==> continuous_map (subtopology top xs,tr)
                  (\d:B^2^2. ((bf:B^2^2->B^2^2) (dp d))$i$k)`
    (LABEL_TAC "ent") THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `(\d:B^2^2. ((bf:B^2^2->B^2^2) (dp d))$i$k) =
        (\d'. (bf d')$i$k) o dp`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `top:(B^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "bii" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (subtopology top xs,tr)
        (\d:B^2^2. ring_matrix_det rl ((bf:B^2^2->B^2^2) (dp d)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
      EXISTS_TAC
       `\d:B^2^2.
          ring_sub rl
           (ring_mul rl (((bf:B^2^2->B^2^2) (dp d))$1$1)
                        ((bf (dp d))$2$2))
           (ring_mul rl ((bf (dp d))$1$2) ((bf (dp d))$2$1))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `d:B^2^2` THEN
        REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN STRIP_TAC THEN
        cbdsl_inst "q1" [`d:B^2^2`] THEN
        STRIP_TAC THEN ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2];
        USE_THEN "ent" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
          [FORALL_1_2_2]) THEN
        cbdroot_cont_tac];
      ALL_TAC] THEN
    ABBREV_TAC
     `x0 = {d:B^2^2 | d IN topspace(subtopology top xs) /\
                      ring_matrix_det rl ((bf:B^2^2->B^2^2) (dp d)) IN
                      ring_carrier rl DELETE ring_0 rl}` THEN
    SUBGOAL_THEN `open_in top (x0:B^2^2->bool)` ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `xs:B^2^2->bool` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "x0" THEN
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `tr:B topology` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC OPEN_IN_HAUSDORFF_DELETE THEN CONJ_TAC THENL
       [EXPAND_TAC "tr" THEN REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY];
        FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) &&
          rand(concl th) = `ring_carrier (rl:B ring)`)) THEN
        REWRITE_TAC[OPEN_IN_TOPSPACE]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d:B^2^2.
         d IN x0 <=>
         d IN xs /\ ~(ring_matrix_det rl ((bf:B^2^2->B^2^2) (dp d)) =
                      ring_0 rl)`
    (LABEL_TAC "x0") THENL
     [GEN_TAC THEN EXPAND_TAC "x0" THEN
      REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_DELETE;
                  RING_MATRIX_DET] THEN
      ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!d:B^2^2. d IN xs /\
                ~(ring_matrix_det rl ((bf:B^2^2->B^2^2) (dp d)) = ring_0 rl)
                ==> bf (dp d) IN group_carrier G`
    (LABEL_TAC "bg") THENL
     [X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN
      cbdsl_inst "q1" [`d:B^2^2`] THEN
      STRIP_TAC THEN EXPAND_TAC "G" THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET];
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`x0:B^2^2->bool`;
      `\d:B^2^2. group_inv G ((bf:B^2^2->B^2^2) (dp d))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `u:B^2^2` THEN STRIP_TAC THEN
      cbdsl_inst "p3" [`u:B^2^2`] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_1; FIELD_NONTRIVIAL];
      MATCH_MP_TAC CONTINUOUS_MAP_GROUP_INV THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`; `subtopology top (x0:B^2^2->bool)`;
        `\d:B^2^2. (bf:B^2^2->B^2^2) (dp d)`]
       (INST_TYPE [`:B`,`:A`; `:B^2^2`,`:B`; `:2`,`:N`]
          CBDROOT_CONTINUOUS_INTO_GL_FIELD)) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN
        USE_THEN "bg" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
        EXISTS_TAC `xs:B^2^2->bool` THEN CONJ_TAC THENL
         [USE_THEN "ent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET] THEN ASM_SIMP_TAC[]]];
      X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN
      cbdsl_inst "q1" [`d:B^2^2`] THEN
      STRIP_TAC THEN
      cbdsl_inst "bg" [`d:B^2^2`] THEN
      DISCH_TAC THEN
      cbdsl_inst "p2" [`d:B^2^2`] THEN
      DISCH_THEN(X_CHOOSE_THEN `ta:B^2^2`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
      MP_TAC(ISPECL
       [`G:(B^2^2)group`; `sm:B^2^2->B^2^2`; `n:num`; `w:B^2^2->bool`;
        `zsc:B^2^2`; `d0:B^2^2`; `d:B^2^2`; `ta:B^2^2`;
        `(bf:B^2^2->B^2^2) (group_mul G (group_inv G ta) (d:B^2^2))`]
       CBDSL_SLICE_LOCAL) THEN
      ASM_REWRITE_TAC[zcen; winj]]))));;

(* ------------------------------------------------------------------------- *)
(* The averaging maps of degree 2 and 3 give the local slices.               *)
(* ------------------------------------------------------------------------- *)

let CBDSL_CENTRAL_SLICE_EXISTS = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) z (d0:B^2^2) (r:real).
        local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
        ring_unit rk z /\
        d0 IN group_carrier(general_linear_group rl) /\
        sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d0 =
        ring_matrix_scalar rl (j z) /\
        &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
        (?c. c IN ring_carrier rl /\ fl c = r)
        ==> ?x0 csl.
              open_in (general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) x0 /\
              (!u. u IN twisted_centralizer (general_linear_group rl)
                          (ring_matrix_map s) d0 /\
                   u IN gl2_unipotent_tube (rl,fl) r
                   ==> group_mul (general_linear_group rl) u d0 IN x0) /\
              continuous_map
               (subtopology
                 (general_linear_topology rl
                   (mtopology(absolute_value_metric rl fl))) x0,
                general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl))) csl /\
              (!d. d IN x0
                   ==> ?u. u IN twisted_centralizer (general_linear_group rl)
                                  (ring_matrix_map s) d0 /\
                           u IN gl2_unipotent_tube (rl,fl) r /\
                           d = group_mul (general_linear_group rl)
                                (group_inv (general_linear_group rl) (csl d))
                                (group_mul (general_linear_group rl)
                                  (group_mul (general_linear_group rl) u d0)
                                  (ring_matrix_map s (csl d))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM o check (fun th ->
    can (term_match [] `group_homomorphism (G:(B^2^2)group,G) f`)
        (concl th))) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
    CBDROOT_LAMBDA) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  (* the scalar 1/n *)
  SUBGOAL_THEN
   `ring_inv rl (ring_of_num rl n:B) IN ring_carrier rl /\
    ring_mul rl (ring_of_num rl n) (ring_inv rl (ring_of_num rl n:B)) =
    ring_1 rl /\
    (s:B->B) (ring_inv rl (ring_of_num rl n)) =
    ring_inv rl (ring_of_num rl n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV] THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num rl n:B`) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ci:B = ring_inv rl (ring_of_num rl n)` THEN
  SUBGOAL_THEN
   `ring_matrix rl (d0:B^2^2) /\ ring_unit rl (ring_matrix_det rl d0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d':B^2^2.
       d' IN group_carrier(general_linear_group rl)
       ==> ring_matrix rl d' /\ ring_matrix rl (ring_matrix_map (s:B->B) d')`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:B->B) (d':B^2^2) IN
      group_carrier(general_linear_group rl)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THENL
   [MATCH_MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `2`; `z:A`; `d0:B^2^2`; `r:real`;
      `\d':B^2^2.
          ring_matrix_mul rl (ring_matrix_scalar rl (ci:B))
           (ring_matrix_add rl (ring_matrix_1 rl)
             (group_mul (general_linear_group rl) d'
               (group_inv (general_linear_group rl) (d0:B^2^2))))`]
     CBDSL_CENTRAL_SLICE_GEN) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `d':B^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[RING_MATRIX_MUL] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rl)
          (group_mul (general_linear_group rl) (d':B^2^2)
            (group_inv (general_linear_group rl) d0)) d0 = d' /\
        group_mul (general_linear_group rl) d'
          (ring_matrix_map (s:B->B)
            (group_mul (general_linear_group rl) d'
              (group_inv (general_linear_group rl) d0))) = d0`
      MP_TAC THENL
       [CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV] THEN
        MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                       `ring_matrix_map (s:B->B):B^2^2->B^2^2`;
                       `d':B^2^2`] CBDSL_SIGMA_NORM_POW_2_3) THEN
        MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                       `ring_matrix_map (s:B->B):B^2^2->B^2^2`;
                       `d0:B^2^2`] CBDSL_SIGMA_NORM_POW_2_3) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
        DISCH_THEN(MP_TAC o SYM o CONJUNCT1) THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) =
          `ring_matrix_scalar rl ((j:A->B) z):B^2^2`)) THEN
        SUBGOAL_THEN
         `ring_matrix_map (s:B->B) (d':B^2^2) IN
          group_carrier(general_linear_group rl) /\
          ring_matrix_map (s:B->B) (d0:B^2^2) IN
          group_carrier(general_linear_group rl)`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        SPEC_TAC(`ring_matrix_map (s:B->B) (d0:B^2^2)`,`sd0:B^2^2`) THEN
        SPEC_TAC(`ring_matrix_map (s:B->B) (d':B^2^2)`,`sd':B^2^2`) THEN
        REPEAT GEN_TAC THEN STRIP_TAC THEN GROUP_TAC;
        REWRITE_TAC[CBDSL_GL_OPS] THEN STRIP_TAC THEN
        MATCH_MP_TAC CBDSL_HILBERT90_2 THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL]];
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`;
        `general_linear_topology rl
          (mtopology(absolute_value_metric rl (fl:B->real))):
         (B^2^2)topology`;
        `ci:B`;
        `\d':B^2^2. group_mul (general_linear_group rl) d'
                      (group_inv (general_linear_group rl) (d0:B^2^2))`]
       (INST_TYPE [`:B`,`:A`; `:B^2^2`,`:B`] CBDSL_CONTINUOUS_AVERAGE)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
        REWRITE_TAC[CBDSL_GL_OPS; RING_MATRIX_MUL];
        MATCH_MP_TAC CBDSL_CONTINUOUS_ENTRY THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN
         `group_inv (general_linear_group rl) (d0:B^2^2) IN
          group_carrier(general_linear_group rl)`
        ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
        cbdsl_gcont_tac];
      ASM_SIMP_TAC[GROUP_MUL_RINV] THEN
      REWRITE_TAC[CBDSL_GL_OPS] THEN
      MATCH_MP_TAC(CONJUNCT1 CBDSL_AVERAGE_ONE) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `3`; `z:A`; `d0:B^2^2`; `r:real`;
      `\d':B^2^2.
          ring_matrix_mul rl (ring_matrix_scalar rl (ci:B))
           (ring_matrix_add rl (ring_matrix_1 rl)
             (ring_matrix_add rl
               (group_mul (general_linear_group rl) d'
                 (group_inv (general_linear_group rl) (d0:B^2^2)))
               (group_mul (general_linear_group rl)
                 (group_mul (general_linear_group rl) d'
                   (ring_matrix_map (s:B->B) d'))
                 (group_inv (general_linear_group rl)
                   (group_mul (general_linear_group rl) d0
                     (ring_matrix_map s d0))))))`]
     CBDSL_CENTRAL_SLICE_GEN) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `d':B^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[RING_MATRIX_MUL] THEN
      SUBGOAL_THEN
       `ring_matrix_map (s:B->B) (d':B^2^2) IN
        group_carrier(general_linear_group rl) /\
        ring_matrix_map (s:B->B) (d0:B^2^2) IN
        group_carrier(general_linear_group rl) /\
        ring_matrix_map (s:B->B) (ring_matrix_map s (d':B^2^2)) IN
        group_carrier(general_linear_group rl) /\
        ring_matrix_map (s:B->B) (ring_matrix_map s (d0:B^2^2)) IN
        group_carrier(general_linear_group rl)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rl)
          (group_mul (general_linear_group rl) (d':B^2^2)
            (group_inv (general_linear_group rl) d0)) d0 = d' /\
        group_mul (general_linear_group rl) d'
          (ring_matrix_map (s:B->B)
            (group_mul (general_linear_group rl) d'
              (group_inv (general_linear_group rl) d0))) =
        group_mul (general_linear_group rl)
          (group_mul (general_linear_group rl)
            (group_mul (general_linear_group rl) d' (ring_matrix_map s d'))
            (group_inv (general_linear_group rl)
              (group_mul (general_linear_group rl) d0
                (ring_matrix_map s d0)))) d0 /\
        group_mul (general_linear_group rl) d'
          (ring_matrix_map (s:B->B)
            (group_mul (general_linear_group rl)
              (group_mul (general_linear_group rl) d' (ring_matrix_map s d'))
              (group_inv (general_linear_group rl)
                (group_mul (general_linear_group rl) d0
                  (ring_matrix_map s d0))))) = d0`
      MP_TAC THENL
       [CONJ_TAC THENL [GROUP_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[GROUP_INV; GROUP_MUL] THEN
        MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                       `ring_matrix_map (s:B->B):B^2^2->B^2^2`;
                       `d':B^2^2`] CBDSL_SIGMA_NORM_POW_2_3) THEN
        MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                       `ring_matrix_map (s:B->B):B^2^2->B^2^2`;
                       `d0:B^2^2`] CBDSL_SIGMA_NORM_POW_2_3) THEN
        ASM_SIMP_TAC[] THEN
        DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
        DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) =
          `ring_matrix_scalar rl ((j:A->B) z):B^2^2`)) THEN
        MAP_EVERY UNDISCH_TAC
         [`ring_matrix_map (s:B->B) (ring_matrix_map s (d0:B^2^2)) IN
           group_carrier(general_linear_group rl)`;
          `ring_matrix_map (s:B->B) (ring_matrix_map s (d':B^2^2)) IN
           group_carrier(general_linear_group rl)`;
          `ring_matrix_map (s:B->B) (d0:B^2^2) IN
           group_carrier(general_linear_group rl)`;
          `ring_matrix_map (s:B->B) (d':B^2^2) IN
           group_carrier(general_linear_group rl)`] THEN
        SPEC_TAC(`ring_matrix_map (s:B->B) (ring_matrix_map s (d0:B^2^2))`,
                 `ssd0:B^2^2`) THEN
        SPEC_TAC(`ring_matrix_map (s:B->B) (ring_matrix_map s (d':B^2^2))`,
                 `ssd':B^2^2`) THEN
        SPEC_TAC(`ring_matrix_map (s:B->B) (d0:B^2^2)`,`sd0:B^2^2`) THEN
        SPEC_TAC(`ring_matrix_map (s:B->B) (d':B^2^2)`,`sd':B^2^2`) THEN
        REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
        CONJ_TAC THENL
         [GROUP_TAC;
          FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC];
        REWRITE_TAC[CBDSL_GL_OPS] THEN STRIP_TAC THEN
        MATCH_MP_TAC CBDSL_HILBERT90_3 THEN
        ASM_SIMP_TAC[RING_MATRIX_MUL]];
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`;
        `general_linear_topology rl
          (mtopology(absolute_value_metric rl (fl:B->real))):
         (B^2^2)topology`;
        `ci:B`;
        `\d':B^2^2.
            ring_matrix_add rl
             (group_mul (general_linear_group rl) d'
               (group_inv (general_linear_group rl) (d0:B^2^2)))
             (group_mul (general_linear_group rl)
               (group_mul (general_linear_group rl) d'
                 (ring_matrix_map (s:B->B) d'))
               (group_inv (general_linear_group rl)
                 (group_mul (general_linear_group rl) d0
                   (ring_matrix_map s d0))))`]
       (INST_TYPE [`:B`,`:A`; `:B^2^2`,`:B`] CBDSL_CONTINUOUS_AVERAGE)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `group_inv (general_linear_group rl) (d0:B^2^2) IN
        group_carrier(general_linear_group rl) /\
        group_inv (general_linear_group rl)
          (group_mul (general_linear_group rl) (d0:B^2^2)
            (ring_matrix_map (s:B->B) d0)) IN
        group_carrier(general_linear_group rl)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MATRIX_ADD THEN
        REWRITE_TAC[CBDSL_GL_OPS; RING_MATRIX_MUL];
        MP_TAC(ISPECL
         [`rl:B ring`; `fl:B->real`;
          `general_linear_topology rl
            (mtopology(absolute_value_metric rl (fl:B->real))):
           (B^2^2)topology`;
          `\d':B^2^2. group_mul (general_linear_group rl) d'
                        (group_inv (general_linear_group rl) (d0:B^2^2))`;
          `\d':B^2^2.
              group_mul (general_linear_group rl)
               (group_mul (general_linear_group rl) d'
                 (ring_matrix_map (s:B->B) d'))
               (group_inv (general_linear_group rl)
                 (group_mul (general_linear_group rl) (d0:B^2^2)
                   (ring_matrix_map s d0)))`]
         (INST_TYPE [`:B`,`:A`; `:B^2^2`,`:B`]
            CBDSL_CONTINUOUS_ENTRY_ADD)) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
        MATCH_MP_TAC CBDSL_CONTINUOUS_ENTRY THEN ASM_REWRITE_TAC[] THEN
        cbdsl_gcont_tac];
      ASM_SIMP_TAC[GROUP_MUL_RINV; GROUP_MUL] THEN
      REWRITE_TAC[CBDSL_GL_OPS] THEN
      MATCH_MP_TAC(CONJUNCT2 CBDSL_AVERAGE_ONE) THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Compactness modulo the twisted centralizer (S4 of the design study).      *)
(* ------------------------------------------------------------------------- *)

let CENTRAL_SLICE_COMPACT = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
     z (d0:B^2^2) (r:real) (c:B^2^2->bool).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\ ring_unit rk
       z /\ d0 IN group_carrier(general_linear_group rl:(B^2^2)group) /\
   sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d0) = ring_matrix_scalar rl (j z) /\ &0 < r /\ r <
       fl(ring_of_num rl n) pow 2 /\ (?c. c IN ring_carrier rl /\ fl c = r) /\
   compact_in (general_linear_topology rl (mtopology(absolute_value_metric rl
       fl)):(B^2^2)topology) c
   ==> ?w. compact_in (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) w /\
           !x u. x IN group_carrier(general_linear_group rl:(B^2^2)group) /\ u
               IN twisted_centralizer (general_linear_group rl:(B^2^2)group)
               (ring_matrix_map s:B^2^2->B^2^2) (d0) /\ u IN gl2_unipotent_tube
               (rl,fl) (r) /\
                 group_mul (general_linear_group rl:(B^2^2)group) (group_inv
                     (general_linear_group rl:(B^2^2)group) (x)) (group_mul
                     (general_linear_group rl:(B^2^2)group) (group_mul
                     (general_linear_group rl:(B^2^2)group) u d0)
                     ((ring_matrix_map s:B^2^2->B^2^2) (x))) IN c
                 ==> ?h y. h IN twisted_centralizer (general_linear_group
                     rl:(B^2^2)group) (ring_matrix_map s:B^2^2->B^2^2) (d0) /\
                     y IN w /\ x = group_mul (general_linear_group
                     rl:(B^2^2)group) h y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `z:A`; `d0:B^2^2`; `r:real`]
   CBDSL_CENTRAL_SLICE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:B^2^2->bool`
   (X_CHOOSE_THEN `csl:B^2^2->B^2^2` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `z:A`; `r:real`] CBDSL_CENTRAL_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(el 0 (CONJUNCTS th)) THEN
    ASSUME_TAC(el 9 (CONJUNCTS th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
  MP_TAC(ISPECL
   [`general_linear_group rl:(B^2^2)group`;
    `general_linear_topology rl
      (mtopology(absolute_value_metric rl (fl:B->real))):(B^2^2)topology`;
    `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `d0:B^2^2`;
    `{u:B^2^2 | u IN twisted_centralizer (general_linear_group rl)
                       (ring_matrix_map (s:B->B)) d0 /\
                u IN gl2_unipotent_tube (rl,fl) r}`;
    `twisted_norm_tube (rl:B ring,fl:B->real) s n ((j:A->B) z)
       (r * fl(ring_of_num rl n))`;
    `x0:B^2^2->bool`; `csl:B^2^2->B^2^2`; `c:B^2^2->bool`]
   CBDSL_SLICE_COMPACT) THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM CONJ_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; CBDROOT_IN_TUBE] THEN SIMP_TAC[];
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `(j:A->B) z`;
      `r * (fl:B->real)(ring_of_num rl n)`] TWISTED_NORM_TUBE_CLOPEN) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    X_GEN_TAC `d:B^2^2` THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `z:A`; `d0:B^2^2`; `r:real`; `d:B^2^2`]
     CENTRAL_SLICE_SATURATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B^2^2`; `u:B^2^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `z:A`; `d0:B^2^2`; `r:real`;
      `group_mul (general_linear_group rl)
        (group_inv (general_linear_group rl) (x:B^2^2))
        (group_mul (general_linear_group rl)
          (group_mul (general_linear_group rl) u d0)
          (ring_matrix_map (s:B->B) x))`]
     CENTRAL_SLICE_SATURATION) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:B^2^2`; `u:B^2^2`] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`; `z:A`; `d0:B^2^2`; `r:real`; `u:B^2^2`;
      `u':B^2^2`; `x:B^2^2`; `x':B^2^2`] CENTRAL_SLICE_SEPARATION) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The square root near 1 in a local field of characteristic 0, from the     *)
(* root of GL2 at exponent 2 applied to scalar matrices: existence,          *)
(* uniqueness, continuity. Scalar matrices in the unipotent tube.            *)
(* ------------------------------------------------------------------------- *)

let CBDSL_SCALAR_IN_TUBE = prove
 (`!(k:A ring) f e x.
        local_field_absolute_value k f /\ x IN ring_carrier k /\
        f(ring_sub k x (ring_1 k)) <= e /\ e < &1
        ==> ring_unit k x /\
            (ring_matrix_scalar k x:A^2^2) IN gl2_unipotent_tube (k,f) e`,
  let lemma1 = RING_RULE
   `ring_sub r (ring_add r x x) (ring_of_num r 2):A =
    ring_mul r (ring_of_num r 2) (ring_sub r x (ring_1 r))`
  and lemma2 = RING_RULE
   `ring_add r (ring_sub r (ring_1 r) (ring_add r x x))
               (ring_sub r (ring_mul r x x)
                           (ring_mul r (ring_0 r) (ring_0 r))):A =
    ring_mul r (ring_sub r x (ring_1 r)) (ring_sub r x (ring_1 r))` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(f:A->real) (ring_sub k (ring_0 k) (ring_1 k)) <= e` THEN
    ASM_SIMP_TAC[RING_SUB_LZERO; RING_1; ABSOLUTE_VALUE_NEG;
                 ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (x:A)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CBDROOT_IN_TUBE; IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0;
               lemma1; lemma2; ABSOLUTE_VALUE_MUL; RING_SUB; RING_OF_NUM;
               RING_1] THEN
  SUBGOAL_THEN
   `&0 <= (f:A->real) (ring_sub k x (ring_1 k)) /\
    &0 <= f(ring_of_num k 2:A) /\ f(ring_of_num k 2:A) <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN
    EXISTS_TAC `k:A ring` THEN ASM_SIMP_TAC[RING_SUB; RING_OF_NUM; RING_1];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * (f:A->real) (ring_sub k x (ring_1 k))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[REAL_MUL_LID]];
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[]]);;

let CBDSL_SCALAR_TUBE_BOUND = prove
 (`!(k:A ring) f e x.
        local_field_absolute_value k f /\ x IN ring_carrier k /\ &0 <= e /\
        (ring_matrix_scalar k x:A^2^2) IN gl2_unipotent_tube (k,f) e
        ==> f(ring_sub k x (ring_1 k)) <= e`,
  let lemma2 = RING_RULE
   `ring_add r (ring_sub r (ring_1 r) (ring_add r x x))
               (ring_sub r (ring_mul r x x)
                           (ring_mul r (ring_0 r) (ring_0 r))):A =
    ring_mul r (ring_sub r x (ring_1 r)) (ring_sub r x (ring_1 r))` in
  REPEAT GEN_TAC THEN REWRITE_TAC[CBDROOT_IN_TUBE] THEN
  REWRITE_TAC[RING_MATRIX_SCALAR_EQ_MAT2] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `(e:real) pow 2`)) (concl th))) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_0;
               lemma2; ABSOLUTE_VALUE_MUL; RING_SUB; RING_1] THEN
  REWRITE_TAC[GSYM REAL_POW_2] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN
  ASM_REWRITE_TAC[ARITH_EQ]);;

let CBDSL_ID_IN_TUBE = prove
 (`!(k:A ring) f e.
        local_field_absolute_value k f /\ &0 <= e /\ e < &1
        ==> group_id(general_linear_group k:(A^2^2)group) IN
            gl2_unipotent_tube (k,f) e`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `e:real`; `ring_1 k:A`]
    CBDSL_SCALAR_IN_TUBE) THEN
  ASM_SIMP_TAC[RING_1; RING_SUB_REFL; ABSOLUTE_VALUE_0;
               RING_MATRIX_SCALAR_1; CBDSL_GL_OPS]);;

let CBDSL_SQRT = prove
 (`!(k:A ring) f.
        local_field_absolute_value k f /\ ring_char k = 0
        ==> ?e e' sq.
              &0 < e /\ e <= e' /\ e' < &1 /\
              (!x. x IN ring_carrier k /\ f(ring_sub k x (ring_1 k)) <= e
                   ==> sq x IN ring_carrier k /\
                       ring_mul k (sq x) (sq x) = x /\
                       f(ring_sub k (sq x) (ring_1 k)) <= e') /\
              (!x y. x IN ring_carrier k /\
                     f(ring_sub k x (ring_1 k)) <= e /\
                     y IN ring_carrier k /\
                     f(ring_sub k y (ring_1 k)) <= e' /\
                     ring_mul k y y = x
                     ==> sq x = y) /\
              continuous_map
               (subtopology (mtopology(absolute_value_metric k f))
                 {x | x IN ring_carrier k /\
                      f(ring_sub k x (ring_1 k)) <= e},
                mtopology(absolute_value_metric k f)) sq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDSL_SMALL_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < (f:A->real) c` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `k:A ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `2`; `(f:A->real) c`]
    CBDROOT_LAMBDA) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `2`; `(f:A->real) c`]
    (INST_TYPE [`:A`,`:B`] GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE)) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ANTS_TAC THENL
   [EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `rt:A^2^2->A^2^2`) THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP CBDROOT_HOMEOMORPHIC_MAPS_ROOT th in
    LABEL_TAC "rt1" (CONJUNCT1 th') THEN
    LABEL_TAC "rt2" (CONJUNCT2 th')) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `e = (f:A->real) c * f(ring_of_num k 2:A)` THEN
  SUBGOAL_THEN `&0 < e /\ e <= (f:A->real) c /\ e < &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the root of a scalar matrix is a scalar matrix *)
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k /\ f(ring_sub k x (ring_1 k)) <= e
          ==> ?c0. c0 IN ring_carrier k /\
                   (rt:A^2^2->A^2^2) (ring_matrix_scalar k x) =
                   ring_matrix_scalar k c0 /\
                   ring_mul k c0 c0 = x /\
                   f(ring_sub k c0 (ring_1 k)) <= f c`
  (LABEL_TAC "sc") THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `e:real`; `x:A`]
      CBDSL_SCALAR_IN_TUBE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    cbdsl_inst "rt1" [`ring_matrix_scalar k (x:A):A^2^2`] THEN
    ABBREV_TAC `g:A^2^2 = rt(ring_matrix_scalar k (x:A):A^2^2)` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A`]
      (INST_TYPE [`:2`,`:N`] CBDSL_SCALAR_GL)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cen"))) THEN
    SUBGOAL_THEN `(g:A^2^2) IN group_carrier(general_linear_group k)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(g:A^2^2) IN gl2_unipotent_tube (k,f) (f(c:A))` THEN
      SIMP_TAC[CBDROOT_IN_TUBE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(g:A^2^2) IN
      group_centralizer (general_linear_group k)
                        (group_carrier(general_linear_group k))`
    MP_TAC THENL
     [REWRITE_TAC[group_centralizer; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A^2^2` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group k)
          (group_inv (general_linear_group k) y)
          (group_mul (general_linear_group k) (g:A^2^2) y) = g`
      MP_TAC THENL
       [MATCH_MP_TAC CBDROOT_POWER_INJECTIVE THEN
        MAP_EVERY EXISTS_TAC
         [`k:A ring`; `f:A->real`; `2`; `(f:A->real) c`] THEN
        ASM_REWRITE_TAC[ARITH_EQ] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(f:A->real) c`]
            (INST_TYPE [`:A`,`:B`] GL2_UNIPOTENT_TUBE_INVARIANT)) THEN
          ASM_REWRITE_TAC[] THEN
          DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[CBDROOT_GROUP_POW_CONJ] THEN
          REMOVE_THEN "cen" (MP_TAC o SPEC `y:A^2^2`) THEN
          ASM_REWRITE_TAC[] THEN cbdsl_group_tac];
        GROUP_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GROUP_CENTRE_GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c0:A` THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER o check (fun th ->
      concl th = `ring_unit k (c0:A)`)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC
       `group_pow (general_linear_group k) (g:A^2^2) 2 =
        ring_matrix_scalar k x` THEN
      ASM_SIMP_TAC[CBDROOT_GL_POW_2_3; RING_MATRIX_SCALAR;
                   RING_MATRIX_SCALAR_MUL] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\m:A^2^2. m$1$1`) THEN
      SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH];
      MATCH_MP_TAC CBDSL_SCALAR_TUBE_BOUND THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `g:A^2^2`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`e:real`; `(f:A->real) c`;
    `\x:A. ((rt:A^2^2->A^2^2) (ring_matrix_scalar k x))$1$1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    cbdsl_inst "sc" [`x:A`] THEN
    DISCH_THEN(X_CHOOSE_THEN `c0:A` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(f:A->real) c`; `y:A`]
      CBDSL_SCALAR_IN_TUBE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_pow (general_linear_group k)
        (ring_matrix_scalar k (y:A):A^2^2) 2 = ring_matrix_scalar k x`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[CBDROOT_GL_POW_2_3; RING_MATRIX_SCALAR;
                   RING_MATRIX_SCALAR_MUL];
      ALL_TAC] THEN
    cbdsl_inst "rt2" [`ring_matrix_scalar k (y:A):A^2^2`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH];
    SUBGOAL_THEN
     `(\x:A. ((rt:A^2^2->A^2^2) (ring_matrix_scalar k x))$1$1) =
      (\g:A^2^2. g$1$1) o rt o (\x. ring_matrix_scalar k x)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `general_linear_topology k
       (mtopology(absolute_value_metric k (f:A->real))):(A^2^2)topology` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `subtopology
         (general_linear_topology k
           (mtopology(absolute_value_metric k (f:A->real))):(A^2^2)topology)
         (gl2_unipotent_tube (k,f) e)` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC(INST_TYPE [`:A`,`:B`; `:2`,`:N`]
          CBDROOT_CONTINUOUS_INTO_GL_FIELD) THEN
        ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_ELIM_THM;
                        DIMINDEX_2] THEN
        CONJ_TAC THENL
         [X_GEN_TAC `x:A` THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `e:real`; `x:A`]
            CBDSL_SCALAR_IN_TUBE) THEN
          ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR] THEN SIMP_TAC[];
          MP_TAC(ISPECL [`k:A ring`; `f:A->real`]
            TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
          ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
          REWRITE_TAC[FORALL_1_2_2] THEN
          SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT; DIMINDEX_2; ARITH] THEN
          REPEAT CONJ_TAC THEN
          TRY(MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
              REWRITE_TAC[CONTINUOUS_MAP_ID] THEN NO_TAC) THEN
          MATCH_MP_TAC CBDROOT_CONTINUOUS_RING_CONST THEN
          EXISTS_TAC `k:A ring` THEN ASM_REWRITE_TAC[RING_0]];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                    IN_ELIM_THM] THEN
        X_GEN_TAC `x:A` THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `e:real`; `x:A`]
          CBDSL_SCALAR_IN_TUBE) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDROOT_CONTINUOUS_GL2) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`1`; `1`] o CONJUNCT1) THEN
      REWRITE_TAC[ARITH]]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugation chart of GL2 of a local field of characteristic 0 at a    *)
(* regular element t0 (S7 of the design study, with what the regular slice   *)
(* needs of it): for g near t0, with w the square root near 1 of             *)
(* disc(g)/disc(t0), the element t = al + w t0 of the algebra of t0 has the  *)
(* characteristic polynomial of g, and m = t + g - trace g satisfies         *)
(* t m = m g; y = m(t0)^-1 m.                                                *)
(* ------------------------------------------------------------------------- *)

let CBDSL_CONJ_CHART = prove
 (`!(k:A ring) (f:A->real) (t0:A^2^2).
        local_field_absolute_value k f /\ ring_char k = 0 /\
        t0 IN group_carrier(general_linear_group k) /\
        gl2_regular_semisimple k t0
        ==> ?v y t.
              open_in (general_linear_topology k
                        (mtopology(absolute_value_metric k f))) v /\
              t0 IN v /\
              continuous_map
               (subtopology
                 (general_linear_topology k
                   (mtopology(absolute_value_metric k f))) v,
                general_linear_topology k
                 (mtopology(absolute_value_metric k f))) y /\
              continuous_map
               (subtopology
                 (general_linear_topology k
                   (mtopology(absolute_value_metric k f))) v,
                general_linear_topology k
                 (mtopology(absolute_value_metric k f))) t /\
              y t0 = group_id(general_linear_group k) /\ t t0 = t0 /\
              (!g. g IN v
                   ==> g IN group_carrier(general_linear_group k) /\
                       y g IN group_carrier(general_linear_group k) /\
                       t g IN group_carrier(general_linear_group k) /\
                       g = group_mul (general_linear_group k)
                            (group_inv (general_linear_group k) (y g))
                            (group_mul (general_linear_group k) (t g) (y g)) /\
                       gl2_regular_semisimple k (t g) /\
                       (!x. ring_matrix k x /\
                            ring_matrix_mul k x t0 = ring_matrix_mul k t0 x
                            ==> ring_matrix_mul k x (t g) =
                                ring_matrix_mul k (t g) x)) /\
              (!a g. ring_automorphism k a /\
                     (!x. x IN ring_carrier k ==> f(a x) = f x) /\
                     ring_matrix_map a t0 = t0 /\ g IN v /\
                     a(ring_matrix_trace k g) = ring_matrix_trace k g /\
                     a(ring_matrix_det k g) = ring_matrix_det k g
                     ==> ring_matrix_map a (t g) = t g)`,
  let lemma_q = REWRITE_RULE[IMP_IMP] (RING_RULE
   `ring_mul r D0 iD = ring_1 r
    ==> ring_mul r (ring_mul r (x:A) iD) D0 = x`)
  and lemma_t0 = RING_RULE
   `ring_add r (ring_mul r h (ring_sub r (ring_add r p q)
                  (ring_mul r (ring_1 r) (ring_add r p q))))
               (ring_mul r (ring_1 r) x):A = x` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_ring]) THEN
  SUBGOAL_THEN
   `topological_group (general_linear_group k:(A^2^2)group)
      (general_linear_topology k (mtopology(absolute_value_metric k f)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    UNDISCH_TAC
     `topological_ring k (mtopology(absolute_value_metric k (f:A->real)))` THEN
    REWRITE_TAC[topological_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `topspace(general_linear_topology k
      (mtopology(absolute_value_metric k (f:A->real))):(A^2^2)topology) =
    group_carrier(general_linear_group k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[TOPSPACE_GENERAL_LINEAR_TOPOLOGY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDROOT_CONTINUOUS_GL2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ent") STRIP_ASSUME_TAC) THEN
  (* the element t0 *)
  SUBGOAL_THEN
   `ring_matrix k (t0:A^2^2) /\ ring_unit k (ring_matrix_det k t0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o check (fun th ->
      concl th = `ring_matrix k (t0:A^2^2)`)) THEN
  MP_TAC(ISPECL [`k:A ring`; `t0:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDSL_REGULAR] o
    check (fun th -> concl th = `gl2_regular_semisimple k (t0:A^2^2)`)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `p11:A = (t0:A^2^2)$1$1` THEN
  ABBREV_TAC `p12:A = (t0:A^2^2)$1$2` THEN
  ABBREV_TAC `p21:A = (t0:A^2^2)$2$1` THEN
  ABBREV_TAC `p22:A = (t0:A^2^2)$2$2` THEN
  ABBREV_TAC
   `D0:A = ring_sub k (ring_mul k (ring_add k p11 p22) (ring_add k p11 p22))
             (ring_mul k (ring_of_num k 4)
               (ring_sub k (ring_mul k p11 p22) (ring_mul k p12 p21)))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(D0:A) IN ring_carrier k /\ ~(D0 = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit k (D0:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num k 2:A = ring_0 k)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char (k:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv k (D0:A) IN ring_carrier k /\
    ring_mul k D0 (ring_inv k D0) = ring_1 k /\
    ring_inv k (ring_of_num k 2:A) IN ring_carrier k /\
    ring_mul k (ring_of_num k 2) (ring_inv k (ring_of_num k 2:A)) = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV]; ALL_TAC] THEN
  ABBREV_TAC `iD:A = ring_inv k D0` THEN
  ABBREV_TAC `h:A = ring_inv k (ring_of_num k 2)` THEN
  (* the square root *)
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] CBDSL_SQRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (X_CHOOSE_THEN `e':real`
   (X_CHOOSE_THEN `sq:A->A`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sq1")
         (CONJUNCTS_THEN2 (LABEL_TAC "sq2") (LABEL_TAC "sqc"))))))))) THEN
  ABBREV_TAC `G = general_linear_group k:(A^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology k
           (mtopology(absolute_value_metric k f)):(A^2^2)topology` THEN
  ABBREV_TAC `tr = mtopology(absolute_value_metric k (f:A->real))` THEN
  SUBGOAL_THEN
   `!g:A^2^2. g IN group_carrier G
              ==> ring_matrix k g /\ ring_unit k (ring_matrix_det k g) /\
                  g$1$1 IN ring_carrier k /\ g$1$2 IN ring_carrier k /\
                  g$2$1 IN ring_carrier k /\ g$2$2 IN ring_carrier k`
  (LABEL_TAC "gl") THENL
   [GEN_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the first neighbourhood: disc(g)/disc(t0) near 1 *)
  SUBGOAL_THEN
   `continuous_map (top,tr)
     (\g:A^2^2. ring_mul k
         (ring_sub k
           (ring_mul k (ring_matrix_trace k g) (ring_matrix_trace k g))
           (ring_mul k (ring_of_num k 4) (ring_matrix_det k g))) iD)`
  ASSUME_TAC THENL [cbdroot_cont_tac; ALL_TAC] THEN
  ABBREV_TAC
   `v1 = {g:A^2^2 | g IN topspace top /\
                    ring_mul k
                     (ring_sub k
                       (ring_mul k (ring_matrix_trace k g)
                                   (ring_matrix_trace k g))
                       (ring_mul k (ring_of_num k 4) (ring_matrix_det k g)))
                     iD IN
                    mcball (absolute_value_metric k f) (ring_1 k,e)}` THEN
  SUBGOAL_THEN `open_in top (v1:A^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "v1" THEN MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `tr:A topology` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "tr" THEN MATCH_MP_TAC OPEN_IN_NONARCHIMEDEAN_MCBALL_FIELD THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!g:A^2^2.
        g IN v1
        ==> g IN group_carrier G /\
            f(ring_sub k
               (ring_mul k
                 (ring_sub k
                   (ring_mul k (ring_matrix_trace k g)
                               (ring_matrix_trace k g))
                   (ring_mul k (ring_of_num k 4) (ring_matrix_det k g)))
                 iD)
               (ring_1 k)) <= e) /\
    (!g:A^2^2.
        g IN group_carrier G /\
        f(ring_sub k
           (ring_mul k
             (ring_sub k
               (ring_mul k (ring_matrix_trace k g) (ring_matrix_trace k g))
               (ring_mul k (ring_of_num k 4) (ring_matrix_det k g)))
             iD)
           (ring_1 k)) <= e
        ==> g IN v1)`
  (CONJUNCTS_THEN2 (LABEL_TAC "v1a") (LABEL_TAC "v1b")) THENL
   [EXPAND_TAC "v1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SIMP_TAC[CBDSL_MCBALL_ONE] THEN
    SIMP_TAC[RING_MUL; RING_SUB; RING_OF_NUM; RING_MATRIX_DET;
             RING_MATRIX_TRACE_IN_CARRIER] THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_OF_NUM; RING_MATRIX_DET;
                 RING_MATRIX_TRACE_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= e /\ &0 <= e'` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(t0:A^2^2) IN v1` ASSUME_TAC THENL
   [USE_THEN "v1b" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  (* the square root w(g) of disc(g)/disc(t0) on v1 *)
  SUBGOAL_THEN
   `?wf:A^2^2->A.
        (!g. g IN v1
             ==> wf g IN ring_carrier k /\
                 ring_mul k (ring_mul k (wf g) (wf g)) D0 =
                 ring_sub k
                  (ring_mul k (ring_matrix_trace k g) (ring_matrix_trace k g))
                  (ring_mul k (ring_of_num k 4) (ring_matrix_det k g)) /\
                 f(ring_sub k (wf g) (ring_1 k)) <= e') /\
        continuous_map (subtopology top v1,tr) (\g. wf g) /\
        wf t0 = ring_1 k /\
        (!a g. ring_automorphism k a /\
               (!x. x IN ring_carrier k ==> f(a x) = f x) /\
               ring_matrix_map a t0 = t0 /\ g IN v1 /\
               a(ring_matrix_trace k g) = ring_matrix_trace k g /\
               a(ring_matrix_det k g) = ring_matrix_det k g
               ==> a (wf g) = wf g)`
  (X_CHOOSE_THEN `wf:A^2^2->A`
    (CONJUNCTS_THEN2 (LABEL_TAC "w1") (CONJUNCTS_THEN2 (LABEL_TAC "wc")
      (CONJUNCTS_THEN2 (LABEL_TAC "w0") (LABEL_TAC "wa"))))) THENL
   [EXISTS_TAC
     `\g:A^2^2. (sq:A->A)
        (ring_mul k
          (ring_sub k
            (ring_mul k (ring_matrix_trace k g) (ring_matrix_trace k g))
            (ring_mul k (ring_of_num k 4) (ring_matrix_det k g))) iD)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
      cbdsl_inst "v1a" [`g:A^2^2`] THEN
      STRIP_TAC THEN
      ABBREV_TAC
       `dg:A = ring_sub k
                (ring_mul k (ring_matrix_trace k (g:A^2^2))
                            (ring_matrix_trace k g))
                (ring_mul k (ring_of_num k 4) (ring_matrix_det k g))` THEN
      SUBGOAL_THEN `(dg:A) IN ring_carrier k` ASSUME_TAC THENL
       [EXPAND_TAC "dg" THEN
        SIMP_TAC[RING_MUL; RING_SUB; RING_OF_NUM; RING_MATRIX_DET;
                 RING_MATRIX_TRACE_IN_CARRIER];
        ALL_TAC] THEN
      cbdsl_inst_gen "sq1" [`ring_mul k (dg:A) iD`]
       (ASM_SIMP_TAC[RING_MUL] THEN NO_TAC) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC lemma_q THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(\g:A^2^2. (sq:A->A)
          (ring_mul k
            (ring_sub k
              (ring_mul k (ring_matrix_trace k g) (ring_matrix_trace k g))
              (ring_mul k (ring_of_num k 4) (ring_matrix_det k g))) iD)) =
        sq o (\g. ring_mul k
                   (ring_sub k
                     (ring_mul k (ring_matrix_trace k g)
                                 (ring_matrix_trace k g))
                     (ring_mul k (ring_of_num k 4) (ring_matrix_det k g)))
                   iD)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC
       `subtopology tr
         {x:A | x IN ring_carrier k /\
                f(ring_sub k x (ring_1 k)) <= e}` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                    IN_INTER; IN_ELIM_THM] THEN
        X_GEN_TAC `g:A^2^2` THEN STRIP_TAC THEN
        cbdsl_inst "v1a" [`g:A^2^2`] THEN
        SIMP_TAC[RING_MUL; RING_SUB; RING_OF_NUM; RING_MATRIX_DET;
                 RING_MATRIX_TRACE_IN_CARRIER] THEN
        ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_OF_NUM; RING_MATRIX_DET;
                     RING_MATRIX_TRACE_IN_CARRIER]];
      USE_THEN "sq2" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[RING_SUB_REFL; RING_1; ABSOLUTE_VALUE_0; RING_MUL_LID];
      MAP_EVERY X_GEN_TAC [`a:A->A`; `g:A^2^2`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ring_homomorphism (k,k) (a:A->A)` ASSUME_TAC THENL
       [REWRITE_TAC[GSYM ring_endomorphism] THEN
        MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      cbdsl_inst "v1a" [`g:A^2^2`] THEN
      STRIP_TAC THEN
      ABBREV_TAC
       `dg:A = ring_sub k
                (ring_mul k (ring_matrix_trace k (g:A^2^2))
                            (ring_matrix_trace k g))
                (ring_mul k (ring_of_num k 4) (ring_matrix_det k g))` THEN
      SUBGOAL_THEN `(dg:A) IN ring_carrier k /\ (a:A->A) dg = dg`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "dg" THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                       MATCH_MP RING_HOMOMORPHISM_MUL th;
                       MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                       RING_MUL; RING_SUB; RING_OF_NUM; RING_MATRIX_DET;
                       RING_MATRIX_TRACE_IN_CARRIER]);
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(a:A->A) (ring_add k p11 p22) = ring_add k p11 p22 /\
        a (ring_sub k (ring_mul k p11 p22) (ring_mul k p12 p21)) =
        ring_sub k (ring_mul k p11 p22) (ring_mul k p12 p21)`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `a:A->A`; `t0:A^2^2`]
          RING_MATRIX_TRACE_MAP) THEN
        MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `a:A->A`; `t0:A^2^2`]
          RING_MATRIX_DET_MAP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
          REWRITE_TAC[SYM th1; SYM th2]));
        ALL_TAC] THEN
      SUBGOAL_THEN
       `ring_add k p11 p22:A IN ring_carrier k /\
        ring_mul k (ring_add k p11 p22) (ring_add k p11 p22):A IN
        ring_carrier k /\
        ring_sub k (ring_mul k p11 p22) (ring_mul k p12 p21):A IN
        ring_carrier k /\
        ring_mul k (ring_of_num k 4)
          (ring_sub k (ring_mul k p11 p22) (ring_mul k p12 p21)):A IN
        ring_carrier k`
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THEN RING_CARRIER_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->A) D0 = D0` ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
          is_eq(concl th) && rand(concl th) = `D0:A`)) THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                       MATCH_MP RING_HOMOMORPHISM_MUL th;
                       MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
                       RING_OF_NUM]);
        ALL_TAC] THEN
      SUBGOAL_THEN `(a:A->A) iD = iD` ASSUME_TAC THENL
       [EXPAND_TAC "iD" THEN
        MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `a:A->A`]
          RING_HOMOMORPHISM_INV) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `D0:A`) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      cbdsl_inst_gen "sq1" [`ring_mul k (dg:A) iD`]
       (ASM_SIMP_TAC[RING_MUL] THEN NO_TAC) THEN
      ABBREV_TAC `w:A = sq(ring_mul k (dg:A) iD)` THEN STRIP_TAC THEN
      CONV_TAC SYM_CONV THEN EXPAND_TAC "w" THEN
      USE_THEN "sq2" MATCH_MP_TAC THEN
      SUBGOAL_THEN `(a:A->A) w IN ring_carrier k` ASSUME_TAC THENL
       [UNDISCH_TAC `ring_homomorphism (k,k) (a:A->A)` THEN
        REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SIMP_TAC[RING_MUL] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `ring_sub k ((a:A->A) w) (ring_1 k) = a(ring_sub k w (ring_1 k))`
        SUBST1_TAC THENL
         [FIRST_ASSUM(fun th ->
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB th;
                         MATCH_MP RING_HOMOMORPHISM_1 th; RING_1]);
          ASM_SIMP_TAC[RING_SUB; RING_1]];
        SUBGOAL_THEN `(a:A->A) (ring_mul k dg iD) = ring_mul k dg iD`
        ASSUME_TAC THENL
         [FIRST_ASSUM(fun th ->
            ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]);
          ALL_TAC] THEN
        FIRST_ASSUM(fun th ->
          MP_TAC(SPECL [`w:A`; `w:A`] (MATCH_MP RING_HOMOMORPHISM_MUL th)))
              THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  (* the element t(g) of the algebra of t0 and the intertwiner m(g) *)
  SUBGOAL_THEN
   `?tf:A^2^2->A^2^2.
        !g. tf g =
            ring_mat2
             (ring_add k
               (ring_mul k h
                 (ring_sub k (ring_matrix_trace k g)
                   (ring_mul k (wf g) (ring_add k p11 p22))))
               (ring_mul k (wf g) p11))
             (ring_mul k (wf g) p12) (ring_mul k (wf g) p21)
             (ring_add k
               (ring_mul k h
                 (ring_sub k (ring_matrix_trace k g)
                   (ring_mul k (wf g) (ring_add k p11 p22))))
               (ring_mul k (wf g) p22))`
  (X_CHOOSE_THEN `tf:A^2^2->A^2^2` (LABEL_TAC "tf")) THENL
   [EXISTS_TAC
     `\g:A^2^2.
        ring_mat2
         (ring_add k
           (ring_mul k h
             (ring_sub k (ring_matrix_trace k g)
               (ring_mul k ((wf:A^2^2->A) g) (ring_add k p11 p22))))
           (ring_mul k (wf g) p11))
         (ring_mul k (wf g) p12) (ring_mul k (wf g) p21)
         (ring_add k
           (ring_mul k h
             (ring_sub k (ring_matrix_trace k g)
               (ring_mul k (wf g) (ring_add k p11 p22))))
           (ring_mul k (wf g) p22))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A^2^2.
       g IN v1
       ==> (tf:A^2^2->A^2^2) g IN group_carrier G /\
           ring_matrix k (tf g) /\
           ring_matrix_trace k (tf g) = ring_matrix_trace k g /\
           ring_matrix_det k (tf g) = ring_matrix_det k g /\
           (!x. ring_matrix k x /\
                ring_matrix_mul k x t0 = ring_matrix_mul k t0 x
                ==> ring_matrix_mul k x (tf g) = ring_matrix_mul k (tf g) x)`
  (LABEL_TAC "t1") THENL
   [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
    cbdsl_inst "v1a" [`g:A^2^2`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    cbdsl_inst "gl" [`g:A^2^2`] THEN
    STRIP_TAC THEN
    cbdsl_inst "w1" [`g:A^2^2`] THEN
    ABBREV_TAC `w:A = (wf:A^2^2->A) g` THEN STRIP_TAC THEN
    ABBREV_TAC
     `al:A = ring_mul k h
              (ring_sub k (ring_matrix_trace k (g:A^2^2))
                (ring_mul k w (ring_add k p11 p22)))` THEN
    SUBGOAL_THEN `(al:A) IN ring_carrier k` ASSUME_TAC THENL
     [EXPAND_TAC "al" THEN RING_CARRIER_TAC THEN
      REWRITE_TAC[RING_MATRIX_TRACE_IN_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `h:A`; `w:A`; `ring_matrix_trace k (g:A^2^2)`;
      `ring_matrix_det k (g:A^2^2)`; `al:A`; `D0:A`; `p11:A`; `p12:A`;
      `p21:A`; `p22:A`] CBDSL_TORUS_TRACE_DET) THEN
    ASM_REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(tf:A^2^2->A^2^2) g =
      ring_mat2 (ring_add k al (ring_mul k w p11)) (ring_mul k w p12)
                (ring_mul k w p21) (ring_add k al (ring_mul k w p22))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "G" THEN
    REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2; RING_MATRIX_MAT2] THEN
    ASM_SIMP_TAC[RING_MATRIX_TRACE_MAT2; RING_MATRIX_DET_MAT2; RING_ADD;
                 RING_MUL] THEN
    X_GEN_TAC `x:A^2^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:A^2^2`; `t0:A^2^2`; `al:A`; `w:A`]
      CBDSL_TORUS_COMMUTES) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
          ==> continuous_map (subtopology top v1,tr)
                (\g:A^2^2. ((tf:A^2^2->A^2^2) g)$i$j)`
  (LABEL_TAC "tc") THENL
   [SUBGOAL_THEN
     `continuous_map (subtopology top v1,tr)
        (\g:A^2^2. ring_matrix_trace k g)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "wc" (ASSUME_TAC o REWRITE_RULE[ETA_AX]) THEN
    ASM_REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT] THEN
    REPEAT CONJ_TAC THEN cbdroot_cont_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN `(tf:A^2^2->A^2^2) t0 = t0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [RING_MAT2_EXPAND] THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[lemma_t0; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a g. ring_automorphism k a /\
          (!x. x IN ring_carrier k ==> (f:A->real)(a x) = f x) /\
          ring_matrix_map a (t0:A^2^2) = t0 /\ g IN v1 /\
          a(ring_matrix_trace k g) = ring_matrix_trace k g /\
          a(ring_matrix_det k g) = ring_matrix_det k g
          ==> ring_matrix_map a ((tf:A^2^2->A^2^2) g) = tf g`
  (LABEL_TAC "ta") THENL
   [MAP_EVERY X_GEN_TAC [`a:A->A`; `g:A^2^2`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism (k,k) (a:A->A)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM ring_endomorphism] THEN
      MATCH_MP_TAC RING_AUTOMORPHISM_IMP_ENDOMORPHISM THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    cbdsl_inst "wa" [`a:A->A`; `g:A^2^2`] THEN DISCH_TAC THEN
    cbdsl_inst "w1" [`g:A^2^2`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN
     `(a:A->A) p11 = p11 /\ a p12 = p12 /\ a p21 = p21 /\ a p22 = p22`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `ring_matrix_map (a:A->A) (t0:A^2^2) = t0` THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MATRIX_MAP_MAT2_EXPAND]
          THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
      ASM_REWRITE_TAC[RING_MAT2_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:A->A) h = h` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `a:A->A`]
        RING_HOMOMORPHISM_INV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_of_num k 2:A`) THEN
      MP_TAC(ISPECL [`k:A ring`; `k:A ring`; `a:A->A`]
        RING_HOMOMORPHISM_RING_OF_NUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MAT2_EQ] THEN
    REPEAT CONJ_TAC THEN cbdsl_fixed_tac;
    ALL_TAC] THEN
  (* the intertwiner *)
  SUBGOAL_THEN
   `?mf:A^2^2->A^2^2.
        !g. mf g =
            ring_mat2
             (ring_sub k (ring_add k ((tf g:A^2^2)$1$1) (g$1$1))
                         (ring_add k (g$1$1) (g$2$2)))
             (ring_add k ((tf g)$1$2) (g$1$2))
             (ring_add k ((tf g)$2$1) (g$2$1))
             (ring_sub k (ring_add k ((tf g)$2$2) (g$2$2))
                         (ring_add k (g$1$1) (g$2$2)))`
  (X_CHOOSE_THEN `mf:A^2^2->A^2^2` (LABEL_TAC "mf")) THENL
   [EXISTS_TAC
     `\g:A^2^2.
        ring_mat2
         (ring_sub k (ring_add k (((tf:A^2^2->A^2^2) g)$1$1) (g$1$1))
                     (ring_add k (g$1$1) (g$2$2)))
         (ring_add k ((tf g)$1$2) (g$1$2))
         (ring_add k ((tf g)$2$1) (g$2$1))
         (ring_sub k (ring_add k ((tf g)$2$2) (g$2$2))
                     (ring_add k (g$1$1) (g$2$2)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "tf" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!g:A^2^2.
       g IN v1
       ==> ring_matrix k ((mf:A^2^2->A^2^2) g) /\
           ring_matrix_mul k (tf g) (mf g) = ring_matrix_mul k (mf g) g`
  (LABEL_TAC "m1") THENL
   [X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
    cbdsl_inst "v1a" [`g:A^2^2`] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    cbdsl_inst "gl" [`g:A^2^2`] THEN
    STRIP_TAC THEN
    cbdsl_inst "t1" [`g:A^2^2`] THEN
    DISCH_THEN(fun th ->
      let hs = CONJUNCTS th in
      ASSUME_TAC(el 1 hs) THEN MP_TAC(el 3 hs) THEN MP_TAC(el 2 hs)) THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o check (fun th ->
        concl th = `ring_matrix k ((tf:A^2^2->A^2^2) g)`)) THEN
    MP_TAC(ISPECL [`k:A ring`; `(tf:A^2^2->A^2^2) g`]
      RING_MATRIX_TRACE_DET_2) THEN
    MP_TAC(ISPECL [`k:A ring`; `g:A^2^2`] RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REPEAT DISCH_TAC THEN
    USE_THEN "mf" (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_MATRIX_MAT2] THEN REPEAT CONJ_TAC THEN
      RING_CARRIER_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [RING_MAT2_EXPAND] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
    MATCH_MP_TAC CBDSL_INTERTWINE_MAT2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top v1,tr)
      (\g:A^2^2. ring_matrix_det k ((mf:A^2^2->A^2^2) g)) /\
    (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
           ==> continuous_map (subtopology top v1,tr)
                 (\g:A^2^2. ((mf:A^2^2->A^2^2) g)$i$j))`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "mc")) THENL
   [SUBGOAL_THEN
     `!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> continuous_map (subtopology top v1,tr) (\g:A^2^2. g$i$j)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      USE_THEN "ent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "tc" MP_TAC THEN
    REWRITE_TAC[FORALL_1_2_2] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    TRY(cbdroot_cont_tac THEN NO_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\g:A^2^2.
        ring_sub k
         (ring_mul k
           (ring_sub k (ring_add k (((tf:A^2^2->A^2^2) g)$1$1) (g$1$1))
                       (ring_add k (g$1$1) (g$2$2)))
           (ring_sub k (ring_add k ((tf g)$2$2) (g$2$2))
                       (ring_add k (g$1$1) (g$2$2))))
         (ring_mul k (ring_add k ((tf g)$1$2) (g$1$2))
                     (ring_add k ((tf g)$2$1) (g$2$1)))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:A^2^2` THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN STRIP_TAC THEN
      cbdsl_inst "m1" [`g:A^2^2`] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      USE_THEN "mf" (fun th -> REWRITE_TAC[th]) THEN
      SIMP_TAC[RING_MATRIX_TRACE_DET_2; RING_MAT2_COMPONENT];
      cbdroot_cont_tac];
    ALL_TAC] THEN
  (* m(t0) = 2 t0 - trace t0 is invertible and commutes with t0 *)
  MP_TAC(ISPECL [`k:A ring`; `t0:A^2^2`] CBDSL_DELTA_MAT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(mf:A^2^2->A^2^2) t0 =
    ring_mat2 (ring_sub k (ring_add k p11 p11) (ring_add k p11 p22))
              (ring_add k p12 p12) (ring_add k p21 p21)
              (ring_sub k (ring_add k p22 p22) (ring_add k p11 p22))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix k ((mf:A^2^2->A^2^2) t0) /\
    ring_matrix_det k (mf t0) = ring_neg k D0 /\
    mf t0 IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[RING_MATRIX_MAT2] THEN
      ASM_SIMP_TAC[RING_ADD; RING_SUB];
      ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_ADD; RING_SUB];
      STRIP_TAC THEN EXPAND_TAC "G" THEN
      REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_NEG; RING_NEG_EQ_0]];
    ALL_TAC] THEN
  REMOVE_THEN "mf" (K ALL_TAC) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `(mf:A^2^2->A^2^2) t0`)) THEN
  SUBGOAL_THEN `group_inv G ((mf:A^2^2->A^2^2) t0) IN group_carrier G`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  (* the neighbourhood v and the maps *)
  ABBREV_TAC
   `v = {g:A^2^2 | g IN topspace(subtopology top v1) /\
                   ring_matrix_det k ((mf:A^2^2->A^2^2) g) IN
                   ring_carrier k DELETE ring_0 k}` THEN
  SUBGOAL_THEN `open_in top (v:A^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `v1:A^2^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `tr:A topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_HAUSDORFF_DELETE THEN CONJ_TAC THENL
     [EXPAND_TAC "tr" THEN REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rand(concl th) = `ring_carrier (k:A ring)`)) THEN
      REWRITE_TAC[OPEN_IN_TOPSPACE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:A^2^2.
       g IN v <=>
       g IN v1 /\ ~(ring_matrix_det k ((mf:A^2^2->A^2^2) g) = ring_0 k)`
  (fun th ->
    LABEL_TAC "vv1" (GEN `g:A^2^2` (fst(EQ_IMP_RULE(SPEC `g:A^2^2` th)))) THEN
    LABEL_TAC "vv2" (GEN `g:A^2^2` (snd(EQ_IMP_RULE(SPEC `g:A^2^2` th)))))
  THENL
   [GEN_TAC THEN EXPAND_TAC "v" THEN
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_DELETE;
                RING_MATRIX_DET] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "v1a" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A^2^2->bool) SUBSET v1` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN GEN_TAC THEN
    DISCH_THEN(fun th -> USE_THEN "vv1" (MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the points of v *)
  SUBGOAL_THEN
   `!g:A^2^2.
       g IN v
       ==> g IN v1 /\ g IN group_carrier G /\
           (mf:A^2^2->A^2^2) g IN group_carrier G /\
           (tf:A^2^2->A^2^2) g IN group_carrier G /\
           group_mul G (tf g) (mf g) = group_mul G (mf g) g /\
           group_mul G (mf t0) (tf g) = group_mul G (tf g) (mf t0) /\
           gl2_regular_semisimple k (tf g) /\
           (!x. ring_matrix k x /\
                ring_matrix_mul k x t0 = ring_matrix_mul k t0 x
                ==> ring_matrix_mul k x (tf g) = ring_matrix_mul k (tf g) x)`
  (LABEL_TAC "q") THENL
   [X_GEN_TAC `g:A^2^2` THEN
    DISCH_THEN(fun th ->
      USE_THEN "vv1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    USE_THEN "v1a" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "t1" (fun th -> FIRST_ASSUM(fun a ->
      let hs = CONJUNCTS(MATCH_MP th a) in
      MAP_EVERY ASSUME_TAC [el 0 hs; el 1 hs; el 2 hs; el 3 hs] THEN
      LABEL_TAC "cx" (el 4 hs))) THEN
    USE_THEN "m1" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    USE_THEN "w1" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    SUBGOAL_THEN `(mf:A^2^2->A^2^2) g IN group_carrier G` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G = ring_matrix_mul k:A^2^2->A^2^2->A^2^2`
    ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[CBDSL_GL_OPS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul k ((mf:A^2^2->A^2^2) t0) ((tf:A^2^2->A^2^2) g) =
      ring_matrix_mul k (tf g) (mf t0)`
    ASSUME_TAC THENL
     [USE_THEN "cx" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `gl2_regular_semisimple k ((tf:A^2^2->A^2^2) g)`
    ASSUME_TAC THENL
     [REWRITE_TAC[CBDSL_REGULAR] THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) =
        `ring_mul k (ring_mul k ((wf:A^2^2->A) g) (wf g)) D0`)) THEN
      MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RING_UNIT_MUL THEN
      MATCH_MP_TAC(TAUT `a ==> a /\ a`) THEN
      ASM_SIMP_TAC[FIELD_UNIT] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC
       `(f:A->real) (ring_sub k (ring_0 k) (ring_1 k)) <= e'` THEN
      ASM_SIMP_TAC[RING_SUB_LZERO; RING_1; ABSOLUTE_VALUE_NEG;
                   ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* continuity of the maps *)
  SUBGOAL_THEN
   `continuous_map (subtopology top v,top) (mf:A^2^2->A^2^2) /\
    continuous_map (subtopology top v,top) (tf:A^2^2->A^2^2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `f:A->real`; `subtopology top (v:A^2^2->bool)`;
        `mf:A^2^2->A^2^2`] CBDROOT_CONTINUOUS_INTO_GL_FIELD);
      MP_TAC(ISPECL
       [`k:A ring`; `f:A->real`; `subtopology top (v:A^2^2->bool)`;
        `tf:A^2^2->A^2^2`] CBDROOT_CONTINUOUS_INTO_GL_FIELD)] THEN
    ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; DIMINDEX_2] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    (CONJ_TAC THENL
      [X_GEN_TAC `g:A^2^2` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
       DISCH_THEN(fun th -> USE_THEN "q" (MP_TAC o C MATCH_MP th)) THEN
       SIMP_TAC[];
       REPEAT STRIP_TAC THEN
       MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
       EXISTS_TAC `v1:A^2^2->bool` THEN ASM_REWRITE_TAC[]]) THENL
     [USE_THEN "mc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "tc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`v:A^2^2->bool`;
    `\g:A^2^2. group_mul G (group_inv G ((mf:A^2^2->A^2^2) t0)) (mf g)`;
    `tf:A^2^2->A^2^2`] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "vv2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[RING_NEG_EQ_0];
    ALL_TAC] THEN
  CONJ_TAC THENL [cbdsl_gcont_tac; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL_LINV]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `g:A^2^2` THEN
    DISCH_THEN(fun th ->
      USE_THEN "q" (fun q ->
        let hs = CONJUNCTS(MATCH_MP q th) in
        MAP_EVERY ASSUME_TAC [el 1 hs; el 2 hs; el 3 hs; el 6 hs] THEN
        LABEL_TAC "h1" (el 4 hs) THEN LABEL_TAC "h2" (el 5 hs) THEN
        LABEL_TAC "cx" (el 7 hs))) THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      cbdsl_mem_tac;
      FIRST_ASSUM ACCEPT_TAC;
      SUBGOAL_THEN
       `g:A^2^2 =
        group_mul G (group_inv G ((mf:A^2^2->A^2^2) g))
                    (group_mul G ((tf:A^2^2->A^2^2) g) (mf g))`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
      THENL
       [USE_THEN "h1" MP_TAC THEN
        cbdsl_atoms_tac
         [`(mf:A^2^2->A^2^2) g`,`m:A^2^2`; `(tf:A^2^2->A^2^2) g`,`t:A^2^2`]
             THEN
        FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC;
        USE_THEN "h2" MP_TAC THEN
        cbdsl_atoms_tac
         [`(mf:A^2^2->A^2^2) g`,`m:A^2^2`; `(tf:A^2^2->A^2^2) g`,`t:A^2^2`;
          `(mf:A^2^2->A^2^2) t0`,`m0:A^2^2`] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN GROUP_TAC];
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "cx" ACCEPT_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A->A`; `g:A^2^2`] THEN STRIP_TAC THEN
  USE_THEN "ta" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "vv1" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The statement S7.                                                         *)
(* ------------------------------------------------------------------------- *)

let GL2_REGULAR_CONJUGATION_CHART = prove
 (`!(rk:A ring) (fk:A->real) (c0:A^2^2) (t0:A^2^2).
   local_field_absolute_value rk fk /\ ring_char rk = 0 /\ c0 IN
       group_carrier(general_linear_group rk:(A^2^2)group) /\
       gl2_regular_semisimple rk (c0) /\
   t0 IN group_centralizer (general_linear_group rk:(A^2^2)group) {c0} /\
       gl2_regular_semisimple rk (t0)
   ==> ?v y t. open_in (general_linear_topology rk
       (mtopology(absolute_value_metric rk fk)):(A^2^2)topology) v /\ t0 IN v
       /\
               continuous_map (subtopology (general_linear_topology rk
                   (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                   v,(general_linear_topology rk
                   (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)) y
                   /\
               continuous_map (subtopology (general_linear_topology rk
                   (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
                   v,(general_linear_topology rk
                   (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)) t
                   /\
               y t0 = group_id (general_linear_group rk:(A^2^2)group) /\ t t0 =
                   t0 /\
               !g. g IN v
                   ==> y g IN group_carrier(general_linear_group
                       rk:(A^2^2)group) /\ t g IN group_centralizer
                       (general_linear_group rk:(A^2^2)group) {c0} /\
                       g = group_mul (general_linear_group rk:(A^2^2)group)
                           (group_inv (general_linear_group rk:(A^2^2)group) (y
                           g)) (group_mul (general_linear_group
                           rk:(A^2^2)group) (t g) (y g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group rk:(A^2^2)group`; `c0:A^2^2`;
                 `t0:A^2^2`] CBDOI_IN_GROUP_CENTRALIZER_SING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`; `t0:A^2^2`] CBDSL_CONJ_CHART) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:A^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:A^2^2` o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> t = `x:A^2^2`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING] THEN
    REWRITE_TAC[CBDSL_GL_OPS] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC
     `group_mul (general_linear_group rk) (t0:A^2^2) c0 =
      group_mul (general_linear_group rk) c0 t0` THEN
    UNDISCH_TAC `(c0:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP; CBDSL_GL_OPS];
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Regular elements of GL2: the centralizers of two commuting regular        *)
(* elements coincide; two elements of the centralizer of a regular c0 with   *)
(* the same trace and determinant whose coordinates B are near that of c0    *)
(* are equal.                                                                *)
(* ------------------------------------------------------------------------- *)

let CBDSL_CENTRALIZER_EQ_REGULAR = prove
 (`!r (c:A^2^2) (c':A^2^2).
        c IN group_carrier(general_linear_group r) /\
        gl2_regular_semisimple r c /\
        c' IN group_centralizer (general_linear_group r) {c} /\
        gl2_regular_semisimple r c'
        ==> group_centralizer (general_linear_group r) {c'} =
            group_centralizer (general_linear_group r) {c}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gl2_regular_semisimple] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group r:(A^2^2)group`; `c:A^2^2`;
                 `c':A^2^2`] CBDOI_IN_GROUP_CENTRALIZER_SING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:A^2^2) IN group_centralizer (general_linear_group r) {c} /\
    (c:A^2^2) IN group_centralizer (general_linear_group r) {c'} /\
    (c':A^2^2) IN group_centralizer (general_linear_group r) {c'}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `x:A^2^2` THEN EQ_TAC THEN
  DISCH_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `c':A^2^2`; `x:A^2^2`; `c:A^2^2`]
      GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:A^2^2) IN group_centralizer (general_linear_group r) {c'}` THEN
    ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING];
    MP_TAC(ISPECL [`r:A ring`; `c:A^2^2`; `x:A^2^2`; `c':A^2^2`]
      GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(x:A^2^2) IN group_centralizer (general_linear_group r) {c}` THEN
    ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING]]);;

let CBDSL_REGULAR_CONJ_UNIQUE = prove
 (`!(k:A ring) f (c0:A^2^2) (x:A^2^2) (y:A^2^2).
        local_field_absolute_value k f /\ ring_char k = 0 /\
        c0 IN group_carrier(general_linear_group k) /\
        gl2_regular_semisimple k c0 /\
        x IN group_centralizer (general_linear_group k) {c0} /\
        y IN group_centralizer (general_linear_group k) {c0} /\
        ring_matrix_trace k x = ring_matrix_trace k y /\
        ring_matrix_det k x = ring_matrix_det k y /\
        f(ring_sub k
           (ring_mul k
             (ring_add k
               (ring_mul k (ring_sub k (x$1$1) (x$2$2))
                           (ring_sub k (c0$1$1) (c0$2$2)))
               (ring_mul k (ring_of_num k 2)
                 (ring_add k (ring_mul k (x$1$2) (c0$2$1))
                             (ring_mul k (x$2$1) (c0$1$2)))))
             (ring_inv k
               (ring_sub k
                 (ring_mul k (ring_add k (c0$1$1) (c0$2$2))
                             (ring_add k (c0$1$1) (c0$2$2)))
                 (ring_mul k (ring_of_num k 4)
                   (ring_sub k (ring_mul k (c0$1$1) (c0$2$2))
                               (ring_mul k (c0$1$2) (c0$2$1)))))))
           (ring_1 k)) < f(ring_of_num k 2) /\
        f(ring_sub k
           (ring_mul k
             (ring_add k
               (ring_mul k (ring_sub k (y$1$1) (y$2$2))
                           (ring_sub k (c0$1$1) (c0$2$2)))
               (ring_mul k (ring_of_num k 2)
                 (ring_add k (ring_mul k (y$1$2) (c0$2$1))
                             (ring_mul k (y$2$1) (c0$1$2)))))
             (ring_inv k
               (ring_sub k
                 (ring_mul k (ring_add k (c0$1$1) (c0$2$2))
                             (ring_add k (c0$1$1) (c0$2$2)))
                 (ring_mul k (ring_of_num k 4)
                   (ring_sub k (ring_mul k (c0$1$1) (c0$2$2))
                               (ring_mul k (c0$1$2) (c0$2$1)))))))
           (ring_1 k)) < f(ring_of_num k 2)
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    MATCH_MP CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN
   `ring_matrix k (c0:A^2^2) /\ ring_unit k (ring_matrix_det k c0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`general_linear_group k:(A^2^2)group`; `c0:A^2^2`;
                 `x:A^2^2`] CBDOI_IN_GROUP_CENTRALIZER_SING) THEN
  MP_TAC(ISPECL [`general_linear_group k:(A^2^2)group`; `c0:A^2^2`;
                 `y:A^2^2`] CBDOI_IN_GROUP_CENTRALIZER_SING) THEN
  ASM_REWRITE_TAC[CBDSL_GL_OPS; IN_GENERAL_LINEAR_GROUP] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [CBDSL_REGULAR] o
    check (fun th -> concl th = `gl2_regular_semisimple k (c0:A^2^2)`)) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(STRIP_ASSUME_TAC o
     REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2] o check (fun th ->
       concl th = t)))
   [`ring_matrix k (c0:A^2^2)`; `ring_matrix k (x:A^2^2)`;
    `ring_matrix k (y:A^2^2)`] THEN
  MAP_EVERY (fun t ->
    cbdsl_asm_tac(ISPECL [`k:A ring`; t] RING_MATRIX_TRACE_DET_2) THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC))
   [`c0:A^2^2`; `x:A^2^2`; `y:A^2^2`] THEN
  MAP_EVERY (fun (v,t) -> ABBREV_TAC(mk_eq(v,t)))
   [`p11:A`,`(c0:A^2^2)$1$1`; `p12:A`,`(c0:A^2^2)$1$2`;
    `p21:A`,`(c0:A^2^2)$2$1`; `p22:A`,`(c0:A^2^2)$2$2`;
    `x11:A`,`(x:A^2^2)$1$1`; `x12:A`,`(x:A^2^2)$1$2`;
    `x21:A`,`(x:A^2^2)$2$1`; `x22:A`,`(x:A^2^2)$2$2`;
    `y11:A`,`(y:A^2^2)$1$1`; `y12:A`,`(y:A^2^2)$1$2`;
    `y21:A`,`(y:A^2^2)$2$1`; `y22:A`,`(y:A^2^2)$2$2`] THEN
  SUBGOAL_THEN `c0:A^2^2 = ring_mat2 p11 p12 p21 p22` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x:A^2^2 = ring_mat2 x11 x12 x21 x22` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `y:A^2^2 = ring_mat2 y11 y12 y21 y22` SUBST_ALL_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [RING_MAT2_EXPAND] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RING_MAT2_EQ] THEN
  ABBREV_TAC
   `D0:A = ring_sub k (ring_mul k (ring_add k p11 p22) (ring_add k p11 p22))
             (ring_mul k (ring_of_num k 4)
               (ring_sub k (ring_mul k p11 p22) (ring_mul k p12 p21)))` THEN
  ABBREV_TAC
   `bx:A = ring_add k (ring_mul k (ring_sub k x11 x22) (ring_sub k p11 p22))
             (ring_mul k (ring_of_num k 2)
               (ring_add k (ring_mul k x12 p21) (ring_mul k x21 p12)))` THEN
  ABBREV_TAC
   `by:A = ring_add k (ring_mul k (ring_sub k y11 y22) (ring_sub k p11 p22))
             (ring_mul k (ring_of_num k 2)
               (ring_add k (ring_mul k y12 p21) (ring_mul k y21 p12)))` THEN
  SUBGOAL_THEN
   `(D0:A) IN ring_carrier k /\ ~(D0 = ring_0 k) /\
    (bx:A) IN ring_carrier k /\ (by:A) IN ring_carrier k /\
    ring_inv k (D0:A) IN ring_carrier k /\
    ring_sub k p11 p22:A IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT
     `(a /\ c /\ d /\ f) /\ b /\ e ==> a /\ b /\ c /\ d /\ e /\ f`) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["D0"; "bx"; "by"] THEN
      REPEAT CONJ_TAC THEN RING_CARRIER_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ring_unit k (D0:A)` THEN ASM_SIMP_TAC[FIELD_UNIT];
      MATCH_MP_TAC RING_INV THEN
      MAP_EVERY EXPAND_TAC ["D0"] THEN RING_CARRIER_TAC];
    ALL_TAC] THEN
  cbdsl_asm_tac(ISPECL
   [`k:A ring`; `p11:A`; `p12:A`; `p21:A`; `p22:A`;
    `y11:A`; `y12:A`; `y21:A`; `y22:A`] CBDSL_COMMUTANT_MAT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  cbdsl_asm_tac(ISPECL
   [`k:A ring`; `p11:A`; `p12:A`; `p21:A`; `p22:A`;
    `x11:A`; `x12:A`; `x21:A`; `x22:A`] CBDSL_COMMUTANT_MAT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  cbdsl_asm_tac(ISPECL
   [`k:A ring`; `f:A->real`; `bx:A`; `by:A`; `ring_inv k (D0:A)`]
   CBDSL_NEAR_ONE_NEG) THEN
  DISCH_TAC THEN
  cbdsl_asm_tac(ISPECL [`k:A ring`; `by:A`; `bx:A`]
    CBDSL_SQUARE_EQ_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(ring_char (k:A ring) divides 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CBDSL_COMMUTANT_EQ_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `D0:A`; `bx:A`; `ring_sub k p11 p22:A`; `p12:A`; `p21:A`] THEN
  ASM_REWRITE_TAC[]);;

(* The centralizer of a regular element of GL2 is commutative.               *)

let CBDSL_COMMUTES_REGULAR = prove
 (`!r (d:A^2^2) x y.
        d IN group_carrier(general_linear_group r) /\
        gl2_regular_semisimple r d /\
        x IN group_carrier(general_linear_group r) /\
        group_mul (general_linear_group r) x d =
        group_mul (general_linear_group r) d x /\
        y IN group_carrier(general_linear_group r) /\
        group_mul (general_linear_group r) y d =
        group_mul (general_linear_group r) d y
        ==> group_mul (general_linear_group r) x y =
            group_mul (general_linear_group r) y x`,
  REWRITE_TAC[gl2_regular_semisimple] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GENERAL_LINEAR_GROUP_2_CENTRALIZER_ABELIAN THEN
  EXISTS_TAC `d:A^2^2` THEN ASM_SIMP_TAC[CBDOI_IN_GROUP_CENTRALIZER_SING]);;

(* ------------------------------------------------------------------------- *)
(* The regular setting: N(d0) = j(c0) with c0 regular in GL2(rk). The        *)
(* twisted centralizer of d0 is the image of the centralizer of c0.          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_REGULAR_SETUP = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (d0:B^2^2) (c0:A^2^2).
        local_cyclic_pair (rk,fk) (rl,fl) j s n /\
        d0 IN group_carrier(general_linear_group rl) /\
        c0 IN group_carrier(general_linear_group rk) /\
        gl2_regular_semisimple rk c0 /\
        sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d0 =
        ring_matrix_map j c0
        ==> (ring_matrix_map j c0:B^2^2) IN
            group_carrier(general_linear_group rl) /\
            ring_matrix_map s (ring_matrix_map j c0:B^2^2) =
            ring_matrix_map j c0 /\
            gl2_regular_semisimple rl (ring_matrix_map j c0:B^2^2) /\
            group_mul (general_linear_group rl) d0 (ring_matrix_map j c0) =
            group_mul (general_linear_group rl) (ring_matrix_map j c0) d0 /\
            (!x:B^2^2.
                x IN group_carrier(general_linear_group rl) /\
                group_mul (general_linear_group rl) x (ring_matrix_map j c0) =
                group_mul (general_linear_group rl) (ring_matrix_map j c0) x
                ==> group_mul (general_linear_group rl)
                      (ring_matrix_map s x) (ring_matrix_map j c0) =
                    group_mul (general_linear_group rl)
                      (ring_matrix_map j c0) (ring_matrix_map s x)) /\
            twisted_centralizer (general_linear_group rl)
              (ring_matrix_map s) d0 =
            IMAGE (ring_matrix_map j)
                  (group_centralizer (general_linear_group rk) {c0}) /\
            (!u. u IN group_centralizer (general_linear_group rk) {c0}
                 ==> sigma_norm_pow (general_linear_group rl)
                       (ring_matrix_map s) n
                       (group_mul (general_linear_group rl)
                         (ring_matrix_map j u) d0) =
                     ring_matrix_map j
                      (group_mul (general_linear_group rk)
                        (group_pow (general_linear_group rk) u n) c0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
  W(fun g -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["sc"; "si"; "sv"; "sm"]
         (CONJUNCTS(MATCH_MP CBDSL_HOM (cbdsl_pair_el 12 g))))) THEN
  W(fun g -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["jc"; "ji"; "jv"; "jm"]
         (CONJUNCTS(MATCH_MP CBDSL_HOM (cbdsl_pair_el 14 g))))) THEN
  SUBGOAL_THEN `ring_matrix rk (c0:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c0:A^2^2) IN group_carrier(general_linear_group rk)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `gl2_regular_semisimple rl (ring_matrix_map (j:A->B) (c0:A^2^2):B^2^2)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDSL_REGULAR] o
      check (fun th -> concl th = `gl2_regular_semisimple rk (c0:A^2^2)`)) THEN
    REWRITE_TAC[CBDSL_REGULAR] THEN
    W(fun g ->
      let th = cbdsl_pair_el 7 g in
      DISCH_THEN(MP_TAC o MATCH_MP (MATCH_MP
        (ONCE_REWRITE_RULE[IMP_CONJ] RING_UNIT_HOMOMORPHIC_IMAGE) th)) THEN
      ASM_SIMP_TAC[MATCH_MP
             (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_TRACE_MAP) th;
             MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_DET_MAP) th;
             MATCH_MP RING_HOMOMORPHISM_SUB th;
             MATCH_MP RING_HOMOMORPHISM_MUL th;
             MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th;
             RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
             RING_MATRIX_TRACE_IN_CARRIER]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_map (j:A->B) (c0:A^2^2):B^2^2 IN
    group_carrier(general_linear_group rl)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g0:B^2^2 = ring_matrix_map (j:A->B) (c0:A^2^2)` THEN
  SUBGOAL_THEN `ring_matrix_map (s:B->B) (g0:B^2^2) = g0` ASSUME_TAC THENL
   [W(fun g -> cbdsl_asm_tac(SPEC `g0:B^2^2` (cbdsl_pair_el 15 g))) THEN
    DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `c0:A^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* d0 commutes with g0 *)
  SUBGOAL_THEN
   `group_mul (general_linear_group rl) (d0:B^2^2) g0 =
    group_mul (general_linear_group rl) g0 d0`
  ASSUME_TAC THENL
   [W(fun g -> cbdsl_asm_tac(SPEC `d0:B^2^2` (cbdsl_pair_el 26 g))) THEN
    ASM_REWRITE_TAC[] THEN cbdsl_group_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A^2^2.
        u IN group_centralizer (general_linear_group rk) {c0} <=>
        u IN group_carrier(general_linear_group rk) /\
        group_mul (general_linear_group rk) u c0 =
        group_mul (general_linear_group rk) c0 u`
  (LABEL_TAC "cenk") THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDOI_IN_GROUP_CENTRALIZER_SING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the image of the centralizer of c0 lies in the twisted centralizer *)
  SUBGOAL_THEN
   `!u:A^2^2.
        u IN group_carrier(general_linear_group rk) /\
        group_mul (general_linear_group rk) u c0 =
        group_mul (general_linear_group rk) c0 u
        ==> ring_matrix_map (j:A->B) u IN
            group_carrier(general_linear_group rl) /\
            ring_matrix_map (j:A->B) u IN
            twisted_centralizer (general_linear_group rl)
              (ring_matrix_map (s:B->B)) (d0:B^2^2)`
  (LABEL_TAC "im") THENL
   [X_GEN_TAC `u:A^2^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (j:A->B) (u:A^2^2) IN
      group_carrier(general_linear_group rl)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:B->B) (ring_matrix_map (j:A->B) (u:A^2^2)) =
      ring_matrix_map j u`
    ASSUME_TAC THENL
     [W(fun g -> cbdsl_asm_tac(SPEC `ring_matrix_map (j:A->B) (u:A^2^2)`
          (cbdsl_pair_el 15 g))) THEN
      DISCH_THEN SUBST1_TAC THEN
      EXISTS_TAC `u:A^2^2` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rl) (ring_matrix_map (j:A->B) u) g0 =
      group_mul (general_linear_group rl) g0 (ring_matrix_map j (u:A^2^2))`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o
        AP_TERM `ring_matrix_map (j:A->B):A^2^2->B^2^2` o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) =
          `group_mul (general_linear_group rk) (u:A^2^2) c0`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rl) (ring_matrix_map (j:A->B) u) d0 =
      group_mul (general_linear_group rl) d0 (ring_matrix_map j (u:A^2^2))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CBDSL_COMMUTES_REGULAR THEN EXISTS_TAC `g0:B^2^2` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`general_linear_group rl:(B^2^2)group`;
      `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `d0:B^2^2`;
      `ring_matrix_map (j:A->B) (u:A^2^2):B^2^2`]
     CBDSL_IN_TWISTED_CENTRALIZER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      rand(concl th) =
      `group_mul (general_linear_group rl) d0
         (ring_matrix_map (j:A->B) (u:A^2^2)):B^2^2`)) THEN
    UNDISCH_TAC
     `ring_matrix_map (j:A->B) (u:A^2^2) IN
      group_carrier(general_linear_group rl)` THEN
    SPEC_TAC(`ring_matrix_map (j:A->B) (u:A^2^2):B^2^2`,`t:B^2^2`) THEN
    GEN_TAC THEN DISCH_TAC THEN cbdsl_group_tac;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [(* the centralizer of g0 is stable under s *)
    X_GEN_TAC `x:B^2^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o
      AP_TERM `ring_matrix_map (s:B->B):B^2^2->B^2^2` o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) =
        `group_mul (general_linear_group rl) (x:B^2^2) g0`)) THEN
    ASM_SIMP_TAC[];
    (* the twisted centralizer *)
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `t:B^2^2` THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL
       [`general_linear_group rl:(B^2^2)group`;
        `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `d0:B^2^2`; `t:B^2^2`]
       CBDSL_TWISTED_CENTRALIZER_IMP) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `group_inv (general_linear_group rl) (t:B^2^2) IN
        group_carrier(general_linear_group rl) /\
        ring_matrix_map (s:B->B) (t:B^2^2) IN
        group_carrier(general_linear_group rl)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
      (* t commutes with g0 *)
      SUBGOAL_THEN
       `group_mul (general_linear_group rl) (t:B^2^2) g0 =
        group_mul (general_linear_group rl) g0 t`
      ASSUME_TAC THENL
       [W(fun g -> cbdsl_asm_tac(SPECL
          [`d0:B^2^2`; `group_inv (general_linear_group rl) (t:B^2^2)`]
          (cbdsl_pair_el 25 g))) THEN
        SUBGOAL_THEN
         `group_mul (general_linear_group rl)
            (group_inv (general_linear_group rl)
              (group_inv (general_linear_group rl) (t:B^2^2)))
            (group_mul (general_linear_group rl) d0
              (ring_matrix_map (s:B->B)
                (group_inv (general_linear_group rl) t))) = d0`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[] THEN cbdsl_group_tac; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN cbdsl_group_tac;
        ALL_TAC] THEN
      SUBGOAL_THEN
       `group_mul (general_linear_group rl) (t:B^2^2) d0 =
        group_mul (general_linear_group rl) d0 t`
      ASSUME_TAC THENL
       [MATCH_MP_TAC CBDSL_COMMUTES_REGULAR THEN EXISTS_TAC `g0:B^2^2` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_matrix_map (s:B->B) (t:B^2^2) = t` ASSUME_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) = `ring_matrix_map (s:B->B) (t:B^2^2)`)) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) =
          `group_mul (general_linear_group rl) (t:B^2^2) d0`)) THEN
        cbdsl_group_tac;
        ALL_TAC] THEN
      W(fun g -> cbdsl_asm_tac(SPEC `t:B^2^2` (cbdsl_pair_el 15 g))) THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A^2^2` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      W(fun g -> MATCH_MP_TAC(CONJUNCT2
         (REWRITE_RULE[group_monomorphism] (cbdsl_pair_el 13 g)))) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      DISCH_THEN(X_CHOOSE_THEN `u:A^2^2` STRIP_ASSUME_TAC) THEN
      cbdsl_inst "im" [`u:A^2^2`] THEN ASM_SIMP_TAC[]];
    (* the norm of j(u) d0 *)
    X_GEN_TAC `u:A^2^2` THEN STRIP_TAC THEN
    cbdsl_inst "im" [`u:A^2^2`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group rl:(B^2^2)group`;
      `ring_matrix_map (s:B->B):B^2^2->B^2^2`; `n:num`; `d0:B^2^2`;
      `ring_matrix_map (j:A->B) (u:A^2^2):B^2^2`]
     CBDSL_SIGMA_NORM_POW_CENTRALIZER_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group rk:(A^2^2)group`;
      `general_linear_group rl:(B^2^2)group`;
      `ring_matrix_map (j:A->B):A^2^2->B^2^2`] GROUP_HOMOMORPHISM_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; GROUP_POW])]);;

(* ------------------------------------------------------------------------- *)
(* Separation near a point with regular norm (S6 of the design study).       *)
(* ------------------------------------------------------------------------- *)

let REGULAR_SLICE_SEPARATION = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
     (d0:B^2^2) (c0:A^2^2) (r:real).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\ d0 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ c0 IN
       group_carrier(general_linear_group rk:(A^2^2)group) /\
       gl2_regular_semisimple rk (c0) /\
   sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d0) = (ring_matrix_map j:A^2^2->B^2^2) c0 /\ &0 < r
       /\ r < fl(ring_of_num rl n) pow 2 /\ (?c. c IN ring_carrier rl /\ fl c =
       r)
   ==> twisted_centralizer (general_linear_group rl:(B^2^2)group)
       (ring_matrix_map s:B^2^2->B^2^2) (d0) = IMAGE (ring_matrix_map
       j:A^2^2->B^2^2) (group_centralizer (general_linear_group
       rk:(A^2^2)group) {c0}) /\
       (!u. u IN group_centralizer (general_linear_group rk:(A^2^2)group) {c0}
            ==> sigma_norm_pow (general_linear_group rl:(B^2^2)group)
                (ring_matrix_map s:B^2^2->B^2^2) n (group_mul
                (general_linear_group rl:(B^2^2)group) ((ring_matrix_map
                j:A^2^2->B^2^2) u) d0) =
                (ring_matrix_map j:A^2^2->B^2^2) (group_mul
                    (general_linear_group rk:(A^2^2)group) (group_pow
                    (general_linear_group rk:(A^2^2)group) u n) c0)) /\
       ?wt. open_in (subtopology (general_linear_topology rk
           (mtopology(absolute_value_metric rk fk)):(A^2^2)topology)
           (group_centralizer (general_linear_group rk:(A^2^2)group) {c0})) wt
           /\ group_id (general_linear_group rk:(A^2^2)group) IN wt /\
            (!u. u IN wt
                 ==> (ring_matrix_map j:A^2^2->B^2^2) u IN gl2_unipotent_tube
                     (rl,fl) (r) /\
                     gl2_regular_semisimple rk (group_mul (general_linear_group
                         rk:(A^2^2)group) (group_pow (general_linear_group
                         rk:(A^2^2)group) u n) c0) /\
                     group_centralizer (general_linear_group rk:(A^2^2)group)
                         {group_mul (general_linear_group rk:(A^2^2)group)
                         (group_pow (general_linear_group rk:(A^2^2)group) u n)
                         c0} = group_centralizer (general_linear_group
                         rk:(A^2^2)group) {c0} /\
                     twisted_centralizer (general_linear_group rl:(B^2^2)group)
                         (ring_matrix_map s:B^2^2->B^2^2) (group_mul
                         (general_linear_group rl:(B^2^2)group)
                         ((ring_matrix_map j:A^2^2->B^2^2) u) d0) = IMAGE
                         (ring_matrix_map j:A^2^2->B^2^2) (group_centralizer
                         (general_linear_group rk:(A^2^2)group) {c0})) /\
            (!u u' y. u IN wt /\ u' IN wt /\ y IN
                group_carrier(general_linear_group rl:(B^2^2)group) /\
                      (ring_matrix_map j:A^2^2->B^2^2) (group_mul
                          (general_linear_group rk:(A^2^2)group) (group_pow
                          (general_linear_group rk:(A^2^2)group) u' n) c0) =
                      group_mul (general_linear_group rl:(B^2^2)group)
                          (group_inv (general_linear_group rl:(B^2^2)group)
                          (y)) (group_mul (general_linear_group
                          rl:(B^2^2)group) ((ring_matrix_map j:A^2^2->B^2^2)
                          (group_mul (general_linear_group rk:(A^2^2)group)
                          (group_pow (general_linear_group rk:(A^2^2)group) u
                          n) c0)) (y))
                      ==> u' = u) /\
            (!u u' x x'. u IN wt /\ u' IN wt /\ x IN
                group_carrier(general_linear_group rl:(B^2^2)group) /\ x' IN
                group_carrier(general_linear_group rl:(B^2^2)group) /\
                         group_mul (general_linear_group rl:(B^2^2)group)
                             (group_inv (general_linear_group rl:(B^2^2)group)
                             (x)) (group_mul (general_linear_group
                             rl:(B^2^2)group) (group_mul (general_linear_group
                             rl:(B^2^2)group) ((ring_matrix_map j:A^2^2->B^2^2)
                             u) d0) ((ring_matrix_map s:B^2^2->B^2^2) (x))) =
                         group_mul (general_linear_group rl:(B^2^2)group)
                             (group_inv (general_linear_group rl:(B^2^2)group)
                             (x')) (group_mul (general_linear_group
                             rl:(B^2^2)group) (group_mul (general_linear_group
                             rl:(B^2^2)group) ((ring_matrix_map j:A^2^2->B^2^2)
                             u') d0) ((ring_matrix_map s:B^2^2->B^2^2) (x')))
                         ==> u' = u /\
                             ?t. t IN group_centralizer (general_linear_group
                                 rk:(A^2^2)group) {c0} /\
                                 group_mul (general_linear_group
                                     rl:(B^2^2)group) x' (group_inv
                                     (general_linear_group rl:(B^2^2)group) x)
                                     = (ring_matrix_map j:A^2^2->B^2^2) t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `d0:B^2^2`; `c0:A^2^2`] CBDSL_REGULAR_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    CONJ_TAC THENL [ACCEPT_TAC(el 5 hs); ALL_TAC] THEN
    CONJ_TAC THENL [ACCEPT_TAC(el 6 hs); ALL_TAC] THEN
    MAP_EVERY ASSUME_TAC [el 0 hs; el 1 hs; el 2 hs; el 3 hs] THEN
    LABEL_TAC "nu" (el 6 hs)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
  W(fun g -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["jc"; "ji"; "jv"; "jm"]
         (CONJUNCTS(MATCH_MP CBDSL_HOM (cbdsl_pair_el 14 g))))) THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`]
    TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_ring]) THEN
  SUBGOAL_THEN
   `continuous_map
     (general_linear_topology rk (mtopology(absolute_value_metric rk fk)),
      general_linear_topology rl (mtopology(absolute_value_metric rl fl)))
     (ring_matrix_map (j:A->B):A^2^2->B^2^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EMBEDDING_IMP_CONTINUOUS_MAP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `r:real`]
    GL2_UNIPOTENT_TUBE_CLOPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!u:A^2^2.
        u IN group_centralizer (general_linear_group rk) {c0} <=>
        u IN group_carrier(general_linear_group rk) /\
        group_mul (general_linear_group rk) u c0 =
        group_mul (general_linear_group rk) c0 u`
  (LABEL_TAC "cenk") THENL
   [GEN_TAC THEN MATCH_MP_TAC CBDOI_IN_GROUP_CENTRALIZER_SING THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ring_of_num rk 2:A = ring_0 rk)` ASSUME_TAC THENL
   [UNDISCH_TAC `ring_char (rk:A ring) = 0` THEN
    REWRITE_TAC[RING_CHAR_EQ_0] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (fk:A->real) (ring_of_num rk 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTE_VALUE_POS_LT THEN EXISTS_TAC `rk:A ring` THEN
    ASM_REWRITE_TAC[RING_OF_NUM];
    ALL_TAC] THEN
  (* equal trace and determinant of the images under j *)
  SUBGOAL_THEN
   `!(x:A^2^2) (x':A^2^2).
       x IN group_carrier(general_linear_group rk) /\
       x' IN group_carrier(general_linear_group rk) /\
       ring_matrix_trace rl (ring_matrix_map (j:A->B) x':B^2^2) =
       ring_matrix_trace rl (ring_matrix_map j x:B^2^2) /\
       ring_matrix_det rl (ring_matrix_map (j:A->B) x':B^2^2) =
       ring_matrix_det rl (ring_matrix_map j x:B^2^2)
       ==> ring_matrix_trace rk x' = ring_matrix_trace rk x /\
           ring_matrix_det rk x' = ring_matrix_det rk x`
  (LABEL_TAC "jtd") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC)) THEN
    W(fun g ->
      let th = cbdsl_pair_el 7 g in
      ASM_SIMP_TAC[MATCH_MP
             (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_TRACE_MAP) th;
             MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RING_MATRIX_DET_MAP) th])
                 THEN
    STRIP_TAC THEN
    W(fun g ->
      let inj = CONJUNCT2
       (REWRITE_RULE[ring_monomorphism] (cbdsl_pair_el 6 g)) in
      CONJ_TAC THEN MATCH_MP_TAC inj THEN
      ASM_REWRITE_TAC[RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER]);
    ALL_TAC] THEN
  ABBREV_TAC `G = general_linear_group rk:(A^2^2)group` THEN
  ABBREV_TAC
   `top = general_linear_topology rk
           (mtopology(absolute_value_metric rk fk)):(A^2^2)topology` THEN
  ABBREV_TAC `tr = mtopology(absolute_value_metric rk (fk:A->real))` THEN
  ABBREV_TAC `jm = ring_matrix_map (j:A->B):A^2^2->B^2^2` THEN
  (* u |-> u^n c0 and the entries, trace, determinant of the result *)
  SUBGOAL_THEN
   `continuous_map (top,top)
      (\u:A^2^2. group_mul G (group_pow G u n) c0)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `continuous_map (top,top) (\u:A^2^2. group_pow G u n)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CBDROOT_CONTINUOUS_MAP_GROUP_POW THEN ASM_REWRITE_TAC[];
      cbdsl_gcont_tac];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rk:A ring`; `fk:A->real`; `top:(A^2^2)topology`;
    `\u:A^2^2. group_mul G (group_pow G u n) (c0:A^2^2)`]
   (INST_TYPE [`:A^2^2`,`:B`] CBDSL_CONTINUOUS_ENTRY)) THEN
  ASM_REWRITE_TAC[FORALL_1_2_2] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rk:A ring`; `fk:A->real`] CBDROOT_CONTINUOUS_GL2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `continuous_map (top,tr)
      (\u:A^2^2. ring_matrix_trace rk (group_mul G (group_pow G u n) c0)) /\
    continuous_map (top,tr)
      (\u:A^2^2. ring_matrix_det rk (group_mul G (group_pow G u n) c0))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\u:A^2^2. ring_matrix_trace rk
                     (group_mul G (group_pow G u n) c0)) =
        (\g. ring_matrix_trace rk g) o
        (\u. group_mul G (group_pow G u n) c0)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC];
      SUBGOAL_THEN
       `(\u:A^2^2. ring_matrix_det rk
                     (group_mul G (group_pow G u n) c0)) =
        (\g. ring_matrix_det rk g) o
        (\u. group_mul G (group_pow G u n) c0)`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:(A^2^2)topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the entries of c0 and the discriminant *)
  SUBGOAL_THEN `ring_matrix rk (c0:A^2^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(c0:A^2^2) IN group_carrier G` THEN
    EXPAND_TAC "G" THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CBDSL_REGULAR] o check (fun th ->
    concl th = `gl2_regular_semisimple rk (c0:A^2^2)`)) THEN
  ASM_SIMP_TAC[RING_MATRIX_TRACE_DET_2] THEN
  ABBREV_TAC `p11:A = (c0:A^2^2)$1$1` THEN
  ABBREV_TAC `p12:A = (c0:A^2^2)$1$2` THEN
  ABBREV_TAC `p21:A = (c0:A^2^2)$2$1` THEN
  ABBREV_TAC `p22:A = (c0:A^2^2)$2$2` THEN
  ABBREV_TAC
   `D0:A = ring_sub rk
            (ring_mul rk (ring_add rk p11 p22) (ring_add rk p11 p22))
            (ring_mul rk (ring_of_num rk 4)
              (ring_sub rk (ring_mul rk p11 p22) (ring_mul rk p12 p21)))` THEN
  DISCH_TAC THEN
  ABBREV_TAC `iD:A = ring_inv rk D0` THEN
  SUBGOAL_THEN
   `(D0:A) IN ring_carrier rk /\ ~(D0 = ring_0 rk) /\
    (iD:A) IN ring_carrier rk /\ ring_mul rk D0 iD = ring_1 rk`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ring_unit rk (D0:A)` THEN ASM_SIMP_TAC[FIELD_UNIT] THEN
    STRIP_TAC THEN EXPAND_TAC "iD" THEN
    ASM_SIMP_TAC[RING_INV; FIELD_MUL_RINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
    CBDROOT_LAMBDA) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:A^2^2. g IN group_carrier G
              ==> ring_matrix rk g /\ ring_unit rk (ring_matrix_det rk g) /\
                  g$1$1 IN ring_carrier rk /\ g$1$2 IN ring_carrier rk /\
                  g$2$1 IN ring_carrier rk /\ g$2$2 IN ring_carrier rk`
  (LABEL_TAC "gl") THENL
   [GEN_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
    SIMP_TAC[] THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the neighbourhood *)
  ABBREV_TAC
   `wt =
    ({u:A^2^2 | u IN topspace top /\
                (jm:A^2^2->B^2^2) u IN gl2_unipotent_tube (rl,fl) r} INTER
     {u:A^2^2 | u IN topspace top /\
                ring_sub rk
                 (ring_mul rk
                   (ring_matrix_trace rk (group_mul G (group_pow G u n) c0))
                   (ring_matrix_trace rk (group_mul G (group_pow G u n) c0)))
                 (ring_mul rk (ring_of_num rk 4)
                   (ring_matrix_det rk (group_mul G (group_pow G u n) c0)))
                IN ring_carrier rk DELETE ring_0 rk} INTER
     {u:A^2^2 | u IN topspace top /\
                ring_mul rk
                 (ring_add rk
                   (ring_mul rk
                     (ring_sub rk
                       ((group_mul G (group_pow G u n) c0)$1$1)
                       ((group_mul G (group_pow G u n) c0)$2$2))
                     (ring_sub rk p11 p22))
                   (ring_mul rk (ring_of_num rk 2)
                     (ring_add rk
                       (ring_mul rk
                         ((group_mul G (group_pow G u n) c0)$1$2) p21)
                       (ring_mul rk
                         ((group_mul G (group_pow G u n) c0)$2$1) p12))))
                 iD IN
                mball (absolute_value_metric rk fk)
                      (ring_1 rk,fk(ring_of_num rk 2))}) INTER
    group_centralizer G {c0:A^2^2}` THEN
  SUBGOAL_THEN
   `open_in (subtopology top (group_centralizer G {c0:A^2^2}))
            (wt:A^2^2->bool)`
  ASSUME_TAC THENL
   [EXPAND_TAC "wt" THEN REWRITE_TAC[OPEN_IN_SUBTOPOLOGY] THEN
    EXISTS_TAC
     `{u:A^2^2 | u IN topspace top /\
                 (jm:A^2^2->B^2^2) u IN gl2_unipotent_tube (rl,fl) r} INTER
      {u:A^2^2 | u IN topspace top /\
                 ring_sub rk
                  (ring_mul rk
                    (ring_matrix_trace rk (group_mul G (group_pow G u n) c0))
                    (ring_matrix_trace rk (group_mul G (group_pow G u n) c0)))
                  (ring_mul rk (ring_of_num rk 4)
                    (ring_matrix_det rk (group_mul G (group_pow G u n) c0)))
                 IN ring_carrier rk DELETE ring_0 rk} INTER
      {u:A^2^2 | u IN topspace top /\
                 ring_mul rk
                  (ring_add rk
                    (ring_mul rk
                      (ring_sub rk
                        ((group_mul G (group_pow G u n) c0)$1$1)
                        ((group_mul G (group_pow G u n) c0)$2$2))
                      (ring_sub rk p11 p22))
                    (ring_mul rk (ring_of_num rk 2)
                      (ring_add rk
                        (ring_mul rk
                          ((group_mul G (group_pow G u n) c0)$1$2) p21)
                        (ring_mul rk
                          ((group_mul G (group_pow G u n) c0)$2$1) p12))))
                  iD IN
                 mball (absolute_value_metric rk fk)
                       (ring_1 rk,fk(ring_of_num rk 2))}` THEN
    REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC OPEN_IN_INTER THEN CONJ_TAC) THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THENL
     [EXISTS_TAC
       `general_linear_topology rl
         (mtopology(absolute_value_metric rl (fl:B->real))):(B^2^2)topology`
             THEN
      ASM_REWRITE_TAC[ETA_AX];
      EXISTS_TAC `tr:A topology` THEN CONJ_TAC THENL
       [cbdroot_cont_tac;
        MATCH_MP_TAC OPEN_IN_HAUSDORFF_DELETE THEN CONJ_TAC THENL
         [EXPAND_TAC "tr" THEN REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY];
          FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
            is_eq(concl th) &&
            rand(concl th) = `ring_carrier (rk:A ring)`)) THEN
          REWRITE_TAC[OPEN_IN_TOPSPACE]]];
      EXISTS_TAC `tr:A topology` THEN CONJ_TAC THENL
       [cbdroot_cont_tac;
        EXPAND_TAC "tr" THEN REWRITE_TAC[OPEN_IN_MBALL]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:A^2^2.
       u IN wt <=>
       u IN group_carrier G /\
       group_mul G u c0 = group_mul G c0 u /\
       (jm:A^2^2->B^2^2) u IN gl2_unipotent_tube (rl,fl) r /\
       ~(ring_sub rk
          (ring_mul rk
            (ring_matrix_trace rk (group_mul G (group_pow G u n) c0))
            (ring_matrix_trace rk (group_mul G (group_pow G u n) c0)))
          (ring_mul rk (ring_of_num rk 4)
            (ring_matrix_det rk (group_mul G (group_pow G u n) c0))) =
         ring_0 rk) /\
       fk(ring_sub rk
           (ring_mul rk
             (ring_add rk
               (ring_mul rk
                 (ring_sub rk
                   ((group_mul G (group_pow G u n) c0)$1$1)
                   ((group_mul G (group_pow G u n) c0)$2$2))
                 (ring_sub rk p11 p22))
               (ring_mul rk (ring_of_num rk 2)
                 (ring_add rk
                   (ring_mul rk
                     ((group_mul G (group_pow G u n) c0)$1$2) p21)
                   (ring_mul rk
                     ((group_mul G (group_pow G u n) c0)$2$1) p12))))
             iD)
           (ring_1 rk)) < fk(ring_of_num rk 2)`
  (fun th ->
    LABEL_TAC "wt1" (GEN `u:A^2^2` (fst(EQ_IMP_RULE(SPEC `u:A^2^2` th)))) THEN
    LABEL_TAC "wt2" (GEN `u:A^2^2` (snd(EQ_IMP_RULE(SPEC `u:A^2^2` th)))))
  THENL
   [GEN_TAC THEN EXPAND_TAC "wt" THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DELETE] THEN
    ASM_SIMP_TAC[CBDSL_MBALL_ONE] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(u:A^2^2) IN group_carrier G` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul G (group_pow G (u:A^2^2) n) c0 IN group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
    cbdsl_inst "gl" [`group_mul G (group_pow G (u:A^2^2) n) c0`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mul rk
       (ring_add rk
         (ring_mul rk
           (ring_sub rk
             ((group_mul G (group_pow G (u:A^2^2) n) c0)$1$1)
             ((group_mul G (group_pow G u n) c0)$2$2))
           (ring_sub rk p11 p22))
         (ring_mul rk (ring_of_num rk 2)
           (ring_add rk
             (ring_mul rk
               ((group_mul G (group_pow G u n) c0)$1$2) p21)
             (ring_mul rk
               ((group_mul G (group_pow G u n) c0)$2$1) p12))))
       iD IN ring_carrier rk`
     (fun th -> REWRITE_TAC[th])
    THENL [RING_CARRIER_TAC; ALL_TAC] THEN
    SIMP_TAC[RING_SUB; RING_MUL; RING_OF_NUM; RING_MATRIX_DET;
             RING_MATRIX_TRACE_IN_CARRIER] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  (* the points of wt *)
  SUBGOAL_THEN
   `!u:A^2^2.
       u IN wt
       ==> u IN group_carrier G /\
           group_mul G u c0 = group_mul G c0 u /\
           group_mul G (group_pow G u n) c0 IN group_carrier G /\
           group_mul G (group_mul G (group_pow G u n) c0) c0 =
           group_mul G c0 (group_mul G (group_pow G u n) c0) /\
           (jm:A^2^2->B^2^2) u IN group_carrier(general_linear_group rl) /\
           (jm:A^2^2->B^2^2) (group_mul G (group_pow G u n) c0) IN
           group_carrier(general_linear_group rl) /\
           group_mul (general_linear_group rl) (jm u) d0 IN
           group_carrier(general_linear_group rl) /\
           sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n
             (group_mul (general_linear_group rl) (jm u) d0) =
           jm (group_mul G (group_pow G u n) c0)`
  (LABEL_TAC "w1") THENL
   [X_GEN_TAC `u:A^2^2` THEN
    DISCH_THEN(fun th ->
      USE_THEN "wt1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    SUBGOAL_THEN
     `(jm:A^2^2->B^2^2) u IN group_carrier(general_linear_group rl) /\
      group_mul G (group_pow G (u:A^2^2) n) c0 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_POW]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_COMMUTES_MUL THEN ASM_SIMP_TAC[GROUP_POW] THEN
      MATCH_MP_TAC GROUP_COMMUTES_POW THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GROUP_MUL];
      USE_THEN "nu" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* uniqueness from trace and determinant *)
  SUBGOAL_THEN
   `!(u:A^2^2) (u':A^2^2).
       u IN wt /\ u' IN wt /\
       ring_matrix_trace rk (group_mul G (group_pow G u' n) c0) =
       ring_matrix_trace rk (group_mul G (group_pow G u n) c0) /\
       ring_matrix_det rk (group_mul G (group_pow G u' n) c0) =
       ring_matrix_det rk (group_mul G (group_pow G u n) c0)
       ==> u' = u`
  (LABEL_TAC "wb") THENL
   [MAP_EVERY X_GEN_TAC [`u:A^2^2`; `u':A^2^2`] THEN
    DISCH_THEN(fun th ->
      let th1 = CONJUNCT1 th and th2 = CONJUNCT1(CONJUNCT2 th)
      and th3 = CONJUNCT2(CONJUNCT2 th) in
      USE_THEN "wt1" (STRIP_ASSUME_TAC o C MATCH_MP th1) THEN
      USE_THEN "w1" (STRIP_ASSUME_TAC o C MATCH_MP th1) THEN
      USE_THEN "wt1" (STRIP_ASSUME_TAC o C MATCH_MP th2) THEN
      USE_THEN "w1" (STRIP_ASSUME_TAC o C MATCH_MP th2) THEN
      STRIP_ASSUME_TAC th3) THEN
    cbdsl_asm_tac(ISPECL
     [`rk:A ring`; `fk:A->real`; `c0:A^2^2`;
      `group_mul G (group_pow G (u':A^2^2) n) c0`;
      `group_mul G (group_pow G (u:A^2^2) n) c0`]
     CBDSL_REGULAR_CONJ_UNIQUE) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `group_pow G (u':A^2^2) n = group_pow G u n` ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`G:(A^2^2)group`; `group_pow G (u':A^2^2) n`;
        `group_pow G (u:A^2^2) n`; `c0:A^2^2`] GROUP_MUL_RCANCEL) THEN
      ASM_SIMP_TAC[GROUP_POW];
      ALL_TAC] THEN
    W(fun g -> MATCH_MP_TAC(CONJUNCT2
       (REWRITE_RULE[group_monomorphism] (cbdsl_pair_el 13 g)))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDROOT_POWER_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`G:(A^2^2)group`; `general_linear_group rl:(B^2^2)group`;
      `jm:A^2^2->B^2^2`] GROUP_HOMOMORPHISM_POW) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th])];
    ALL_TAC] THEN
  (* the points of wt, second part *)
  SUBGOAL_THEN
   `!u:A^2^2.
       u IN wt
       ==> (jm:A^2^2->B^2^2) u IN gl2_unipotent_tube (rl,fl) r /\
           gl2_regular_semisimple rk (group_mul G (group_pow G u n) c0) /\
           group_centralizer G {group_mul G (group_pow G u n) c0} =
           group_centralizer G {c0} /\
           twisted_centralizer (general_linear_group rl) (ring_matrix_map s)
             (group_mul (general_linear_group rl) (jm u) d0) =
           IMAGE jm (group_centralizer G {c0})`
  (LABEL_TAC "wa") THENL
   [X_GEN_TAC `u:A^2^2` THEN
    DISCH_THEN(fun th ->
      USE_THEN "wt1" (STRIP_ASSUME_TAC o C MATCH_MP th) THEN
      USE_THEN "w1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN
    cbdsl_inst "gl" [`group_mul G (group_pow G (u:A^2^2) n) c0`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `gl2_regular_semisimple rk (group_mul G (group_pow G (u:A^2^2) n) c0)`
    ASSUME_TAC THENL
     [REWRITE_TAC[CBDSL_REGULAR] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_SUB; RING_MUL; RING_OF_NUM;
                   RING_MATRIX_DET; RING_MATRIX_TRACE_IN_CARRIER];
      ALL_TAC] THEN
    cbdsl_asm_tac(ISPECL
     [`rk:A ring`; `c0:A^2^2`; `group_mul G (group_pow G (u:A^2^2) n) c0`]
     CBDSL_CENTRALIZER_EQ_REGULAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    cbdsl_asm_tac(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `n:num`;
      `group_mul (general_linear_group rl) ((jm:A^2^2->B^2^2) u) d0`;
      `group_mul G (group_pow G (u:A^2^2) n) c0`] CBDSL_REGULAR_SETUP) THEN
    DISCH_THEN(MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `wt:A^2^2->bool` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [(* the identity *)
    USE_THEN "wt2" MATCH_MP_TAC THEN
    REWRITE_TAC[GROUP_POW_ID] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID; GROUP_MUL_RID;
                 RING_MATRIX_TRACE_DET_2] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CBDSL_ID_IN_TUBE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add rk (ring_mul rk (ring_sub rk p11 p22) (ring_sub rk p11 p22))
        (ring_mul rk (ring_of_num rk 2)
          (ring_add rk (ring_mul rk p12 p21) (ring_mul rk p21 p12))):A = D0`
    SUBST1_TAC THENL
     [EXPAND_TAC "D0" THEN MATCH_MP_TAC CBDSL_COMMUTANT_COORD_SELF THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_SUB_REFL; RING_1; ABSOLUTE_VALUE_0];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "wa" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [(* conjugate norms *)
    MAP_EVERY X_GEN_TAC [`u:A^2^2`; `u':A^2^2`; `y:B^2^2`] THEN
    DISCH_THEN(fun th ->
      let th1 = CONJUNCT1 th and th2 = CONJUNCT1(CONJUNCT2 th)
      and th3 = CONJUNCT2(CONJUNCT2 th) in
      ASSUME_TAC th1 THEN ASSUME_TAC th2 THEN
      USE_THEN "w1" (STRIP_ASSUME_TAC o C MATCH_MP th1) THEN
      USE_THEN "w1" (STRIP_ASSUME_TAC o C MATCH_MP th2) THEN
      STRIP_ASSUME_TAC th3) THEN
    USE_THEN "wb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "jtd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CBDALG_GL_CONJUGATE_TRACE_DET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* twisted conjugate points *)
  MAP_EVERY X_GEN_TAC [`u:A^2^2`; `u':A^2^2`; `x:B^2^2`; `x':B^2^2`] THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 hs; el 1 hs; el 2 hs; el 3 hs] THEN
    USE_THEN "w1" (STRIP_ASSUME_TAC o C MATCH_MP (el 0 hs)) THEN
    USE_THEN "w1" (STRIP_ASSUME_TAC o C MATCH_MP (el 1 hs)) THEN
    LABEL_TAC "eq" (el 4 hs)) THEN
  SUBGOAL_THEN `u':A^2^2 = u` SUBST_ALL_TAC THENL
   [USE_THEN "wb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "jtd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `group_mul (general_linear_group rl)
        (group_inv (general_linear_group rl) x)
        (group_mul (general_linear_group rl)
          ((jm:A^2^2->B^2^2) (group_mul G (group_pow G u n) c0)) x) =
      group_mul (general_linear_group rl)
        (group_inv (general_linear_group rl) x')
        (group_mul (general_linear_group rl)
          ((jm:A^2^2->B^2^2) (group_mul G (group_pow G u' n) c0)) x')`
    ASSUME_TAC THENL
     [W(fun g ->
        let nconj = cbdsl_pair_el 25 g in
        cbdsl_asm_tac(SPECL
         [`group_mul (general_linear_group rl) ((jm:A^2^2->B^2^2) u) d0`;
          `x:B^2^2`] nconj) THEN
        cbdsl_asm_tac(SPECL
         [`group_mul (general_linear_group rl) ((jm:A^2^2->B^2^2) u') d0`;
          `x':B^2^2`] nconj)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        ACCEPT_TAC(TRANS (SYM th2) th1)));
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`rl:B ring`;
      `(jm:A^2^2->B^2^2) (group_mul G (group_pow G u n) c0)`; `x:B^2^2`]
     CBDALG_GL_CONJUGATE_TRACE_DET) THEN
    MP_TAC(ISPECL
     [`rl:B ring`;
      `(jm:A^2^2->B^2^2) (group_mul G (group_pow G u' n) c0)`; `x':B^2^2`]
     CBDALG_GL_CONJUGATE_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  (* x' x^-1 lies in the twisted centralizer of j(u) d0 *)
  USE_THEN "wa" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th o check (fun th ->
    concl th = `(u:A^2^2) IN wt`))) THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC
   `group_mul (general_linear_group rl) (x':B^2^2)
      (group_inv (general_linear_group rl) x)`) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [W(fun g -> STRIP_ASSUME_TAC(MATCH_MP CBDSL_HOM (cbdsl_pair_el 12 g))) THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:B->B) (x:B^2^2) IN
      group_carrier(general_linear_group rl) /\
      ring_matrix_map (s:B->B) (x':B^2^2) IN
      group_carrier(general_linear_group rl)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`general_linear_group rl:(B^2^2)group`;
      `ring_matrix_map (s:B->B):B^2^2->B^2^2`;
      `group_mul (general_linear_group rl) ((jm:A^2^2->B^2^2) u) d0`;
      `group_mul (general_linear_group rl) (x':B^2^2)
         (group_inv (general_linear_group rl) x)`]
     CBDSL_IN_TWISTED_CENTRALIZER) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    USE_THEN "eq" MP_TAC THEN
    UNDISCH_TAC
     `ring_matrix_map (s:B->B) (x':B^2^2) IN
      group_carrier(general_linear_group rl)` THEN
    UNDISCH_TAC
     `ring_matrix_map (s:B->B) (x:B^2^2) IN
      group_carrier(general_linear_group rl)` THEN
    UNDISCH_TAC
     `group_mul (general_linear_group rl) ((jm:A^2^2->B^2^2) u) d0 IN
      group_carrier(general_linear_group rl)` THEN
    SPEC_TAC(`ring_matrix_map (s:B->B) (x':B^2^2)`,`sx':B^2^2`) THEN
    SPEC_TAC(`ring_matrix_map (s:B->B) (x:B^2^2)`,`sx:B^2^2`) THEN
    SPEC_TAC(`group_mul (general_linear_group rl) ((jm:A^2^2->B^2^2) u) d0`,
             `p:B^2^2`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN cbdsl_group_tac;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:A^2^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The regular slice at one point, abstract form. G a group with an          *)
(* endomorphism s, g0 = N(d0) fixed by s with commutative centralizer; d a   *)
(* point with N(d) = y1^-1 g1 y1, g1 fixed by s and commuting with g0, with  *)
(* commutative centralizer; s1 fixed by s, commuting with g0, with           *)
(* s1^n = g1 g0^-1. Then eps = (y1 d s(y1)^-1) d0^-1 s1^-1 commutes with g0  *)
(* and has twisted norm 1; and if eps s(c) = c for an element c that         *)
(* commutes with s1 d0, then d = b (s1 d0) s(b)^-1 for b = y1^-1 c.          *)
(* ------------------------------------------------------------------------- *)

let CBDSL_REGULAR_POINT_NORM = prove
 (`!G (s:A->A) n g0 d0 d y1 g1 s1.
        group_homomorphism (G,G) s /\
        (!d. d IN group_carrier G
             ==> sigma_norm_pow G s n d IN group_carrier G) /\
        g0 IN group_carrier G /\ s g0 = g0 /\
        d0 IN group_carrier G /\ sigma_norm_pow G s n d0 = g0 /\
        d IN group_carrier G /\ y1 IN group_carrier G /\
        g1 IN group_carrier G /\
        sigma_norm_pow G s n d =
        group_mul G (group_inv G y1) (group_mul G g1 y1) /\
        s g1 = g1 /\
        s1 IN group_carrier G /\ s s1 = s1 /\
        group_pow G s1 n = group_mul G g1 (group_inv G g0) /\
        (!d. d IN group_carrier G
             ==> s(sigma_norm_pow G s n d) =
                 group_mul G (group_inv G d)
                   (group_mul G (sigma_norm_pow G s n d) d)) /\
        (!d y. d IN group_carrier G /\ y IN group_carrier G
               ==> sigma_norm_pow G s n
                     (group_mul G (group_inv G y) (group_mul G d (s y))) =
                   group_mul G (group_inv G y)
                     (group_mul G (sigma_norm_pow G s n d) y)) /\
        group_mul G g1 g0 = group_mul G g0 g1 /\
        group_mul G s1 g0 = group_mul G g0 s1 /\
        (!x. x IN group_carrier G /\ group_mul G x g0 = group_mul G g0 x
             ==> group_mul G (s x) g0 = group_mul G g0 (s x)) /\
        (!x y. x IN group_carrier G /\
               group_mul G x g1 = group_mul G g1 x /\
               y IN group_carrier G /\
               group_mul G y g1 = group_mul G g1 y
               ==> group_mul G x y = group_mul G y x) /\
        (!x y. x IN group_carrier G /\
               group_mul G x g0 = group_mul G g0 x /\
               y IN group_carrier G /\
               group_mul G y g0 = group_mul G g0 y
               ==> group_mul G x y = group_mul G y x)
        ==> group_mul G
              (group_mul G y1 (group_mul G d (group_inv G (s y1))))
              (group_mul G (group_inv G d0) (group_inv G s1)) IN
            group_carrier G /\
            group_mul G
              (group_mul G
                (group_mul G y1 (group_mul G d (group_inv G (s y1))))
                (group_mul G (group_inv G d0) (group_inv G s1))) g0 =
            group_mul G g0
              (group_mul G
                (group_mul G y1 (group_mul G d (group_inv G (s y1))))
                (group_mul G (group_inv G d0) (group_inv G s1))) /\
            sigma_norm_pow G s n
              (group_mul G
                (group_mul G y1 (group_mul G d (group_inv G (s y1))))
                (group_mul G (group_inv G d0) (group_inv G s1))) =
            group_id G /\
            group_mul G
              (group_mul G
                (group_mul G y1 (group_mul G d (group_inv G (s y1))))
                (group_mul G (group_inv G d0) (group_inv G s1)))
              (group_mul G s1 d0) =
            group_mul G (group_mul G s1 d0)
              (group_mul G
                (group_mul G y1 (group_mul G d (group_inv G (s y1))))
                (group_mul G (group_inv G d0) (group_inv G s1))) /\
            group_mul G (group_mul G s1 d0) g0 =
            group_mul G g0 (group_mul G s1 d0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    let snorm = el 14 hs and nconj = el 15 hs and c10 = el 16 hs
    and cs0 = el 17 hs and stab = el 18 hs and comm1 = el 19 hs
    and comm0 = el 20 hs in
    MAP_EVERY ASSUME_TAC
     [el 0 hs; el 1 hs; el 2 hs; el 3 hs; el 4 hs; el 5 hs; el 6 hs;
      el 7 hs; el 8 hs; el 9 hs; el 10 hs; el 11 hs; el 12 hs;
      el 13 hs] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    SUBGOAL_THEN `(s:A->A) y1 IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G y1 (group_mul G (d:A) (group_inv G (s y1))) IN
      group_carrier G`
    ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `sigma_norm_pow G s n
        (group_mul G y1 (group_mul G (d:A) (group_inv G (s y1)))) = g1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`d:A`; `group_inv G (y1:A)`] nconj) THEN
      ASM_SIMP_TAC[GROUP_INV; GROUP_INV_INV] THEN
      DISCH_THEN(K ALL_TAC) THEN cbdsl_group_tac;
      ALL_TAC] THEN
    ABBREV_TAC
     `d1:A = group_mul G y1 (group_mul G (d:A) (group_inv G (s y1)))` THEN
    (* d1 and d0 commute with g1, g0 *)
    SUBGOAL_THEN `group_mul G (d1:A) g1 = group_mul G g1 d1` ASSUME_TAC THENL
     [MP_TAC(SPEC `d1:A` snorm) THEN ASM_REWRITE_TAC[] THEN cbdsl_group_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (d1:A) g0 = group_mul G g0 d1` ASSUME_TAC THENL
     [MATCH_MP_TAC comm1 THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[c10];
      ALL_TAC] THEN
    SUBGOAL_THEN `group_mul G (d0:A) g0 = group_mul G g0 d0` ASSUME_TAC THENL
     [MP_TAC(SPEC `d0:A` snorm) THEN ASM_REWRITE_TAC[] THEN cbdsl_group_tac;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (s1:A) d0) g0 =
      group_mul G g0 (group_mul G s1 d0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_COMMUTES_MUL THEN ASM_REWRITE_TAC[cs0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (group_mul G (group_inv G d0) (group_inv G (s1:A))) g0 =
      group_mul G g0 (group_mul G (group_inv G d0) (group_inv G s1))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_COMMUTES_MUL THEN ASM_SIMP_TAC[GROUP_INV] THEN
      CONJ_TAC THEN MATCH_MP_TAC GROUP_COMMUTES_INV THEN
      ASM_REWRITE_TAC[cs0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G (d1:A)
        (group_mul G (group_inv G d0) (group_inv G s1)) IN group_carrier G /\
      group_mul G (s1:A) d0 IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G
        (group_mul G (d1:A) (group_mul G (group_inv G d0) (group_inv G s1)))
        g0 =
      group_mul G g0
        (group_mul G d1 (group_mul G (group_inv G d0) (group_inv G s1)))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_COMMUTES_MUL THEN
      ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
      ALL_TAC] THEN
    ABBREV_TAC
     `ep:A = group_mul G d1
              (group_mul G (group_inv G d0) (group_inv G (s1:A)))` THEN
    ABBREV_TAC `p:A = group_mul G s1 d0` THEN
    SUBGOAL_THEN `group_mul G (ep:A) p = group_mul G p ep` ASSUME_TAC THENL
     [MATCH_MP_TAC comm0 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    (* the norm of p = s1 d0 *)
    SUBGOAL_THEN `sigma_norm_pow G s n (p:A) = g1` ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN
      MP_TAC(ISPECL [`G:A group`; `s:A->A`; `n:num`; `d0:A`; `s1:A`]
        CBDSL_SIGMA_NORM_POW_CENTRALIZER_MUL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`G:A group`; `s:A->A`; `d0:A`; `s1:A`]
          CBDSL_IN_TWISTED_CENTRALIZER) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`s1:A`; `d0:A`] comm0) THEN
        ASM_REWRITE_TAC[cs0] THEN cbdsl_group_tac;
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN cbdsl_group_tac];
      ALL_TAC] THEN
    (* multiplicativity on the centralizer of g0 *)
    SUBGOAL_THEN
     `!x:A. x IN group_centralizer G {g0} <=>
            x IN group_carrier G /\ group_mul G x g0 = group_mul G g0 x`
    (fun cen ->
      MP_TAC(ISPECL
       [`G:A group`; `s:A->A`; `group_centralizer G {g0:A}`; `n:num`;
        `ep:A`; `p:A`] CBDSL_SIGMA_NORM_POW_MUL_COMMUTING) THEN
      REWRITE_TAC[cen; SUBGROUP_GROUP_CENTRALIZER] THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
           [ASM_SIMP_TAC[]; MATCH_MP_TAC stab THEN ASM_REWRITE_TAC[]];
          REPEAT STRIP_TAC THEN MATCH_MP_TAC comm0 THEN ASM_REWRITE_TAC[]];
        ALL_TAC])
    THENL
     [GEN_TAC THEN MATCH_MP_TAC CBDOI_IN_GROUP_CENTRALIZER_SING THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN `group_mul G (ep:A) p = d1` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ep"; "p"] THEN cbdsl_group_tac; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `sigma_norm_pow G s n (ep:A) IN group_carrier G`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`sigma_norm_pow G s n (ep:A)`,`e:A`) THEN
    GEN_TAC THEN DISCH_TAC THEN cbdsl_group_tac));;

let CBDSL_REGULAR_POINT_CHART = prove
 (`!G (s:A->A) d0 d y1 s1 c.
        group_homomorphism (G,G) s /\
        d0 IN group_carrier G /\ d IN group_carrier G /\
        y1 IN group_carrier G /\ s1 IN group_carrier G /\
        c IN group_carrier G /\
        group_mul G
          (group_mul G
            (group_mul G y1 (group_mul G d (group_inv G (s y1))))
            (group_mul G (group_inv G d0) (group_inv G s1))) (s c) = c /\
        group_mul G c (group_mul G s1 d0) =
        group_mul G (group_mul G s1 d0) c /\
        group_mul G
          (group_mul G
            (group_mul G y1 (group_mul G d (group_inv G (s y1))))
            (group_mul G (group_inv G d0) (group_inv G s1)))
          (group_mul G s1 d0) =
        group_mul G (group_mul G s1 d0)
          (group_mul G
            (group_mul G y1 (group_mul G d (group_inv G (s y1))))
            (group_mul G (group_inv G d0) (group_inv G s1)))
        ==> d = group_mul G (group_mul G (group_inv G y1) c)
                 (group_mul G (group_mul G s1 d0)
                   (group_inv G (s (group_mul G (group_inv G y1) c))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 hs; el 1 hs; el 2 hs; el 3 hs; el 4 hs; el 5 hs] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM) THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    MP_TAC(el 8 hs) THEN MP_TAC(el 7 hs) THEN MP_TAC(el 6 hs) THEN
    SUBGOAL_THEN
     `(s:A->A) y1 IN group_carrier G /\ (s:A->A) c IN group_carrier G`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SPEC_TAC(`(s:A->A) c`,`sc:A`) THEN SPEC_TAC(`(s:A->A) y1`,`sy1:A`) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     `ep:A = group_mul G
              (group_mul G y1 (group_mul G (d:A) (group_inv G sy1)))
              (group_mul G (group_inv G d0) (group_inv G s1))` THEN
    ABBREV_TAC `p:A = group_mul G s1 d0` THEN
    SUBGOAL_THEN `(ep:A) IN group_carrier G /\ (p:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["ep"; "p"] THEN CONJ_TAC THEN cbdsl_mem_tac;
      ALL_TAC] THEN
    DISCH_THEN(fun h1 -> DISCH_THEN(fun hc -> DISCH_THEN(fun he ->
      SUBGOAL_THEN `group_mul G (sc:A) p = group_mul G p sc` ASSUME_TAC THENL
       [SUBGOAL_THEN `sc:A = group_mul G (group_inv G ep) c` SUBST1_TAC THENL
         [MP_TAC h1 THEN cbdsl_group_tac; ALL_TAC] THEN
        MATCH_MP_TAC GROUP_COMMUTES_MUL THEN
        ASM_SIMP_TAC[GROUP_INV; hc] THEN
        MATCH_MP_TAC GROUP_COMMUTES_INV THEN ASM_REWRITE_TAC[he];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `d:A = group_mul G (group_inv G y1)
               (group_mul G c
                 (group_mul G (group_inv G sc) (group_mul G p sy1)))`
       (fun th -> GEN_REWRITE_TAC LAND_CONV [th])
      THENL
       [MP_TAC h1 THEN MAP_EVERY EXPAND_TAC ["ep"; "p"] THEN cbdsl_group_tac;
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `group_mul G (sc:A) p`)) THEN
      cbdsl_group_tac)))));;

(* ------------------------------------------------------------------------- *)
(* The regular slice chart (S5 of the design study), for any continuous      *)
(* averaging map cf with e s(cf e) = cf e on the elements e of the           *)
(* centralizer of g0 = j(c0) with twisted norm 1, and cf 1 = 1: for d near   *)
(* d0 the chart of GL2(rl) at g0 gives N(d) = y1^-1 g1 y1, the root gives    *)
(* s1 with s1^n = g1 g0^-1, and b = y1^-1 cf(eps) for the element eps of     *)
(* CBDSL_REGULAR_POINT_NORM.                                                 *)
(* ------------------------------------------------------------------------- *)

let CBDSL_REGULAR_SLICE_GEN = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B)
    (n:num) (d0:B^2^2) (c0:A^2^2) (r:real) (cf:B^2^2->B^2^2).
        local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\
        d0 IN group_carrier(general_linear_group rl) /\
        c0 IN group_carrier(general_linear_group rk) /\
        gl2_regular_semisimple rk c0 /\
        sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d0 =
        ring_matrix_map j c0 /\
        &0 < r /\ r < fl(ring_of_num rl n) pow 2 /\
        (?c. c IN ring_carrier rl /\ fl c = r) /\
        (!e:B^2^2.
            e IN group_carrier(general_linear_group rl) /\
            group_mul (general_linear_group rl) e (ring_matrix_map j c0) =
            group_mul (general_linear_group rl) (ring_matrix_map j c0) e /\
            sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n e =
            group_id (general_linear_group rl)
            ==> ring_matrix rl (cf e) /\
                ring_matrix_mul rl e (ring_matrix_map s (cf e)) = cf e /\
                ring_matrix_mul rl (cf e) (ring_matrix_map j c0) =
                ring_matrix_mul rl (ring_matrix_map j c0) (cf e)) /\
        (!i k. 1 <= i /\ i <= 2 /\ 1 <= k /\ k <= 2
               ==> continuous_map
                    (general_linear_topology rl
                      (mtopology(absolute_value_metric rl fl)),
                     mtopology(absolute_value_metric rl fl))
                    (\e:B^2^2. (cf e)$i$k)) /\
        cf (group_id (general_linear_group rl)) = ring_matrix_1 rl
        ==> ?u1 b t.
              open_in (general_linear_topology rl
                        (mtopology(absolute_value_metric rl fl))) u1 /\
              d0 IN u1 /\
              continuous_map
               (subtopology
                 (general_linear_topology rl
                   (mtopology(absolute_value_metric rl fl))) u1,
                general_linear_topology rl
                 (mtopology(absolute_value_metric rl fl))) b /\
              continuous_map
               (subtopology
                 (general_linear_topology rl
                   (mtopology(absolute_value_metric rl fl))) u1,
                general_linear_topology rk
                 (mtopology(absolute_value_metric rk fk))) t /\
              b d0 = group_id (general_linear_group rl) /\
              t d0 = group_id (general_linear_group rk) /\
              !d. d IN u1
                  ==> b d IN group_carrier(general_linear_group rl) /\
                      t d IN group_centralizer (general_linear_group rk) {c0}
                          /\
                      ring_matrix_map j (t d) IN gl2_unipotent_tube (rl,fl) r
                          /\
                      d = group_mul (general_linear_group rl) (b d)
                           (group_mul (general_linear_group rl)
                             (group_mul (general_linear_group rl)
                               (ring_matrix_map j (t d)) d0)
                             (group_inv (general_linear_group rl)
                               (ring_matrix_map s (b d))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let hs0 = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC
     [el 0 hs0; el 1 hs0; el 2 hs0; el 3 hs0; el 4 hs0; el 5 hs0;
      el 6 hs0; el 7 hs0; el 8 hs0; el 11 hs0] THEN
    LABEL_TAC "ci" (el 9 hs0) THEN LABEL_TAC "cii" (el 10 hs0)) THEN
  cbdsl_asm_tac(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `d0:B^2^2`; `c0:A^2^2`] CBDSL_REGULAR_SETUP) THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC [el 0 hs; el 1 hs; el 2 hs; el 3 hs] THEN
    LABEL_TAC "stab" (el 4 hs)) THEN
  (* what is used of the pair (the other clauses through cbdsl_pair_el) *)
  FIRST_ASSUM(fun th ->
    let hs = CONJUNCTS(MATCH_MP CBDSL_PAIR th) in
    MAP_EVERY (fun k -> ASSUME_TAC(el k hs))
     [1; 3; 5; 8; 9; 10; 11; 12; 14; 16; 18; 19; 20; 22; 23; 24; 25; 26;
      27]) THEN
  W(fun g -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["sc"; "si"; "sv"; "sm"]
         (CONJUNCTS(MATCH_MP CBDSL_HOM (cbdsl_pair_el 12 g))))) THEN
  W(fun g -> MAP_EVERY (fun (l,t) -> LABEL_TAC l t)
    (zip ["jc"; "ji"; "jv"; "jmm"]
         (CONJUNCTS(MATCH_MP CBDSL_HOM (cbdsl_pair_el 14 g))))) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    TOPOLOGICAL_RING_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [topological_ring]) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
    CBDROOT_LAMBDA) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < r * fl(ring_of_num rl n:B) /\ r * fl(ring_of_num rl n:B) < &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `r * &1` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ASM_REWRITE_TAC[REAL_MUL_RID]]];
    ALL_TAC] THEN
  (* the identity and the multiplication of the group, the tubes *)
  SUBGOAL_THEN
   `ring_matrix_1 rl:B^2^2 = group_id (general_linear_group rl) /\
    ring_matrix_mul rl:B^2^2->B^2^2->B^2^2 =
    group_mul (general_linear_group rl) /\
    ring_matrix_det rl (group_id (general_linear_group rl):B^2^2) =
    ring_1 rl`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CBDSL_GL_OPS; RING_MATRIX_DET_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_id (general_linear_group rl):B^2^2 IN
    gl2_unipotent_tube (rl,fl) r /\
    group_id (general_linear_group rl):B^2^2 IN
    gl2_unipotent_tube (rl,fl) (r * fl(ring_of_num rl n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CBDSL_ID_IN_TUBE THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:B^2^2. g IN gl2_unipotent_tube (rl,fl) r
              ==> g IN group_carrier(general_linear_group rl)`
  (LABEL_TAC "wsub") THENL
   [SIMP_TAC[CBDROOT_IN_TUBE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`;
                 `r * (fl:B->real)(ring_of_num rl n)`]
    GL2_UNIPOTENT_TUBE_CLOPEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  (* the centralizer of g0 is commutative (kept as a double negation: as a *)
  (* conditional rewrite rule it would be a permutation)                   *)
  SUBGOAL_THEN
   `!(x:B^2^2) (y:B^2^2).
       x IN group_carrier(general_linear_group rl) /\
       group_mul (general_linear_group rl) x (ring_matrix_map (j:A->B)
           (c0:A^2^2)) =
       group_mul (general_linear_group rl) (ring_matrix_map (j:A->B)
           (c0:A^2^2)) x /\
       y IN group_carrier(general_linear_group rl) /\
       group_mul (general_linear_group rl) y (ring_matrix_map (j:A->B)
           (c0:A^2^2)) =
       group_mul (general_linear_group rl) (ring_matrix_map (j:A->B)
           (c0:A^2^2)) y
       ==> ~(~(group_mul (general_linear_group rl) x y =
               group_mul (general_linear_group rl) y x))`
  (LABEL_TAC "cm0") THENL
   [REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CBDSL_COMMUTES_REGULAR THEN
    EXISTS_TAC `ring_matrix_map (j:A->B) (c0:A^2^2):B^2^2` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the root *)
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
    GL2_POWER_HOMEOMORPHISM_UNIPOTENT_TUBE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `rt:B^2^2->B^2^2`) THEN
  FIRST_ASSUM(fun th ->
    let th' = MATCH_MP CBDROOT_HOMEOMORPHIC_MAPS_ROOT th in
    LABEL_TAC "rt1" (CONJUNCT1 th') THEN
    LABEL_TAC "rt2" (CONJUNCT2 th')) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "rt1" (fun rt1 ->
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`;
                   `rt:B^2^2->B^2^2`] CBDROOT_ROOT_CONJUGATION) THEN
    ASM_REWRITE_TAC[rt1] THEN DISCH_THEN(LABEL_TAC "rtc") THEN
    MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`;
                   `rt:B^2^2->B^2^2`] CBDROOT_ROOT_AUTOMORPHISM) THEN
    ASM_REWRITE_TAC[rt1] THEN DISCH_THEN(LABEL_TAC "rta")) THEN
  SUBGOAL_THEN
   `(rt:B^2^2->B^2^2) (group_id (general_linear_group rl)) =
    group_id (general_linear_group rl)`
  ASSUME_TAC THENL
   [cbdsl_inst "rt2" [`group_id (general_linear_group rl):B^2^2`] THEN
    REWRITE_TAC[GROUP_POW_ID];
    ALL_TAC] THEN
  (* the chart of GL2(rl) at g0 *)
  SUBGOAL_THEN `ring_matrix rl (ring_matrix_map (j:A->B) (c0:A^2^2):B^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `ring_matrix_map (j:A->B) (c0:A^2^2) IN
      group_carrier(general_linear_group rl)` THEN
    SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  cbdsl_asm_tac(ISPECL
   [`rl:B ring`; `fl:B->real`; `ring_matrix_map (j:A->B) (c0:A^2^2):B^2^2`]
   CBDSL_CONJ_CHART) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:B^2^2->bool` (X_CHOOSE_THEN `yl:B^2^2->B^2^2`
   (X_CHOOSE_THEN `tl:B^2^2->B^2^2` (fun th ->
      let hs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC
       [el 0 hs; el 1 hs; el 2 hs; el 3 hs; el 4 hs; el 5 hs] THEN
      LABEL_TAC "ch0" (el 6 hs) THEN LABEL_TAC "cha0" (el 7 hs))))) THEN
  SUBGOAL_THEN
   `!g:B^2^2.
       g IN v
       ==> g IN group_carrier(general_linear_group rl) /\
           yl g IN group_carrier(general_linear_group rl) /\
           tl g IN group_carrier(general_linear_group rl) /\
           g = group_mul (general_linear_group rl)
                (group_inv (general_linear_group rl) (yl g))
                (group_mul (general_linear_group rl) (tl g) (yl g)) /\
           gl2_regular_semisimple rl (tl g) /\
           group_mul (general_linear_group rl) (tl g)
             (ring_matrix_map (j:A->B) (c0:A^2^2)) =
           group_mul (general_linear_group rl) (ring_matrix_map (j:A->B)
               (c0:A^2^2)) (tl g)`
  (LABEL_TAC "ch") THENL
   [X_GEN_TAC `g:B^2^2` THEN
    DISCH_THEN(fun th ->
      USE_THEN "ch0" (fun ch0 ->
        let hs = CONJUNCTS(MATCH_MP ch0 th) in
        REWRITE_TAC[el 0 hs; el 1 hs; el 2 hs; el 4 hs] THEN
        CONJ_TAC THENL [ACCEPT_TAC(el 3 hs); ALL_TAC] THEN
        REWRITE_TAC[CBDSL_GL_OPS] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC(el 5 hs) THEN ASM_REWRITE_TAC[]));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B^2^2.
       d IN group_carrier(general_linear_group rl) /\
       sigma_norm_pow (general_linear_group rl) (ring_matrix_map s) n d IN v
       ==> ring_matrix_map s
            (tl (sigma_norm_pow (general_linear_group rl)
                   (ring_matrix_map s) n d)) =
           (tl:B^2^2->B^2^2)
            (sigma_norm_pow (general_linear_group rl)
               (ring_matrix_map s) n d)`
  (LABEL_TAC "cha") THENL
   [X_GEN_TAC `d:B^2^2` THEN STRIP_TAC THEN
    USE_THEN "cha0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    W(fun g -> cbdsl_asm_tac(SPEC `d:B^2^2` (cbdsl_pair_el 28 g))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "ch0" (K ALL_TAC) THEN REMOVE_THEN "cha0" (K ALL_TAC) THEN
  (* the inverse of the embedding of GL2(rk) *)
  W(fun g -> MP_TAC(cbdsl_pair_el 17 g)) THEN
  REWRITE_TAC[embedding_map; HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps;
              TOPSPACE_SUBTOPOLOGY; TOPSPACE_GENERAL_LINEAR_TOPOLOGY;
              IN_INTER] THEN
  DISCH_THEN(X_CHOOSE_THEN `ginv:B^2^2->A^2^2` (fun th ->
    let hs = CONJUNCTS th in
    ASSUME_TAC(el 1 hs) THEN LABEL_TAC "gi1" (el 2 hs))) THEN
  (* a fixed point of s in GL2(rl) comes from GL2(rk) *)
  SUBGOAL_THEN
   `!g:B^2^2.
       g IN group_carrier(general_linear_group rl) /\
       ring_matrix_map s g = g
       ==> ?c:A^2^2. c IN group_carrier(general_linear_group rk) /\
                     g = ring_matrix_map j c`
  (LABEL_TAC "fix") THENL
   [X_GEN_TAC `g:B^2^2` THEN STRIP_TAC THEN
    W(fun gl -> cbdsl_asm_tac(SPEC `g:B^2^2` (cbdsl_pair_el 15 gl))) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  (* abbreviations *)
  ABBREV_TAC `G = general_linear_group rl:(B^2^2)group` THEN
  ABBREV_TAC `sm = ring_matrix_map (s:B->B):B^2^2->B^2^2` THEN
  ABBREV_TAC
   `top = general_linear_topology rl
           (mtopology(absolute_value_metric rl fl)):(B^2^2)topology` THEN
  ABBREV_TAC `tr = mtopology(absolute_value_metric rl (fl:B->real))` THEN
  ABBREV_TAC `g0:B^2^2 = ring_matrix_map (j:A->B) (c0:A^2^2)` THEN
  ABBREV_TAC `jm = ring_matrix_map (j:A->B):A^2^2->B^2^2` THEN
  ABBREV_TAC `gk = general_linear_group rk:(A^2^2)group` THEN
  ABBREV_TAC
   `topk = general_linear_topology rk
            (mtopology(absolute_value_metric rk fk)):(A^2^2)topology` THEN
  ABBREV_TAC `w = gl2_unipotent_tube (rl:B ring,fl:B->real) r` THEN
  ABBREV_TAC
   `w' = gl2_unipotent_tube (rl:B ring,fl:B->real)
           (r * fl(ring_of_num rl n))` THEN
  (* the maps: yf, gf (chart of the norm), sf (root), ef; the equations are *)
  (* oriented so that they fold                                             *)
  ABBREV_TAC
   `ua = {d:B^2^2 | d IN topspace top /\ sigma_norm_pow G sm n d IN v}` THEN
  SUBGOAL_THEN `open_in top (ua:B^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ua" THEN MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B^2^2.
       d IN ua <=> d IN group_carrier G /\ sigma_norm_pow G sm n d IN v`
  (fun th ->
    LABEL_TAC "ua1" (GEN `d:B^2^2` (fst(EQ_IMP_RULE(SPEC `d:B^2^2` th)))) THEN
    LABEL_TAC "ua2" (GEN `d:B^2^2` (snd(EQ_IMP_RULE(SPEC `d:B^2^2` th)))))
  THENL
   [GEN_TAC THEN EXPAND_TAC "ua" THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?yf:B^2^2->B^2^2. !d. yl (sigma_norm_pow G sm n d) = yf d`
  (X_CHOOSE_THEN `yf:B^2^2->B^2^2` (LABEL_TAC "yf")) THENL
   [EXISTS_TAC `\d:B^2^2. (yl:B^2^2->B^2^2) (sigma_norm_pow G sm n d)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?gf:B^2^2->B^2^2. !d. tl (sigma_norm_pow G sm n d) = gf d`
  (X_CHOOSE_THEN `gf:B^2^2->B^2^2` (LABEL_TAC "gf")) THENL
   [EXISTS_TAC `\d:B^2^2. (tl:B^2^2->B^2^2) (sigma_norm_pow G sm n d)` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top ua,top) (yf:B^2^2->B^2^2) /\
    continuous_map (subtopology top ua,top) (gf:B^2^2->B^2^2)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(yf:B^2^2->B^2^2) = yl o (\d. sigma_norm_pow G sm n d) /\
      (gf:B^2^2->B^2^2) = tl o (\d. sigma_norm_pow G sm n d)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology top (v:B^2^2->bool)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN ASM_REWRITE_TAC[];
       REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                   IN_INTER] THEN
       GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
       DISCH_THEN(fun th -> USE_THEN "ua1" (MP_TAC o C MATCH_MP th)) THEN
       SIMP_TAC[]]);
    ALL_TAC] THEN
  ABBREV_TAC
   `ub = {d:B^2^2 | d IN topspace(subtopology top ua) /\
                    group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0) IN
                    w'}` THEN
  SUBGOAL_THEN `group_inv G (g0:B^2^2) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  SUBGOAL_THEN `open_in top (ub:B^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `ua:B^2^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "ub" THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `top:(B^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    cbdsl_gcont_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B^2^2.
       d IN ub <=>
       d IN ua /\
       group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0) IN w'`
  (fun th ->
    LABEL_TAC "ub1" (GEN `d:B^2^2` (fst(EQ_IMP_RULE(SPEC `d:B^2^2` th)))) THEN
    LABEL_TAC "ub2" (GEN `d:B^2^2` (snd(EQ_IMP_RULE(SPEC `d:B^2^2` th)))))
  THENL
   [GEN_TAC THEN EXPAND_TAC "ub" THEN
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ua1" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?sf:B^2^2->B^2^2.
       !d. rt (group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0)) = sf d`
  (X_CHOOSE_THEN `sf:B^2^2->B^2^2` (LABEL_TAC "sf")) THENL
   [EXISTS_TAC
     `\d:B^2^2. (rt:B^2^2->B^2^2)
                 (group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top ub,top) (yf:B^2^2->B^2^2) /\
    continuous_map (subtopology top ub,top) (gf:B^2^2->B^2^2) /\
    continuous_map (subtopology top ub,top) (\d:B^2^2. d)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
      EXISTS_TAC `ua:B^2^2->bool` THEN ASM_REWRITE_TAC[SUBSET] THEN
      GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "ub1" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
      EXISTS_TAC `ua:B^2^2->bool` THEN ASM_REWRITE_TAC[SUBSET] THEN
      GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "ub1" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
      REWRITE_TAC[CONTINUOUS_MAP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (subtopology top ub,top) (sf:B^2^2->B^2^2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(sf:B^2^2->B^2^2) =
      rt o (\d. group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology top (w':B^2^2->bool)` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN CONJ_TAC THENL
     [cbdsl_gcont_tac;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
                  IN_INTER] THEN
      GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_THEN(fun th -> USE_THEN "ub1" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top ub,top)
      (\d:B^2^2. (sm:B^2^2->B^2^2) (yf d))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\d:B^2^2. (sm:B^2^2->B^2^2) (yf d)) = sm o (yf:B^2^2->B^2^2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:(B^2^2)topology` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?ef:B^2^2->B^2^2.
       !d. group_mul G
            (group_mul G ((yf:B^2^2->B^2^2) d)
              (group_mul G d (group_inv G (sm (yf d)))))
            (group_mul G (group_inv G d0)
              (group_inv G ((sf:B^2^2->B^2^2) d))) = ef d`
  (X_CHOOSE_THEN `ef:B^2^2->B^2^2` (LABEL_TAC "ef")) THENL
   [EXISTS_TAC
     `\d:B^2^2.
        group_mul G
         (group_mul G ((yf:B^2^2->B^2^2) d)
           (group_mul G d (group_inv G (sm (yf d)))))
         (group_mul G (group_inv G d0)
           (group_inv G ((sf:B^2^2->B^2^2) d)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuous_map (subtopology top ub,top) (ef:B^2^2->B^2^2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(ef:B^2^2->B^2^2) =
      \d. group_mul G
           (group_mul G ((yf:B^2^2->B^2^2) d)
             (group_mul G d (group_inv G (sm (yf d)))))
           (group_mul G (group_inv G d0)
             (group_inv G ((sf:B^2^2->B^2^2) d)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    cbdsl_gcont_tac;
    ALL_TAC] THEN
  (* the points of ub *)
  SUBGOAL_THEN
   `!d:B^2^2.
       d IN ub
       ==> d IN group_carrier G /\
           (yf:B^2^2->B^2^2) d IN group_carrier G /\
           (sf:B^2^2->B^2^2) d IN group_carrier G /\ sf d IN w /\
           (sm:B^2^2->B^2^2) (sf d) = sf d /\
           group_mul G (sf d) g0 = group_mul G g0 (sf d) /\
           (ef:B^2^2->B^2^2) d IN group_carrier G /\
           ring_matrix rl ((cf:B^2^2->B^2^2) (ef d)) /\
           group_mul G (ef d) (sm (cf (ef d))) = cf (ef d) /\
           group_mul G (cf (ef d)) g0 = group_mul G g0 (cf (ef d)) /\
           group_mul G (ef d) (group_mul G (sf d) d0) =
           group_mul G (group_mul G (sf d) d0) (ef d) /\
           group_mul G (group_mul G (sf d) d0) g0 =
           group_mul G g0 (group_mul G (sf d) d0)`
  (LABEL_TAC "q1") THENL
   [X_GEN_TAC `d:B^2^2` THEN
    DISCH_THEN(fun th ->
      USE_THEN "ub1" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    USE_THEN "ua1" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    cbdsl_inst "ch" [`sigma_norm_pow G sm n (d:B^2^2)`] THEN
    USE_THEN "yf" (fun y -> USE_THEN "gf" (fun g -> REWRITE_TAC[y; g])) THEN
    DISCH_THEN(fun th ->
      let hs = CONJUNCTS th in
      MAP_EVERY ASSUME_TAC [el 1 hs; el 2 hs; el 4 hs; el 5 hs] THEN
      LABEL_TAC "nd" (SYM(el 3 hs))) THEN
    cbdsl_inst "cha" [`d:B^2^2`] THEN
    USE_THEN "gf" (fun g -> REWRITE_TAC[g]) THEN DISCH_TAC THEN
    cbdsl_inst "rt1"
     [`group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0)`] THEN
    USE_THEN "sf" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sf:B^2^2->B^2^2) d IN group_carrier G` ASSUME_TAC THENL
     [USE_THEN "wsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(sm:B^2^2->B^2^2) (sf (d:B^2^2)) = sf d` ASSUME_TAC THENL
     [REMOVE_THEN "rta" (fun th -> cbdsl_asm_tac(SPECL
       [`group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0)`; `s:B->B`]
       th)) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul G ((sf:B^2^2->B^2^2) d) g0 = group_mul G g0 (sf d)`
    ASSUME_TAC THENL
     [cbdsl_inst "rtc"
       [`group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0)`; `g0:B^2^2`] THEN
      SUBGOAL_THEN
       `group_mul G (group_inv G g0)
          (group_mul G
            (group_mul G ((gf:B^2^2->B^2^2) d) (group_inv G g0)) g0) =
        group_mul G (gf d) (group_inv G g0)`
      SUBST1_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th ->
          is_eq(concl th) &&
          lhand(concl th) = `group_mul G ((gf:B^2^2->B^2^2) d) g0`)) THEN
        cbdsl_atoms_tac [`(gf:B^2^2->B^2^2) d`,`g1:B^2^2`] THEN
        FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN cbdsl_group_tac;
        ALL_TAC] THEN
      USE_THEN "sf" (fun th -> REWRITE_TAC[th]) THEN
      cbdsl_atoms_tac [`(sf:B^2^2->B^2^2) d`,`s1:B^2^2`] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN cbdsl_group_tac;
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`G:(B^2^2)group`; `sm:B^2^2->B^2^2`; `n:num`; `g0:B^2^2`; `d0:B^2^2`;
      `d:B^2^2`; `(yf:B^2^2->B^2^2) d`; `(gf:B^2^2->B^2^2) d`;
      `(sf:B^2^2->B^2^2) d`] CBDSL_REGULAR_POINT_NORM) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`rl:B ring`; `(gf:B^2^2->B^2^2) d`]
        CBDSL_COMMUTES_REGULAR) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun comm1 ->
        USE_THEN "cm0" (fun cm0 ->
          ASM_REWRITE_TAC[comm1; REWRITE_RULE[] cm0]));
      ALL_TAC] THEN
    USE_THEN "ef" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    cbdsl_inst "ci" [`(ef:B^2^2->B^2^2) d`] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the values at d0 *)
  SUBGOAL_THEN
   `(yf:B^2^2->B^2^2) d0 = group_id G /\ (gf:B^2^2->B^2^2) d0 = g0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "yf" (SUBST1_TAC o SYM o SPEC `d0:B^2^2`);
      USE_THEN "gf" (SUBST1_TAC o SYM o SPEC `d0:B^2^2`)] THEN
    cbdsl_subst1_tac `sigma_norm_pow G sm n (d0:B^2^2)` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(sf:B^2^2->B^2^2) d0 = group_id G` ASSUME_TAC THENL
   [USE_THEN "sf" (SUBST1_TAC o SYM o SPEC `d0:B^2^2`) THEN
    cbdsl_subst1_tac `(gf:B^2^2->B^2^2) d0` THEN
    ASM_SIMP_TAC[GROUP_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ef:B^2^2->B^2^2) d0 = group_id G` ASSUME_TAC THENL
   [USE_THEN "ef" (SUBST1_TAC o SYM o SPEC `d0:B^2^2`) THEN
    cbdsl_subst1_tac `(yf:B^2^2->B^2^2) d0` THEN
    cbdsl_subst1_tac `(sf:B^2^2->B^2^2) d0` THEN
    USE_THEN "si" SUBST1_TAC THEN cbdsl_group_tac;
    ALL_TAC] THEN
  SUBGOAL_THEN `(d0:B^2^2) IN ua /\ d0 IN ub` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [USE_THEN "ua2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN USE_THEN "ub2" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  (* continuity of the entries and of the determinant of cf(ef d) *)
  SUBGOAL_THEN
   `!i k. 1 <= i /\ i <= 2 /\ 1 <= k /\ k <= 2
          ==> continuous_map (subtopology top ub,tr)
                (\d:B^2^2. ((cf:B^2^2->B^2^2) (ef d))$i$k)`
  (LABEL_TAC "ent") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\d:B^2^2. ((cf:B^2^2->B^2^2) (ef d))$i$k) =
      (\e. (cf e)$i$k) o (ef:B^2^2->B^2^2)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `top:(B^2^2)topology` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "cii" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top ub,tr)
      (\d:B^2^2. ring_matrix_det rl ((cf:B^2^2->B^2^2) (ef d)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\d:B^2^2.
        ring_sub rl
         (ring_mul rl (((cf:B^2^2->B^2^2) (ef d))$1$1)
                      ((cf (ef d))$2$2))
         (ring_mul rl ((cf (ef d))$1$2) ((cf (ef d))$2$1))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `d:B^2^2` THEN
      REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      DISCH_THEN(fun th -> USE_THEN "q1" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[RING_MATRIX_TRACE_DET_2];
      USE_THEN "ent" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
        [FORALL_1_2_2]) THEN
      cbdroot_cont_tac];
    ALL_TAC] THEN
  ABBREV_TAC
   `u1 = {d:B^2^2 | d IN topspace(subtopology top ub) /\
                    ring_matrix_det rl ((cf:B^2^2->B^2^2) (ef d)) IN
                    ring_carrier rl DELETE ring_0 rl}` THEN
  SUBGOAL_THEN `open_in top (u1:B^2^2->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_IN_TRANS_FULL THEN EXISTS_TAC `ub:B^2^2->bool` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "u1" THEN
    MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
    EXISTS_TAC `tr:B topology` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC OPEN_IN_HAUSDORFF_DELETE THEN CONJ_TAC THENL
     [EXPAND_TAC "tr" THEN REWRITE_TAC[HAUSDORFF_SPACE_MTOPOLOGY];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) &&
        rand(concl th) = `ring_carrier (rl:B ring)`)) THEN
      REWRITE_TAC[OPEN_IN_TOPSPACE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:B^2^2.
       d IN u1 <=>
       d IN ub /\
       ~(ring_matrix_det rl ((cf:B^2^2->B^2^2) (ef d)) = ring_0 rl)`
  (fun th ->
    LABEL_TAC "u11" (GEN `d:B^2^2` (fst(EQ_IMP_RULE(SPEC `d:B^2^2` th)))) THEN
    LABEL_TAC "u12" (GEN `d:B^2^2` (snd(EQ_IMP_RULE(SPEC `d:B^2^2` th)))))
  THENL
   [GEN_TAC THEN EXPAND_TAC "u1" THEN
    REWRITE_TAC[IN_ELIM_THM; TOPSPACE_SUBTOPOLOGY; IN_INTER; IN_DELETE;
                RING_MATRIX_DET] THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "q1" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* the points of u1 *)
  SUBGOAL_THEN
   `!d:B^2^2.
       d IN u1
       ==> d IN ub /\ (cf:B^2^2->B^2^2) (ef d) IN group_carrier G /\
           (ginv:B^2^2->A^2^2) (sf d) IN group_carrier gk /\
           (jm:A^2^2->B^2^2) (ginv (sf d)) = sf d`
  (LABEL_TAC "q2") THENL
   [X_GEN_TAC `d:B^2^2` THEN
    DISCH_THEN(fun th ->
      USE_THEN "u11" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    USE_THEN "q1" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[IN_GENERAL_LINEAR_GROUP] THEN
      ASM_SIMP_TAC[FIELD_UNIT; RING_MATRIX_DET];
      ALL_TAC] THEN
    cbdsl_inst "fix" [`(sf:B^2^2->B^2^2) d`] THEN
    DISCH_THEN(X_CHOOSE_THEN `c':A^2^2`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    cbdsl_inst "gi1" [`c':A^2^2`] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (subtopology top u1,top) (yf:B^2^2->B^2^2) /\
    continuous_map (subtopology top u1,top) (sf:B^2^2->B^2^2) /\
    continuous_map (subtopology top u1,top)
      (\d:B^2^2. (cf:B^2^2->B^2^2) (ef d))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(u1:B^2^2->bool) SUBSET ub` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN GEN_TAC THEN
      DISCH_THEN(fun th -> USE_THEN "u11" (MP_TAC o C MATCH_MP th)) THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
      EXISTS_TAC `ub:B^2^2->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
      EXISTS_TAC `ub:B^2^2->bool` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`; `subtopology top (u1:B^2^2->bool)`;
        `\d:B^2^2. (cf:B^2^2->B^2^2) (ef d)`]
       CBDROOT_CONTINUOUS_INTO_GL_FIELD) THEN
      ASM_REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; DIMINDEX_2] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC `d:B^2^2` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        DISCH_THEN(fun th -> USE_THEN "q2" (MP_TAC o C MATCH_MP th)) THEN
        SIMP_TAC[];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY_MONO THEN
        EXISTS_TAC `ub:B^2^2->bool` THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "ent" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`u1:B^2^2->bool`;
    `\d:B^2^2. group_mul G (group_inv G ((yf:B^2^2->B^2^2) d))
                           ((cf:B^2^2->B^2^2) (ef d))`;
    `\d:B^2^2. (ginv:B^2^2->A^2^2) ((sf:B^2^2->B^2^2) d)`] THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "u12" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  CONJ_TAC THENL [cbdsl_gcont_tac; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\d:B^2^2. (ginv:B^2^2->A^2^2) ((sf:B^2^2->B^2^2) d)) = ginv o sf`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `subtopology top (IMAGE (jm:A^2^2->B^2^2) (group_carrier gk))` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY; IN_INTER;
                IN_IMAGE] THEN
    X_GEN_TAC `d:B^2^2` THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(fun th ->
      USE_THEN "q2" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    EXISTS_TAC `(ginv:B^2^2->A^2^2) ((sf:B^2^2->B^2^2) d)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [cbdsl_subst1_tac `(yf:B^2^2->B^2^2) d0` THEN
    cbdsl_subst1_tac `(ef:B^2^2->B^2^2) d0` THEN
    FIRST_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = `(cf:B^2^2->B^2^2) (group_id G)`)) THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[GROUP_INV_ID; GROUP_MUL_LID; GROUP_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [cbdsl_subst1_tac `(sf:B^2^2->B^2^2) d0` THEN
    USE_THEN "ji" (SUBST1_TAC o SYM) THEN
    USE_THEN "gi1" MATCH_MP_TAC THEN REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  X_GEN_TAC `d:B^2^2` THEN
  DISCH_THEN(fun th -> USE_THEN "q2" (STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
  USE_THEN "q1" (fun th -> FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP th)) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_MUL; GROUP_INV]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `group_mul gk ((ginv:B^2^2->A^2^2) ((sf:B^2^2->B^2^2) d)) c0 =
      group_mul gk c0 (ginv (sf d))`
    ASSUME_TAC THENL
     [W(fun g -> MATCH_MP_TAC(CONJUNCT2
         (REWRITE_RULE[group_monomorphism] (cbdsl_pair_el 13 g)))) THEN
      ASM_SIMP_TAC[GROUP_MUL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`gk:(A^2^2)group`; `c0:A^2^2`;
      `(ginv:B^2^2->A^2^2) ((sf:B^2^2->B^2^2) d)`]
     CBDOI_IN_GROUP_CENTRALIZER_SING) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "cm0" (fun th ->
    MP_TAC(SPECL
     [`(cf:B^2^2->B^2^2) (ef (d:B^2^2))`;
      `group_mul G ((sf:B^2^2->B^2^2) d) d0`] (REWRITE_RULE[] th))) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`G:(B^2^2)group`; `sm:B^2^2->B^2^2`; `d0:B^2^2`; `d:B^2^2`;
    `(yf:B^2^2->B^2^2) d`; `(sf:B^2^2->B^2^2) d`;
    `(cf:B^2^2->B^2^2) (ef (d:B^2^2))`] CBDSL_REGULAR_POINT_CHART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The regular slice chart (S5 of the design study): the averaging maps of   *)
(* degree 2 and 3 in CBDSL_REGULAR_SLICE_GEN.                                *)
(* ------------------------------------------------------------------------- *)

let REGULAR_SLICE_CHART = prove
 (`!(rk:A ring) (fk:A->real) (rl:B ring) (fl:B->real) (j:A->B) (s:B->B) (n:num)
     (d0:B^2^2) (c0:A^2^2) (r:real).
   local_cyclic_pair (rk,fk) (rl,fl) j s n /\ (n = 2 \/ n = 3) /\ d0 IN
       group_carrier(general_linear_group rl:(B^2^2)group) /\ c0 IN
       group_carrier(general_linear_group rk:(A^2^2)group) /\
       gl2_regular_semisimple rk (c0) /\
   sigma_norm_pow (general_linear_group rl:(B^2^2)group) (ring_matrix_map
       s:B^2^2->B^2^2) n (d0) = (ring_matrix_map j:A^2^2->B^2^2) c0 /\ &0 < r
       /\ r < fl(ring_of_num rl n) pow 2 /\ (?c. c IN ring_carrier rl /\ fl c =
       r)
   ==> ?u1 b t. open_in (general_linear_topology rl
       (mtopology(absolute_value_metric rl fl)):(B^2^2)topology) u1 /\ d0 IN u1
       /\
                continuous_map (subtopology (general_linear_topology rl
                    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
                    u1,(general_linear_topology rl
                    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology))
                    b /\
                continuous_map (subtopology (general_linear_topology rl
                    (mtopology(absolute_value_metric rl fl)):(B^2^2)topology)
                    u1,(general_linear_topology rk
                    (mtopology(absolute_value_metric rk fk)):(A^2^2)topology))
                    t /\
                b d0 = group_id (general_linear_group rl:(B^2^2)group) /\ t d0
                    = group_id (general_linear_group rk:(A^2^2)group) /\
                !d. d IN u1
                    ==> b d IN group_carrier(general_linear_group
                        rl:(B^2^2)group) /\ t d IN group_centralizer
                        (general_linear_group rk:(A^2^2)group) {c0} /\
                        (ring_matrix_map j:A^2^2->B^2^2) (t d) IN
                            gl2_unipotent_tube (rl,fl) (r) /\
                        d = group_mul (general_linear_group rl:(B^2^2)group) (b
                            d)
                              (group_mul (general_linear_group rl:(B^2^2)group)
                                  (group_mul (general_linear_group
                                  rl:(B^2^2)group) ((ring_matrix_map
                                  j:A^2^2->B^2^2) (t d)) d0)
                                 (group_inv (general_linear_group
                                     rl:(B^2^2)group) ((ring_matrix_map
                                     s:B^2^2->B^2^2) (b d))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_PAIR) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CBDSL_HOM o check (fun th ->
    can (term_match [] `group_homomorphism (G:(B^2^2)group,G) f`)
        (concl th))) THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`]
    CBDROOT_LOCAL_FIELD_ABSOLUTE_VALUE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`; `n:num`; `r:real`]
    CBDROOT_LAMBDA) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN
  (* the scalar 1/n *)
  SUBGOAL_THEN
   `ring_inv rl (ring_of_num rl n:B) IN ring_carrier rl /\
    ring_mul rl (ring_of_num rl n) (ring_inv rl (ring_of_num rl n:B)) =
    ring_1 rl /\
    (s:B->B) (ring_inv rl (ring_of_num rl n)) =
    ring_inv rl (ring_of_num rl n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_OF_NUM; FIELD_MUL_RINV] THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_INV) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_of_num rl n:B`) THEN
    ASM_SIMP_TAC[FIELD_UNIT; RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`rl:B ring`; `rl:B ring`; `s:B->B`]
      RING_HOMOMORPHISM_RING_OF_NUM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `ci:B = ring_inv rl (ring_of_num rl n)` THEN
  cbdsl_asm_tac(ISPECL
   [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
    `s:B->B`; `n:num`; `d0:B^2^2`; `c0:A^2^2`] CBDSL_REGULAR_SETUP) THEN
  DISCH_THEN(fun th ->
    let hs = CONJUNCTS th in
    ASSUME_TAC(el 0 hs) THEN LABEL_TAC "stab" (el 4 hs)) THEN
  SUBGOAL_THEN
   `!e:B^2^2.
       e IN group_carrier(general_linear_group rl)
       ==> ring_matrix rl e /\ ring_matrix rl (ring_matrix_map (s:B->B) e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_map (s:B->B) (e:B^2^2) IN
      group_carrier(general_linear_group rl)`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN SIMP_TAC[IN_GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix rl (ring_matrix_map (j:A->B) (c0:A^2^2):B^2^2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* what the hypotheses on e give, in matrix form *)
  SUBGOAL_THEN
   `!e:B^2^2.
       e IN group_carrier(general_linear_group rl) /\
       group_mul (general_linear_group rl) e (ring_matrix_map j c0) =
       group_mul (general_linear_group rl) (ring_matrix_map (j:A->B) c0) e
       ==> ring_matrix rl e /\ ring_matrix rl (ring_matrix_map (s:B->B) e) /\
           ring_matrix_mul rl e (ring_matrix_map (j:A->B) (c0:A^2^2)) =
           ring_matrix_mul rl (ring_matrix_map j c0) e /\
           ring_matrix_mul rl (ring_matrix_map j c0)
             (ring_matrix_mul rl e (ring_matrix_map s e)) =
           ring_matrix_mul rl (ring_matrix_mul rl e (ring_matrix_map s e))
             (ring_matrix_map j c0)`
  (LABEL_TAC "em") THENL
   [X_GEN_TAC `e:B^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM CBDSL_GL_OPS] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC GROUP_COMMUTES_MUL THEN
    ASM_SIMP_TAC[] THEN
    TRY(USE_THEN "stab" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THENL
   [MATCH_MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `2`; `d0:B^2^2`; `c0:A^2^2`; `r:real`;
      `\e:B^2^2.
          ring_matrix_mul rl (ring_matrix_scalar rl (ci:B))
           (ring_matrix_add rl (ring_matrix_1 rl) e)`]
     CBDSL_REGULAR_SLICE_GEN) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `e:B^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[RING_MATRIX_MUL] THEN
      cbdsl_inst "em" [`e:B^2^2`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                     `ring_matrix_map (s:B->B):B^2^2->B^2^2`;
                     `e:B^2^2`] CBDSL_SIGMA_NORM_POW_2_3) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SYM o CONJUNCT1) THEN
      REWRITE_TAC[CBDSL_GL_OPS] THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`rl:B ring`; `s:B->B`; `ci:B`; `e:B^2^2`; `ring_matrix_1 rl:B^2^2`;
          `e:B^2^2`] CBDSL_HILBERT90_2) THEN
        ASM_SIMP_TAC[RING_MATRIX_1; RING_MATRIX_MUL_RID; RING_MATRIX_MUL];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDSL_COMMUTES_AVERAGE THEN
        ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`;
        `general_linear_topology rl
          (mtopology(absolute_value_metric rl (fl:B->real))):
         (B^2^2)topology`;
        `ci:B`; `\e:B^2^2. e`]
       (INST_TYPE [`:B`,`:A`; `:B^2^2`,`:B`] CBDSL_CONTINUOUS_AVERAGE)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`rl:B ring`; `fl:B->real`] CBDROOT_CONTINUOUS_GL2) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
      REWRITE_TAC[CBDSL_GL_OPS] THEN
      MATCH_MP_TAC(CONJUNCT1 CBDSL_AVERAGE_ONE) THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC(ISPECL
     [`rk:A ring`; `fk:A->real`; `rl:B ring`; `fl:B->real`; `j:A->B`;
      `s:B->B`; `3`; `d0:B^2^2`; `c0:A^2^2`; `r:real`;
      `\e:B^2^2.
          ring_matrix_mul rl (ring_matrix_scalar rl (ci:B))
           (ring_matrix_add rl (ring_matrix_1 rl)
             (ring_matrix_add rl e
               (group_mul (general_linear_group rl) e
                 (ring_matrix_map (s:B->B) e))))`]
     CBDSL_REGULAR_SLICE_GEN) THEN
    ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `e:B^2^2` THEN STRIP_TAC THEN
      REWRITE_TAC[RING_MATRIX_MUL; CBDSL_GL_OPS] THEN
      cbdsl_inst "em" [`e:B^2^2`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`general_linear_group rl:(B^2^2)group`;
                     `ring_matrix_map (s:B->B):B^2^2->B^2^2`;
                     `e:B^2^2`] CBDSL_SIGMA_NORM_POW_2_3) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SYM o CONJUNCT2) THEN
      REWRITE_TAC[CBDSL_GL_OPS] THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`rl:B ring`; `s:B->B`; `ci:B`; `e:B^2^2`; `ring_matrix_1 rl:B^2^2`;
          `e:B^2^2`;
          `ring_matrix_mul rl (e:B^2^2) (ring_matrix_map (s:B->B) e)`]
         CBDSL_HILBERT90_3) THEN
        ASM_SIMP_TAC[RING_MATRIX_1; RING_MATRIX_MUL_RID; RING_MATRIX_MUL;
                     RING_MATRIX_ADD];
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC CBDSL_COMMUTES_AVERAGE THEN
        ASM_SIMP_TAC[RING_MATRIX_ADD; RING_MATRIX_MUL] THEN
        MATCH_MP_TAC CBDSL_COMMUTES_ADD THEN
        ASM_REWRITE_TAC[RING_MATRIX_MUL]];
      MP_TAC(ISPECL
       [`rl:B ring`; `fl:B->real`;
        `general_linear_topology rl
          (mtopology(absolute_value_metric rl (fl:B->real))):
         (B^2^2)topology`;
        `ci:B`;
        `\e:B^2^2.
            ring_matrix_add rl e
             (group_mul (general_linear_group rl) e
               (ring_matrix_map (s:B->B) e))`]
       (INST_TYPE [`:B`,`:A`; `:B^2^2`,`:B`] CBDSL_CONTINUOUS_AVERAGE)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:B^2^2` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_MATRIX_ADD THEN
        ASM_SIMP_TAC[CBDSL_GL_OPS; RING_MATRIX_MUL];
        MP_TAC(ISPECL
         [`rl:B ring`; `fl:B->real`;
          `general_linear_topology rl
            (mtopology(absolute_value_metric rl (fl:B->real))):
           (B^2^2)topology`;
          `\e:B^2^2. e`;
          `\e:B^2^2. group_mul (general_linear_group rl) e
                       (ring_matrix_map (s:B->B) e)`]
         (INST_TYPE [`:B`,`:A`; `:B^2^2`,`:B`]
            CBDSL_CONTINUOUS_ENTRY_ADD)) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
        MATCH_MP_TAC CBDSL_CONTINUOUS_ENTRY THEN ASM_REWRITE_TAC[] THEN
        cbdsl_gcont_tac];
      ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_LID] THEN
      REWRITE_TAC[CBDSL_GL_OPS] THEN
      MATCH_MP_TAC(CONJUNCT2 CBDSL_AVERAGE_ONE) THEN ASM_REWRITE_TAC[]]]);;

the_interface := cbd_bad_slice_saved_interface;;
type_invention_error := cbd_bad_slice_saved_tie;;
