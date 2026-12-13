(* ========================================================================= *)
(* The reductions of a simple type at an odd prime with rational character.  *)
(*                                                                           *)
(* MG_S_PROP_D: for an odd prime q, a simple type wt (an irreducible module  *)
(* of GL2(Z/q) that occurs once in the complex functions on the ordered      *)
(* pairs of distinct lines of (Z/q)^2 and is not trivial) whose character    *)
(* has rational values has one of three kinds of line reductions, each for   *)
(* every discrete valuation ring inside the complex numbers of the residue   *)
(* characteristic named: in characteristic 2, for the rings that hold i,     *)
(* without twist; in characteristic 3, for the rings that hold a primitive   *)
(* cube root of unity, without twist; in characteristic 3 with the twist by  *)
(* the quadratic character of the determinant.                               *)
(*                                                                           *)
(* The proof: the pairs of lines are a transitive set with the diagonal      *)
(* matrices as the stabilizer of the base pair, so the vectors of wt fixed   *)
(* by the diagonal matrices are a line (GROUP_ACTION_FUNCTIONS_ONCE_FIXED_   *)
(* LINE), spanned by a function v with value 1 at the base pair; with the    *)
(* evaluation at the base pair as linear form, wt is a module to which       *)
(* GL2_TYPE_LINE_REDUCTION applies; its reductions are converted into the    *)
(* form mgs_line_reduction, mgs_line_reduction_tw for the ring of the        *)
(* elements of os.                                                           *)
(*                                                                           *)
(* Loading. The first needs line brings the definitions (mgs_simple_type,    *)
(* mgs_res_ring, mgs_line_reduction, mgs_line_reduction_tw and the notions   *)
(* under them), the last one GL2_TYPE_LINE_REDUCTION with the files under    *)
(* it. The calls of prioritize after the first line and the line of          *)
(* Library/mat2_algebra.ml are there so that in a fresh load every file      *)
(* starts under the order of the numeral priorities under which a fresh load *)
(* of the first of these lines that reads it starts it.                      *)
(* type_invention_error is off for the needs lines and on for the text of    *)
(* this file, which is read under prioritize_num with every numeral typed;   *)
(* the interface and the flag are restored at the end.                       *)
(* ========================================================================= *)

let mg_s_propd_saved_invention = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_defs.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
needs "Library/mat2_algebra.ml";;
type_invention_error := false;;
needs "FLT/gl2_torus_types.ml";;

let mg_s_propd_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A reduction of a lattice of the module wt over the ring of the elements   *)
(* of os, in the sense of group_lattice_reduction, is one in the sense of    *)
(* mgs_lattice_reduction.                                                    *)
(* ------------------------------------------------------------------------- *)

let MGS_LATTICE_REDUCTION_OF_GROUP = prove
 (`!m (xs:P->bool) (a:int^2^2->P->P) os (kf:K ring) (pl:complex->K) wt
    (vm:B group#(K->B->B)) ra.
        os subring_of complex_ring /\
        wt subgroup_of
        FST(product_module xs (\x:P. ring_module complex_ring)) /\
        group_lattice_reduction (subring_generated complex_ring os)
          (\x:complex. x) complex_ring kf pl
          (general_linear_group (integer_mod_ring m))
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs) vm ra
        ==> mgs_lattice_reduction m xs a os kf pl wt vm ra`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[group_lattice_reduction; mgs_lattice_reduction; FST; SND;
              RESTRICT_SCALARS_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`FST(product_module (xs:P->bool) (\x:P. ring_module complex_ring))`;
    `la:(P->complex)->bool`; `wt:(P->complex)->bool`]
   SUBGROUP_GENERATED_IDEMPOT_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `submodule (subring_generated complex_ring os)
     (subgroup_generated
       (FST(product_module (xs:P->bool) (\x:P. ring_module complex_ring)))
       wt,
      SND(product_module xs (\x:P. ring_module complex_ring))) la` THEN
  GEN_REWRITE_TAC (RAND_CONV o RATOR_CONV o RAND_CONV) [GSYM PAIR] THEN
  REWRITE_TAC[submodule] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED_REV THEN
  EXISTS_TAC `wt:(P->complex)->bool` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The pairs of lines. The base pair is the pair of the lines of (1,0) and   *)
(* of (0,1); the group is transitive on the pairs, and the stabilizer of the *)
(* base pair is the group of the diagonal matrices.                          *)
(* ------------------------------------------------------------------------- *)

let MGS_PAIRS_BASE_LINES = prove
 (`!q. prime q
       ==> ml_line_pairs_base q =
           (ring_vector_line (integer_mod_ring q)
              (ring_vector_basis (integer_mod_ring q) 1),
            ring_vector_line (integer_mod_ring q)
              (lambda i. if i = 1 then ring_0 (integer_mod_ring q)
                         else ring_1 (integer_mod_ring q)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `field (integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{v:int^2 | ring_vector (integer_mod_ring q) v /\
               v$2 = ring_0 (integer_mod_ring q)} =
    ring_vector_line (integer_mod_ring q)
      (ring_vector_basis (integer_mod_ring q) 1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`q:num`;
      `\i:num. if i = 1 then ring_1 (integer_mod_ring q)
               else ring_0 (integer_mod_ring q)`] MLSHAP_LINE1_SPAN) THEN
    ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL; ARITH] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ring_vector_line; ring_vector_basis; SIMPLE_IMAGE] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `c:int` THEN
    SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_1_2; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[ml_line_pairs_base; PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_OF_INT_0; RING_OF_INT_1;
              RING_OF_INT_NEG; ring_vector_basis] THEN
  SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1; RING_NEG;
           RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID; RING_ADD_LZERO;
           RING_ADD_RZERO]);;

let MGS_PAIRS_TRANSITIVE = prove
 (`!q p. prime q /\ p IN ml_line_pairs q
         ==> ?gm. gm IN group_carrier
                          (general_linear_group (integer_mod_ring q)) /\
                  mgs_pairs_act q gm (ml_line_pairs_base q) = p`,
  let fq = `integer_mod_ring q` in
  let la = INST_TYPE [`:2`,`:N`] (ISPEC fq GL2_LINES_ACTION) in
  let lclo = el 0 (CONJUNCTS la) and lmul = el 1 (CONJUNCTS la)
  and lrinv = el 3 (CONJUNCTS la)
  and inf =
   `ring_vector_line (integer_mod_ring q)
      (ring_vector_basis (integer_mod_ring q) 1:int^2)`
  and l01 =
   `ring_vector_line (integer_mod_ring q)
      ((lambda i. if i = 1 then ring_0 (integer_mod_ring q)
                  else ring_1 (integer_mod_ring q)):int^2)`
  and r1 = `gl2_line_matrix (integer_mod_ring q) (L1:int^2->bool)`
  and ut =
   `ring_mat2 (ring_1 (integer_mod_ring q)) z
              (ring_0 (integer_mod_ring q))
              (ring_1 (integer_mod_ring q)):int^2^2`
  and gt = `general_linear_group (integer_mod_ring q):(int^2^2)group` in
  let inl x = mk_comb(mk_comb(
     `(IN):(int^2->bool)->((int^2->bool)->bool)->bool`,x),
     `ring_lines (integer_mod_ring q):(int^2->bool)->bool`)
  and ing x = mk_comb(mk_comb(`(IN):int^2^2->(int^2^2->bool)->bool`,x),
     mk_comb(`group_carrier:(int^2^2)group->int^2^2->bool`,gt))
  and ginv x = mk_comb(mk_comb(
     `group_inv:(int^2^2)group->int^2^2->int^2^2`,gt),x)
  and gmul x y = list_mk_comb(
     `group_mul:(int^2^2)group->int^2^2->int^2^2->int^2^2`,[gt;x;y]) in
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`L1:int^2->bool`; `L2:int^2->bool`] THEN
  REWRITE_TAC[ml_line_pairs; IN_ELIM_THM; FST; SND;
              CUSPIDAL_PROJLINE_RING_LINES] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[MGS_PAIRS_BASE_LINES] THEN
  REWRITE_TAC[mgs_pairs_act; FST; SND; PAIR_EQ] THEN
  SUBGOAL_THEN (mk_conj(inl inf,inl l01)) STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_LINES_2_CASES] THEN DISJ2_TAC THEN
    EXISTS_TAC `ring_0 (integer_mod_ring q)` THEN REWRITE_TAC[RING_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [fq; `L1:int^2->bool`] GL2_LINE_MATRIX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN (ing (ginv r1)) ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV]; ALL_TAC] THEN
  MP_TAC(ISPECL [ginv r1; `L2:int^2->bool`] lclo) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_LINES_2_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `z:int` STRIP_ASSUME_TAC)) THENL
   [MP_TAC(ISPECL [r1; `L2:int^2->bool`] lrinv) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [r1; `L2:int^2->bool`] lrinv) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN (ing ut) ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_AFFINE; RING_UNIT_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [fq; `ring_1 (integer_mod_ring q)`; `z:int`]
    RING_MAT2_AFFINE_ACTION) THEN
  ASM_REWRITE_TAC[RING_UNIT_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `ring_0 (integer_mod_ring q)`)) THEN
  ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RZERO; RING_ADD_LZERO] THEN
  DISCH_TAC THEN EXISTS_TAC (gmul r1 ut) THEN
  ASM_SIMP_TAC[GROUP_MUL; lmul]);;

let MGS_PAIRS_STABILIZER = prove
 (`!q gm. prime q /\
          gm IN group_carrier(general_linear_group (integer_mod_ring q))
          ==> (mgs_pairs_act q gm (ml_line_pairs_base q) =
               ml_line_pairs_base q <=>
               ?a d. ring_unit (integer_mod_ring q) a /\
                     ring_unit (integer_mod_ring q) d /\
                     gm = ring_mat2 a (ring_0 (integer_mod_ring q))
                                      (ring_0 (integer_mod_ring q)) d)`,
  let fq = `integer_mod_ring q` in
  let facts =
    SUBGOAL_THEN
     `(a:int) IN ring_carrier (integer_mod_ring q) /\
      d IN ring_carrier (integer_mod_ring q) /\
      ~(d = ring_0 (integer_mod_ring q))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
      UNDISCH_TAC `ring_unit (integer_mod_ring q) d` THEN
      ASM_SIMP_TAC[FIELD_UNIT];
      ALL_TAC]
  and img =
    ASM_SIMP_TAC[IMAGE_RING_MAT2_VECTOR_LINE; RING_0; RING_1;
                 RING_MUL_RZERO; RING_MUL_LZERO; RING_MUL_RID;
                 RING_ADD_LZERO; RING_ADD_RZERO] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_NONTRIVIAL) THEN
  ASM_SIMP_TAC[MGS_PAIRS_BASE_LINES] THEN
  REWRITE_TAC[mgs_pairs_act; FST; SND; PAIR_EQ] THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "l2")) THEN
    MP_TAC(ISPECL [fq; `gm:int^2^2`] GL2_FIXING_INFINITY_UPPER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `t:int`
     (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC))) THEN
    facts THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `d:int`] THEN
    ASM_REWRITE_TAC[RING_MAT2_EQ] THEN
    REMOVE_THEN "l2" MP_TAC THEN ASM_REWRITE_TAC[] THEN img THEN
    MP_TAC(ISPECL
     [fq; `t:int`; `d:int`; `ring_0 (integer_mod_ring q)`;
      `ring_1 (integer_mod_ring q)`] RING_VECTOR_LINE_2_EQ) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_RID; RING_MUL_LZERO];
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `d:int`
      STRIP_ASSUME_TAC)) THEN
    facts THEN
    ASM_SIMP_TAC[GL2_UPPER_FIXES_INFINITY; RING_0] THEN img THEN
    MP_TAC(ISPECL
     [fq; `ring_0 (integer_mod_ring q)`; `d:int`;
      `ring_0 (integer_mod_ring q)`; `ring_1 (integer_mod_ring q)`]
     RING_VECTOR_LINE_2_EQ) THEN
    ASM_SIMP_TAC[RING_0; RING_1; RING_MUL_LZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The pairs as a set with an action of the group, the functions on them as  *)
(* a module; the diagonal matrices and their inverses fix the base pair, the *)
(* inverses of the scalar matrices fix every pair.                           *)
(* ------------------------------------------------------------------------- *)

let MGS_PAIRS_FACTS = prove
 (`!q (k:A ring).
        prime q
        ==> FINITE(ml_line_pairs q) /\
            ml_line_pairs_base q IN ml_line_pairs q /\
            group_action (general_linear_group (integer_mod_ring q))
                         (ml_line_pairs q) (mgs_pairs_act q) /\
            (!gm (f:(int^2->bool)#(int^2->bool)->A).
                 gm IN group_carrier
                        (general_linear_group (integer_mod_ring q))
                 ==> mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q) gm f =
                     RESTRICTION (ml_line_pairs q)
                      (\x. f (mgs_pairs_act q
                               (group_inv
                                 (general_linear_group (integer_mod_ring q))
                                 gm) x))) /\
            group_module k (general_linear_group (integer_mod_ring q))
              (product_module (ml_line_pairs q)
                 (\pr:(int^2->bool)#(int^2->bool). ring_module k))
              (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))`,
  let gt = `general_linear_group (integer_mod_ring q):(int^2^2)group` in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_action (general_linear_group (integer_mod_ring q))
                 (ml_line_pairs q) (mgs_pairs_act q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `k:A ring`; gt; `\x:int^2^2. x`]
      MLSHAP_PAIRS_GROUP_ACTION) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM_ID] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[mgs_pairs_act];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[MLSHAP_PAIRS_BASE_IN] THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(cuspidal_projline q) CROSS (cuspidal_projline q)` THEN
    ASM_SIMP_TAC[FINITE_CROSS; CUSPIDAL_PROJLINE_FINITE] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; ml_line_pairs;
                IN_ELIM_THM; FST; SND] THEN
    SIMP_TAC[];
    REWRITE_TAC[mgs_fun_act; el 2 (CONJUNCTS GENERAL_LINEAR_GROUP)];
    STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; gt; `ml_line_pairs q`; `mgs_pairs_act q`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
       int^2^2->((int^2->bool)#(int^2->bool)->A)->
       ((int^2->bool)#(int^2->bool)->A)`]
     GROUP_MODULE_PERMUTATION_FUNCTIONS) THEN
    ASM_REWRITE_TAC[]]);;

let MGS_PAIRS_DIAGONAL_FIXED = prove
 (`!q a d.
        prime q /\ ring_unit (integer_mod_ring q) a /\
        ring_unit (integer_mod_ring q) d
        ==> ring_mat2 a (ring_0 (integer_mod_ring q))
                        (ring_0 (integer_mod_ring q)) d IN
            group_carrier(general_linear_group (integer_mod_ring q)) /\
            mgs_pairs_act q
              (ring_mat2 a (ring_0 (integer_mod_ring q))
                           (ring_0 (integer_mod_ring q)) d)
              (ml_line_pairs_base q) = ml_line_pairs_base q /\
            mgs_pairs_act q
              (group_inv (general_linear_group (integer_mod_ring q))
                (ring_mat2 a (ring_0 (integer_mod_ring q))
                             (ring_0 (integer_mod_ring q)) d))
              (ml_line_pairs_base q) = ml_line_pairs_base q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    DISCH_TAC THEN ASM_SIMP_TAC[MGS_PAIRS_STABILIZER] THEN
    MAP_EVERY EXISTS_TAC [`a:int`; `d:int`] THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `ml_line_pairs q`; `mgs_pairs_act q`;
      `ring_mat2 a (ring_0 (integer_mod_ring q))
                   (ring_0 (integer_mod_ring q)) d:int^2^2`;
      `ml_line_pairs_base q`] GROUP_ACTION_LINV) THEN
    ASM_SIMP_TAC[MGS_PAIRS_FACTS]]);;

let MGS_PAIRS_SCALAR_FIXED = prove
 (`!q c p.
        prime q /\ ring_unit (integer_mod_ring q) c /\ p IN ml_line_pairs q
        ==> ring_mat2 c (ring_0 (integer_mod_ring q))
                        (ring_0 (integer_mod_ring q)) c IN
            group_carrier(general_linear_group (integer_mod_ring q)) /\
            mgs_pairs_act q
              (group_inv (general_linear_group (integer_mod_ring q))
                (ring_mat2 c (ring_0 (integer_mod_ring q))
                             (ring_0 (integer_mod_ring q)) c)) p = p`,
  let sc =
   `ring_mat2 c (ring_0 (integer_mod_ring q))
                (ring_0 (integer_mod_ring q)) c:int^2^2`
  and pt = `(L1:int^2->bool,L2:int^2->bool)` in
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`L1:int^2->bool`; `L2:int^2->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `field (integer_mod_ring q)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING]; ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(mk_comb(`(IN):int^2^2->(int^2^2->bool)->bool`,sc),
     `group_carrier(general_linear_group (integer_mod_ring q):
                    (int^2^2)group)`))
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`mgs_pairs_act q`,[sc; pt]),pt))
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(L1:int^2->bool,L2:int^2->bool) IN ml_line_pairs q` THEN
    REWRITE_TAC[ml_line_pairs; IN_ELIM_THM; FST; SND;
                CUSPIDAL_PROJLINE_RING_LINES; mgs_pairs_act; PAIR_EQ] THEN
    REWRITE_TAC[GSYM RING_MATRIX_SCALAR_EQ_MAT2] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_SCALAR_FIXES_LINES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `ml_line_pairs q`; `mgs_pairs_act q`; sc; pt] GROUP_ACTION_LINV) THEN
  ASM_SIMP_TAC[MGS_PAIRS_FACTS]);;

(* A rational complex number as a quotient of images of integers.            *)

let RATIONAL_COMPLEX_RING_OF_INT = prove
 (`!r. rational r
       ==> ?ia ib. ~(ib = &0) /\
                   ring_mul complex_ring (ring_of_int complex_ring ib)
                                         (Cx r) =
                   ring_of_int complex_ring ia`,
  GEN_TAC THEN REWRITE_TAC[rational] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:real` (X_CHOOSE_THEN `n:real`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`int_of_real m`; `int_of_real n`] THEN
  REWRITE_TAC[COMPLEX_RING_OF_INT; COMPLEX_RING_CLAUSES; int_eq;
              int_of_num_th] THEN
  ASM_SIMP_TAC[REAL_OF_INT_OF_REAL; GSYM CX_MUL; CX_INJ; REAL_DIV_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* A simple type with rational character is a module of the kind of          *)
(* gl2_spherical_type: v is the function of wt fixed by the diagonal         *)
(* matrices with value 1 at the base pair, lam the evaluation at the base    *)
(* pair.                                                                     *)
(* ------------------------------------------------------------------------- *)

let MGS_TYPE_SPHERICAL = prove
 (`!q wt.
        prime q /\ ~(q = 2) /\ mgs_simple_type q wt /\
        (!s. s IN group_carrier(general_linear_group (integer_mod_ring q))
             ==> ?r. rational r /\
                     group_character complex_ring
                       (general_linear_group (integer_mod_ring q))
                       (subgroup_generated
                         (FST(product_module (ml_line_pairs q)
                           (\pr:(int^2->bool)#(int^2->bool).
                               ring_module complex_ring))) wt,
                        SND(product_module (ml_line_pairs q)
                           (\pr:(int^2->bool)#(int^2->bool).
                               ring_module complex_ring)))
                       (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
                       s = Cx r)
        ==> ?v lam. gl2_spherical_type q complex_ring
                      (subgroup_generated
                        (FST(product_module (ml_line_pairs q)
                          (\pr:(int^2->bool)#(int^2->bool).
                              ring_module complex_ring))) wt,
                       SND(product_module (ml_line_pairs q)
                          (\pr:(int^2->bool)#(int^2->bool).
                              ring_module complex_ring)))
                      (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
                      v lam`,
  let gt = `general_linear_group (integer_mod_ring q):(int^2^2)group`
  and xs = `ml_line_pairs q` and x0 = `ml_line_pairs_base q`
  and paq = `mgs_pairs_act q`
  and pm =
   `product_module (ml_line_pairs q)
      (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`
  and actp =
   `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
    int^2^2->((int^2->bool)#(int^2->bool)->complex)->
    ((int^2->bool)#(int^2->bool)->complex)`
  and wtt = `wt:((int^2->bool)#(int^2->bool)->complex)->bool` in
  let fpm = mk_icomb(`FST:A#B->A`,pm) and spm = mk_icomb(`SND:A#B->B`,pm) in
  let pf = MATCH_MP (ISPECL [`q:num`; `complex_ring`] MGS_PAIRS_FACTS)
                    (ASSUME `prime q`) in
  let pform = el 3 (CONJUNCTS pf) and pmod = el 4 (CONJUNCTS pf) in
  let pclo = el 1 (CONJUNCTS(gl2ts_action pmod)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "rat")))) THEN
  REWRITE_TAC[mgs_simple_type] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "once") (LABEL_TAC "nt")))) THEN
  MAP_EVERY ASSUME_TAC
   [el 0 (CONJUNCTS pf); el 1 (CONJUNCTS pf); el 2 (CONJUNCTS pf); pmod] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  SUBGOAL_THEN
   `field (integer_mod_ring q) /\
    FINITE(ring_carrier(integer_mod_ring q))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; FINITE_INTEGER_MOD_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_comb(`FINITE:(int^2^2->bool)->bool`,
      mk_comb(`group_carrier:(int^2^2)group->int^2^2->bool`,gt)))
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  FIRST_ASSUM(LABEL_TAC "wsub" o CONJUNCT1 o
    REWRITE_RULE[subgroup_of; SUBSET]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [irreducible_group_module]) THEN
  REWRITE_TAC[FST; TRIVIAL_GROUP_SUBGROUP_GENERATED_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  SUBGOAL_THEN
   (mk_exists(`y:(int^2->bool)#(int^2->bool)->complex`,
      mk_conj(mk_comb(mk_comb(
        `(IN):((int^2->bool)#(int^2->bool)->complex)->
              (((int^2->bool)#(int^2->bool)->complex)->bool)->bool`,
        `y:(int^2->bool)#(int^2->bool)->complex`),wtt),
       mk_neg(mk_eq(`y:(int^2->bool)#(int^2->bool)->complex`,
                    mk_icomb(`group_id:A group->A`,fpm))))))
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj
     [mk_icomb(mk_icomb(`module:A ring->B group#(A->B->B)->bool`,
                        `complex_ring`),pm);
      mk_icomb(mk_icomb(
        `finitely_generated_module:A ring->B group#(A->B->B)->bool`,
        `complex_ring`),pm);
      list_mk_icomb "submodule" [`complex_ring`; pm; wtt]])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_module]);
      ASM_SIMP_TAC[PERMUTATION_MODULE_FREE; FINITELY_GENERATED_FREE_MODULE];
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_submodule])];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(list_mk_icomb "module_span" [`complex_ring`; pm; wtt],wtt))
  ASSUME_TAC THENL [ASM_SIMP_TAC[MODULE_SPAN_EQ_SELF]; ALL_TAC] THEN
  MP_TAC(ISPECL [`complex_ring`; gt; xs; paq; actp; x0; wtt]
    GROUP_ACTION_FUNCTIONS_ONCE_FIXED_LINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; RING_CHAR_COMPLEX_RING; pform] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
      MATCH_MP_TAC MGS_PAIRS_TRANSITIVE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC
       `e:((int^2->bool)#(int^2->bool)->complex)->
          ((int^2->bool)#(int^2->bool)->complex)` THEN
      DISCH_TAC THEN REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      USE_THEN "once" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(int^2->bool)#(int^2->bool)->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "vst")
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vline"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`v:(int^2->bool)#(int^2->bool)->complex`;
    `\f:(int^2->bool)#(int^2->bool)->complex. f (ml_line_pairs_base q)`] THEN
  REWRITE_TAC[gl2_spherical_type; FST; SND] THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  RING_CHAR_COMPLEX_RING] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITELY_GENERATED_MODULE_FINITE_BASIS_GEN THEN
    REWRITE_TAC[FIELD_COMPLEX_RING] THEN CONJ_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [group_module]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`complex_ring`; mk_pair(fpm,spm); wtt]
      FINITELY_GENERATED_SUBMODULE_GENERATED_FIELD) THEN
    REWRITE_TAC[submodule_generated] THEN REWRITE_TAC[PAIR] THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THENL
   [MAP_EVERY X_GEN_TAC
     [`c:int`; `x:(int^2->bool)#(int^2->bool)->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_mat2 c (ring_0 (integer_mod_ring q))
                  (ring_0 (integer_mod_ring q)) c IN
      group_carrier(general_linear_group (integer_mod_ring q))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_MAT2_UPPER; RING_0];
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [xs; `complex_ring`] PERMUTATION_MODULE_EQ) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC pclo THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[pform; RESTRICTION_DEFINED; MGS_PAIRS_SCALAR_FIXED]];
    REPEAT STRIP_TAC THEN USE_THEN "vst" MATCH_MP_TAC THEN
    REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[MGS_PAIRS_DIAGONAL_FIXED];
    X_GEN_TAC `x:(int^2->bool)#(int^2->bool)->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xf")) THEN
    EXISTS_TAC
     `(x:(int^2->bool)#(int^2->bool)->complex) (ml_line_pairs_base q)` THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    USE_THEN "vline" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:int^2^2` THEN
    REWRITE_TAC[group_stabilizer; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`q:num`; `h:int^2^2`] MGS_PAIRS_STABILIZER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:int` (X_CHOOSE_THEN `d:int`
      STRIP_ASSUME_TAC)) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC MODULE_HOMOMORPHISM_FROM_SUBMODULE THEN
    MP_TAC(ISPECL
     [`complex_ring`; xs;
      `\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring`; x0]
     MODULE_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[pform; MGS_PAIRS_DIAGONAL_FIXED; RESTRICTION_DEFINED];
    X_GEN_TAC `gm:int^2^2` THEN DISCH_TAC THEN
    REMOVE_THEN "rat" (MP_TAC o SPEC `gm:int^2^2`) THEN
    ASM_REWRITE_TAC[group_character] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC RATIONAL_COMPLEX_RING_OF_INT THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* THE THEOREM.                                                              *)
(* ========================================================================= *)

let MG_S_PROP_D = prove
 (`!q wt.
        prime q /\ ~(q = 2) /\ mgs_simple_type q wt /\
        (!s. s IN group_carrier(general_linear_group (integer_mod_ring q))
             ==> ?r. rational r /\
                     group_character complex_ring
                       (general_linear_group (integer_mod_ring q))
                       (subgroup_generated
                         (FST(product_module (ml_line_pairs q)
                           (\pr:(int^2->bool)#(int^2->bool).
                               ring_module complex_ring))) wt,
                        SND(product_module (ml_line_pairs q)
                           (\pr:(int^2->bool)#(int^2->bool).
                               ring_module complex_ring)))
                       (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q))
                       s = Cx r)
        ==> (!os (kf:K ring) pl.
                mgs_res_ring os kf pl /\ ring_char kf = 2 /\ ii IN os
                ==> mgs_line_reduction q os kf pl wt) \/
            (!os (kf:K ring) pl.
                mgs_res_ring os kf pl /\ ring_char kf = 3 /\
                (?z. z IN os /\ ~(z = Cx(&1)) /\ z pow 3 = Cx(&1))
                ==> mgs_line_reduction q os kf pl wt) \/
            (!os (kf:K ring) pl.
                mgs_res_ring os kf pl /\ ring_char kf = 3 /\
                (?z. z IN os /\ ~(z = Cx(&1)) /\ z pow 3 = Cx(&1))
                ==> mgs_line_reduction_tw q os kf pl wt)`,
  let bt = `subring_generated complex_ring (os:complex->bool)`
  and wtt = `wt:((int^2->bool)#(int^2->bool)->complex)->bool` in
  let inst_alt =
    REMOVE_THEN "alt" (MP_TAC o ISPECL
     [bt; `\x:complex. x`; `kf:K ring`; `pl:complex->K`]) THEN
    REWRITE_TAC[gl2_residue_ring; RING_MONOMORPHISM_INCLUSION] THEN
    ASM_REWRITE_TAC[]
  and conv defs =
    REWRITE_TAC defs THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MGS_LATTICE_REDUCTION_OF_GROUP THEN ASM_REWRITE_TAC[]
  and ring_intro =
    MAP_EVERY X_GEN_TAC
     [`os:complex->bool`; `kf:K ring`; `pl:complex->K`] THEN
    REWRITE_TAC[mgs_res_ring; DVR; residue_map] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CARRIER_SUBRING_GENERATED_SUBRING)
  and udefs = [gl2_line_reduction; mgs_line_reduction; mgs_sq_module;
               mgs_sq_act]
  and tdefs = [gl2_line_reduction_tw; mgs_line_reduction_tw; mgs_sq_module;
               mgs_sq_act; mgs_quad] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; wtt] MGS_TYPE_SPHERICAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:(int^2->bool)#(int^2->bool)->complex`
   (X_CHOOSE_THEN `lam:((int^2->bool)#(int^2->bool)->complex)->complex`
     ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    (INST_TYPE [`:complex`,`:B`] GL2_TYPE_LINE_REDUCTION)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [mgs_simple_type]) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (LABEL_TAC "alt")) THENL
   [DISJ1_TAC THEN ring_intro THEN inst_alt THEN ANTS_TAC THENL
     [EXISTS_TAC `ii` THEN ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_2; COMPLEX_POW_II_2];
      conv udefs];
    DISJ2_TAC THEN DISJ1_TAC THEN ring_intro THEN inst_alt THEN
    ANTS_TAC THENL
     [EXISTS_TAC `z:complex` THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW];
      conv udefs];
    DISJ2_TAC THEN DISJ2_TAC THEN ring_intro THEN inst_alt THEN
    ANTS_TAC THENL
     [EXISTS_TAC `z:complex` THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_POW];
      conv tdefs]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := mg_s_propd_saved_interface;;
type_invention_error := mg_s_propd_saved_invention;;
