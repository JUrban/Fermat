(* ========================================================================= *)
(* A LATTICE OF RANK N IN A PRODUCT OF TATE MODULES: THE LEVELS, AND THE     *)
(* PASSAGE FROM THE FREE MODULE TO VECTORS.                                  *)
(*                                                                           *)
(* The eigenplane of a newform is given as an additive map lat from the      *)
(* free module r^N (functions on the numbers below N) into a product of      *)
(* Tate modules, on which a group acts through matrices rc by                *)
(* matrix_action. The file has what a proof on such a lattice needs before   *)
(* any geometry enters:                                                      *)
(*  - TATE_MODULE_PRODUCT_LATTICE_LEVELS: the components lat x i n lie in    *)
(*    the group, are killed by p^n, and x |-> lat x i n is additive.         *)
(*  - SHIFT_VECTOR_FREE_MODULE_DIV_COMPONENT, SHIFT_VECTOR_FREE_MODULE_SMUL_ *)
(*    COMPONENT, SHIFT_VECTOR_MATRIX_ACTION: the vector of a difference, of  *)
(*    a multiple and of an image under matrix_action.                        *)
(*  - MATRIX_ACTION_DISPLACEMENT_CONGRUENCE: for y = rc(s0) x - x: if        *)
(*    c rc(sg) (tc y) - e (tc y) = q z in the free module, then q divides    *)
(*    the components of tc (c rc(sg) y - e y), read as vectors.              *)
(*  - LATTICE_SATURATED_DISPLACEMENT_CONGRUENCE: the same from classes: if   *)
(*    lat is saturated at the level n and lat (c rc(sg) (tc y)) and          *)
(*    lat (tc y)^e agree at that level, p^n divides those components.        *)
(*                                                                           *)
(* The file needs FLT/matrixdeformations.ml, FLT/curvetatepair.ml            *)
(* and FLT/mg_line_cong.ml (for its tactics), in this order; its text        *)
(* is read with num on top, then real, then int; the interface and           *)
(* type_invention_error are restored at the end.                             *)
(* ========================================================================= *)

let mg_ip_g3line_base_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/matrixdeformations.ml";;
type_invention_error := false;;
needs "FLT/curvetatepair.ml";;
type_invention_error := false;;
needs "FLT/mg_line_cong.ml";;
type_invention_error := true;;

let mg_ip_g3line_base_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The levels of an additive map into a product of Tate modules.             *)
(* ------------------------------------------------------------------------- *)

let TATE_MODULE_PRODUCT_LATTICE_LEVELS = prove
 (`!(G:A group) p d (L:B group) (lat:B->num->num->A).
        abelian_group G /\
        group_homomorphism
         (L,product_group {i:num | i < d} (\i. tate_module G p)) lat
        ==> (!x i n. x IN group_carrier L /\ i < d
                     ==> lat x i n IN group_carrier G /\
                         group_pow G (lat x i n) (p EXP n) = group_id G) /\
            (!i n. i < d ==> group_homomorphism (L,G) (\x. lat x i n))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ab") (LABEL_TAC "lh")) THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "lh" (MP_TAC o SPEC `x:B` o
      REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[PRODUCT_GROUP; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ab" (fun th -> REWRITE_TAC[MATCH_MP IN_TATE_MODULE th]) THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_EQ THEN
    EXISTS_TAC
     `(\y:num->A. y n) o (\t:num->num->A. t i) o (lat:B->num->num->A)` THEN
    REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tate_module (G:A group) p` THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[tate_module] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      MP_TAC(ISPECL [`\n:num. (G:A group)`; `(:num)`; `n:num`]
        GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
      REWRITE_TAC[IN_UNIV]] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC
     `product_group {i:num | i < d} (\i. tate_module (G:A group) p)` THEN
    USE_THEN "lh" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`\i:num. tate_module (G:A group) p`; `{i:num | i < d}`;
                   `i:num`] GROUP_HOMOMORPHISM_PRODUCT_PROJECTION) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The vector of a difference, of a multiple, of an image under a matrix.    *)
(* ------------------------------------------------------------------------- *)

let SHIFT_VECTOR_FREE_MODULE_DIV_COMPONENT = prove
 (`!(r:A ring) (a:num->A) (b:num->A) i.
        1 <= i /\ i <= dimindex(:N)
        ==> (shift_vector
              (group_div (FST(free_module r {i:num | i < dimindex(:N)}))
                 a b):A^N)$i =
            ring_sub r ((shift_vector a:A^N)$i) ((shift_vector b:A^N)$i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT] THEN
  REWRITE_TAC[group_div; FREE_MODULE; FST; SUM_GROUP_CLAUSES;
              RING_ADDITIVE_GROUP; ring_sub] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM;
               ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`]);;

let SHIFT_VECTOR_FREE_MODULE_SMUL_COMPONENT = prove
 (`!(r:A ring) c (a:num->A) i.
        1 <= i /\ i <= dimindex(:N)
        ==> (shift_vector
              (SND(free_module r {i:num | i < dimindex(:N)}) c a):A^N)$i =
            ring_mul r c ((shift_vector a:A^N)$i)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SHIFT_VECTOR_COMPONENT] THEN
  REWRITE_TAC[FREE_MODULE; SND] THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM;
               ARITH_RULE `1 <= i /\ i <= n ==> i - 1 < n`]);;

let SHIFT_VECTOR_MATRIX_ACTION = prove
 (`!(r:A ring) (rc:H->A^N^N) sg (a:num->A).
        shift_vector (matrix_action r rc sg a):A^N =
        ring_matrix_vector_mul r (rc sg) (shift_vector a)`,
  REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR]);;

(* ------------------------------------------------------------------------- *)
(* A congruence in the free module for the displacement y = rc(s0) x - x,    *)
(* read on the components of the vectors.                                    *)
(* ------------------------------------------------------------------------- *)

let MATRIX_ACTION_DISPLACEMENT_CONGRUENCE = prove
 (`!(r:A ring) (rc:H->A^N^N) s0 sg (x:A^N) tc c e q z.
        ring_matrix r (rc s0) /\ ring_matrix r (rc sg) /\ ring_vector r x /\
        tc IN ring_carrier r /\ c IN ring_carrier r /\
        e IN ring_carrier r /\ q IN ring_carrier r /\
        z IN group_carrier(FST(free_module r {i:num | i < dimindex(:N)})) /\
        group_div (FST(free_module r {i:num | i < dimindex(:N)}))
         (SND(free_module r {i:num | i < dimindex(:N)}) c
           (matrix_action r rc sg
             (SND(free_module r {i:num | i < dimindex(:N)}) tc
               (group_div (FST(free_module r {i:num | i < dimindex(:N)}))
                 (matrix_action r rc s0 (unshift_vector x))
                 (unshift_vector x)))))
         (SND(free_module r {i:num | i < dimindex(:N)}) e
           (SND(free_module r {i:num | i < dimindex(:N)}) tc
             (group_div (FST(free_module r {i:num | i < dimindex(:N)}))
               (matrix_action r rc s0 (unshift_vector x))
               (unshift_vector x)))) =
        SND(free_module r {i:num | i < dimindex(:N)}) q z
        ==> !i. 1 <= i /\ i <= dimindex(:N)
                ==> ring_divides r q
                     (ring_mul r tc
                       (ring_sub r
                         (ring_mul r c
                           ((ring_matrix_vector_mul r (rc sg)
                              ((lambda i. ring_sub r
                                 ((ring_matrix_vector_mul r (rc s0) x)$i)
                                 (x$i)):A^N))$i))
                         (ring_mul r e
                           (((lambda i. ring_sub r
                               ((ring_matrix_vector_mul r (rc s0) x)$i)
                               (x$i)):A^N)$i))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["m0"; "mg"; "xv"; "tcc"; "cc"; "ec"; "qc"; "zc"; "eq"]) THEN
  ABBREV_TAC
   `y = (lambda i. ring_sub r
           ((ring_matrix_vector_mul r ((rc:H->A^N^N) s0) x)$i)
           (x$i)):A^N` THEN
  SUBGOAL_THEN `ring_vector r (y:A^N)` (LABEL_TAC "yv") THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC RING_VECTOR_LAMBDA_SUB THEN
    USE_THEN "xv" (fun th ->
      REWRITE_TAC[th; RING_VECTOR_MATRIX_VECTOR_MUL]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (y:A^N)$i =
            ring_sub r ((ring_matrix_vector_mul r ((rc:H->A^N^N) s0) x)$i)
                       ((x:A^N)$i)`
  (LABEL_TAC "yi") THENL
   [EXPAND_TAC "y" THEN SIMP_TAC[LAMBDA_BETA]; ALL_TAC] THEN
  SUBGOAL_THEN
   `shift_vector
     (group_div (FST(free_module r {i:num | i < dimindex(:N)}))
       (matrix_action r (rc:H->A^N^N) s0 (unshift_vector (x:A^N)))
       (unshift_vector x)):A^N = y`
  (LABEL_TAC "sy") THENL
   [SIMP_TAC[CART_EQ; SHIFT_VECTOR_FREE_MODULE_DIV_COMPONENT;
             SHIFT_VECTOR_MATRIX_ACTION; SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
    USE_THEN "yi" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `shift_vector
     (SND(free_module r {i:num | i < dimindex(:N)}) tc
       (group_div (FST(free_module r {i:num | i < dimindex(:N)}))
         (matrix_action r (rc:H->A^N^N) s0 (unshift_vector (x:A^N)))
         (unshift_vector x))):A^N =
    lambda i. ring_mul r tc ((y:A^N)$i)`
  (LABEL_TAC "sty") THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA;
             SHIFT_VECTOR_FREE_MODULE_SMUL_COMPONENT] THEN
    USE_THEN "sy" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REMOVE_THEN "eq" (MP_TAC o
    AP_TERM `\v:num->A. (shift_vector v:A^N)$i`) THEN
  REWRITE_TAC[] THEN
  ASM_SIMP_TAC[SHIFT_VECTOR_FREE_MODULE_DIV_COMPONENT;
               SHIFT_VECTOR_FREE_MODULE_SMUL_COMPONENT;
               SHIFT_VECTOR_MATRIX_ACTION; SHIFT_VECTOR_UNSHIFT_VECTOR;
               RING_MATRIX_VECTOR_MUL_LMUL; LAMBDA_BETA] THEN
  USE_THEN "yi" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th
    (CONJ (ASSUME `1 <= i`) (ASSUME `i <= dimindex(:N)`)))]) THEN
  DISCH_THEN(LABEL_TAC "ce") THEN
  SUBGOAL_THEN
   `(ring_matrix_vector_mul r ((rc:H->A^N^N) sg) (y:A^N))$i IN
    ring_carrier r /\
    (y:A^N)$i IN ring_carrier r /\
    (shift_vector (z:num->A):A^N)$i IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `(rc:H->A^N^N) sg`; `y:A^N`]
      RING_VECTOR_MATRIX_VECTOR_MUL) THEN
    USE_THEN "yv" MP_TAC THEN
    USE_THEN "zc" (MP_TAC o
      MATCH_MP SHIFT_VECTOR_IN_RING_VECTOR_FREE_MODULE) THEN
    REWRITE_TAC[ring_vector] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `vq = (ring_matrix_vector_mul r ((rc:H->A^N^N) sg) (y:A^N))$i` THEN
  ABBREV_TAC `yq = (y:A^N)$i` THEN
  ABBREV_TAC `zq = (shift_vector (z:num->A):A^N)$i` THEN
  REWRITE_TAC[ring_divides] THEN
  USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [MG_LINE_CONG_CARRIER_TAC; ALL_TAC] THEN
  EXISTS_TAC `zq:A` THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "ce" (SUBST1_TAC o SYM) THEN MG_LINE_CONG_RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A saturated lattice: if c rc(sg) (tc y) and e (tc y) have the same class  *)
(* at the level n, y = rc(s0) x - x, then p^n divides the components of      *)
(* tc (c rc(sg) y - e y).                                                    *)
(* ------------------------------------------------------------------------- *)

let LATTICE_SATURATED_DISPLACEMENT_CONGRUENCE = prove
 (`!(G:A group) p d (r:B ring) (rc:H->B^N^N) (lat:(num->B)->num->num->A)
    s0 sg (x:B^N) tc cf e n.
        abelian_group G /\
        group_homomorphism
         (FST(free_module r {i:num | i < dimindex(:N)}),
          product_group {i:num | i < d} (\i. tate_module G p)) lat /\
        (!x n. x IN group_carrier
                     (FST(free_module r {i:num | i < dimindex(:N)}))
               ==> ((!i. i < d ==> lat x i n = group_id G) <=>
                    ?y. y IN
                        group_carrier
                         (FST(free_module r {i:num | i < dimindex(:N)})) /\
                        x = SND(free_module r {i:num | i < dimindex(:N)})
                              (ring_of_num r (p EXP n)) y)) /\
        ring_matrix r (rc s0) /\ ring_matrix r (rc sg) /\ ring_vector r x /\
        tc IN ring_carrier r /\ cf IN ring_carrier r /\
        (!j. j < d
             ==> lat (SND(free_module r {i:num | i < dimindex(:N)}) cf
                       (matrix_action r rc sg
                         (SND(free_module r {i:num | i < dimindex(:N)}) tc
                           (group_div
                             (FST(free_module r {i:num | i < dimindex(:N)}))
                             (matrix_action r rc s0 (unshift_vector x))
                             (unshift_vector x))))) j n =
                 group_pow G
                  (lat (SND(free_module r {i:num | i < dimindex(:N)}) tc
                         (group_div
                           (FST(free_module r {i:num | i < dimindex(:N)}))
                           (matrix_action r rc s0 (unshift_vector x))
                           (unshift_vector x))) j n) e)
        ==> !i. 1 <= i /\ i <= dimindex(:N)
                ==> ring_divides r (ring_of_num r (p EXP n))
                     (ring_mul r tc
                       (ring_sub r
                         (ring_mul r cf
                           ((ring_matrix_vector_mul r (rc sg)
                              ((lambda i. ring_sub r
                                 ((ring_matrix_vector_mul r (rc s0) x)$i)
                                 (x$i)):B^N))$i))
                         (ring_mul r (ring_of_num r e)
                           (((lambda i. ring_sub r
                               ((ring_matrix_vector_mul r (rc s0) x)$i)
                               (x$i)):B^N)$i))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(mg_line_cong_labels
   ["ab"; "lhom"; "sat"; "m0"; "mg"; "xv"; "tcc"; "ccc"; "hyp"]) THEN
  USE_THEN "ab" (fun t1 -> USE_THEN "lhom" (fun t2 ->
    MP_TAC(MATCH_MP TATE_MODULE_PRODUCT_LATTICE_LEVELS (CONJ t1 t2)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lt") (LABEL_TAC "lc")) THEN
  ABBREV_TAC `Fg = FST(free_module (r:B ring) {i:num | i < dimindex(:N)})` THEN
  ABBREV_TAC `sm = SND(free_module (r:B ring) {i:num | i < dimindex(:N)})` THEN
  SUBGOAL_THEN
   `module (r:B ring) (Fg:(num->B)group,sm:B->(num->B)->num->B)`
  (LABEL_TAC "fm") THENL
   [MAP_EVERY EXPAND_TAC ["Fg"; "sm"] THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE];
    ALL_TAC] THEN
  SUBGOAL_THEN `unshift_vector (x:B^N) IN group_carrier (Fg:(num->B)group)`
  (LABEL_TAC "uc") THENL
   [EXPAND_TAC "Fg" THEN MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
    USE_THEN "xv" ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `yl = group_div Fg
          (matrix_action (r:B ring) (rc:H->B^N^N) s0
            (unshift_vector (x:B^N)))
          (unshift_vector x)` THEN
  SUBGOAL_THEN `(yl:num->B) IN group_carrier Fg` (LABEL_TAC "ylc") THENL
   [EXPAND_TAC "yl" THEN MATCH_MP_TAC GROUP_DIV THEN
    USE_THEN "uc" (fun th -> REWRITE_TAC[th]) THEN
    EXPAND_TAC "Fg" THEN REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
    ALL_TAC] THEN
  ABBREV_TAC `y1 = (sm:B->(num->B)->num->B) tc yl` THEN
  SUBGOAL_THEN `(y1:num->B) IN group_carrier Fg` (LABEL_TAC "y1c") THENL
   [EXPAND_TAC "y1" THEN
    USE_THEN "fm" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    mg_line_cong_uses ["tcc"; "ylc"] REWRITE_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a1 = matrix_action (r:B ring) (rc:H->B^N^N) sg y1` THEN
  SUBGOAL_THEN `(a1:num->B) IN group_carrier Fg` (LABEL_TAC "a1c") THENL
   [MAP_EVERY EXPAND_TAC ["a1"; "Fg"] THEN
    REWRITE_TAC[MATRIX_ACTION_IN_FREE_MODULE];
    ALL_TAC] THEN
  ABBREV_TAC `a2 = (sm:B->(num->B)->num->B) cf a1` THEN
  SUBGOAL_THEN `(a2:num->B) IN group_carrier Fg` (LABEL_TAC "a2c") THENL
   [EXPAND_TAC "a2" THEN
    USE_THEN "fm" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    mg_line_cong_uses ["ccc"; "a1c"] REWRITE_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a3 = (sm:B->(num->B)->num->B) (ring_of_num r e) y1` THEN
  SUBGOAL_THEN `(a3:num->B) IN group_carrier Fg` (LABEL_TAC "a3c") THENL
   [EXPAND_TAC "a3" THEN
    USE_THEN "fm" (fun th -> MATCH_MP_TAC(MATCH_MP MODULE_SMUL th)) THEN
    USE_THEN "y1c" (fun th -> REWRITE_TAC[th; RING_OF_NUM]);
    ALL_TAC] THEN
  (* the difference has the trivial class at the level n *)
  SUBGOAL_THEN
   `!j. j < d
        ==> (lat:(num->B)->num->num->A) (group_div Fg a2 a3) j n =
            group_id G`
  (LABEL_TAC "van") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "lc" (fun th ->
      LABEL_TAC "lcj" (SPEC `n:num` (MATCH_MP th (ASSUME `j < d`)))) THEN
    USE_THEN "lcj" (fun th -> USE_THEN "a2c" (fun t1 -> USE_THEN "a3c"
     (fun t2 -> MP_TAC(MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_DIV th)
                               (CONJ t1 t2))))) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "hyp" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `j < d`)]) THEN
    SUBGOAL_THEN
     `(lat:(num->B)->num->num->A) a3 j n = group_pow G (lat y1 j n) e`
    SUBST1_TAC THENL
     [EXPAND_TAC "a3" THEN
      USE_THEN "fm" (fun th -> USE_THEN "y1c" (fun t ->
        REWRITE_TAC[MATCH_MP (MATCH_MP MODULE_OF_NUM_SMUL th) t])) THEN
      USE_THEN "lcj" (fun th -> USE_THEN "y1c" (fun t ->
        MP_TAC(SPEC `e:num`
         (MATCH_MP (MATCH_MP GROUP_HOMOMORPHISM_POW th) t)))) THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC GROUP_DIV_REFL THEN MATCH_MP_TAC GROUP_POW THEN
    USE_THEN "lt" (fun th -> USE_THEN "y1c" (fun t ->
      MP_TAC(SPEC `n:num` (MATCH_MP th (CONJ t (ASSUME `j < d`)))))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* saturation, and the passage to the vectors *)
  USE_THEN "sat" (MP_TAC o SPECL [`group_div Fg (a2:num->B) a3`; `n:num`]) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN mg_line_cong_uses ["a2c"; "a3c"] REWRITE_TAC;
    ALL_TAC] THEN
  USE_THEN "van" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:num->B`
   (CONJUNCTS_THEN2 (LABEL_TAC "zc") (LABEL_TAC "weq"))) THEN
  MP_TAC(ISPECL
   [`r:B ring`; `rc:H->B^N^N`; `s0:H`; `sg:H`; `x:B^N`; `tc:B`; `cf:B`;
    `ring_of_num (r:B ring) e`; `ring_of_num (r:B ring) (p EXP n)`;
    `z:num->B`] MATRIX_ACTION_DISPLACEMENT_CONGRUENCE) THEN
  ASM_REWRITE_TAC[RING_OF_NUM]);;

the_interface := mg_ip_g3line_base_saved_interface;;
type_invention_error := mg_ip_g3line_base_saved_tie;;
