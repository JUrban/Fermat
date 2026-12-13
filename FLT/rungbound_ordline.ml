(* ========================================================================= *)
(* The cotangent bound at p for the ordinary line, for rings that carry a    *)
(* representation.                                                           *)
(*                                                                           *)
(* The setting. l is a local principal ideal domain, not a field, with       *)
(* maximal ideal m and finite residue field k; rr is a noetherian l-algebra  *)
(* (structure map h) with a homomorphism rho of a group G to GL_2(rr);       *)
(* th : rr -> t is a surjection of l-algebras and x0 : t -> l a point of t.  *)
(* At p: c is algebraically closed and algebraic over Q_p along hp, gv is a  *)
(* nonarchimedean absolute value on c whose unit ball is the integral        *)
(* closure of Z_p, Gc = galois_group(padic_integer_ring p,c) (hp o           *)
(* padic_integer_inclusion p), dres : Gc -> G, and s in Gc is an inertia     *)
(* element when gv(s y - y) < 1 whenever gv y <= 1. The representation       *)
(* x0 o th o rho o dres over l is ordinary: the first column of the          *)
(* invertible matrix P0 spans a stable line, inertia acts trivially modulo   *)
(* the line, and sg acts on the quotient by alpha, with alpha^2 - 1 not 0.   *)
(*                                                                           *)
(* The hypotheses that tie the rings together speak of the points of rr in   *)
(* the dual numbers: the ring homomorphisms ps of rr to the dual numbers     *)
(* over l / m^(n+1) with first component x0 o th modulo m^(n+1) and second   *)
(* component 0 on l. For every such point, with rw = ring_matrix_map ps o    *)
(* rho: (i) the determinant of rw o dres is cyclotomic (congruent to a       *)
(* modulo p^e at an element that acts on the p^e-th roots of unity by        *)
(* z |-> z^a); (ii) rw o dres has a line, stable under Gc, modulo which      *)
(* inertia is trivial; (iii) if the module of rw o dres is a                 *)
(* flat_galois_module, then ps kills the kernel of th; (iv) the kernel of    *)
(* rw o dres is open.                                                        *)
(*                                                                           *)
(* The results. ORDINARY_LINE_LOCAL_INVARIANT_REP: at every level n0 there   *)
(* is an l-linear map lam on Hom(Cot, l / m^(n0+1)), Cot the cotangent       *)
(* module of rr at x0 o th, with (alpha^2 - 1) lam = 0, such that lam f = 0  *)
(* forces f to vanish on the classes of the y in the kernel of x0 o th with  *)
(* th y in the square of the kernel of x0.                                   *)
(* LENGTH_COTANGENT_LE_ADD_ORDINARY_LINE_REP: if the cotangent module of t   *)
(* at x0 has finite length, then so has that of rr at x0 o th, and           *)
(*                                                                           *)
(*   length Phi_rr <= length Phi_t + length l / (alpha^2 - 1).               *)
(*                                                                           *)
(* The proof of the invariant. (1) A functional f gives the point ps_f =     *)
(* (x0 o th mod m^(n+1), f o delta), delta y the class of y - h(x0(th y))    *)
(* (COTANGENT_POINT_DUAL_NUMBERS of FLT/levelbounds.ml), and the lift        *)
(* ring_matrix_map ps_f o rho. (2) By (ii) its line has the frame            *)
(* (v1, s v2), (v2, 0), v1 and v2 the columns of P0                          *)
(* (DUAL_NUMBERS_LINE_FRAME_2, MATRIX_ACTION_LINE_FRAME_2 of                 *)
(* FLT/ordline.ml; an inertia element that moves a p-th root of unity        *)
(* has determinant not 1 modulo m, by (i)). (3) In that frame the corner is  *)
(* (b, mc_f), b the corner of the point x0 o th and mc_f linear in f. (4)    *)
(* lam f is the Kummer valuation sum of mc_f on inertia                      *)
(* (PADIC_INERTIA_KUMMER_DATA_LINEAR; the corner vanishes on the inertia     *)
(* elements of the open kernel of (iv)). (5) The part b has valuation sum 0  *)
(* (POINT_KUMMER_VALUATION_ZERO_REP: the corner identity                     *)
(* PADIC_CORNER_KUMMER_VALUATION of FLT/inertiakummer.ml at the deeper       *)
(* level m^(n+1+d), d the loss of m-adic order in a division by              *)
(* alpha^2 - 1). (6) The corner identity over the dual numbers at sg gives   *)
(* (alpha^2 - 1) lam f = 0. (7) When lam f = 0 the corner has unit Kummer    *)
(* data, FLAT_GALOIS_MODULE_PADIC_UNIT_KUMMER of FLT/unitkummerflat.ml       *)
(* makes the module of the lift flat, (iii) makes ps_f kill the kernel of    *)
(* th, and f vanishes on the classes above                                   *)
(* (COTANGENT_FUNCTION_VANISHES_KERNEL of FLT/levelbounds.ml). The           *)
(* bound follows by LENGTH_COTANGENT_LE_ADD_OF_KILLED_FUNCTIONALS of         *)
(* FLT/ladderord.ml.                                                         *)
(*                                                                           *)
(* Contents: coordinates in a^2 and in 2 x 2 matrices, the components of     *)
(* dual numbers, conjugates of matrices under ring maps; the frame of a lift *)
(* over the dual numbers with an ordinary line                               *)
(* (DUAL_NUMBERS_ORDINARY_FRAME_2); the lift of a point, its kernel and its  *)
(* determinant (POINT_LIFT_TRIVIAL_DET_CYCLOTOMIC); the point x0 o th modulo *)
(* m^(n+1) (POINT_QUOTIENT_OPEN_TRIVIAL_DET_CYCLOTOMIC_REP,                  *)
(* POINT_KUMMER_VALUATION_ZERO_REP); a functional whose point has a flat     *)
(* module (COTANGENT_FUNCTION_VANISHES_FLAT_REP); the two results.           *)
(* ========================================================================= *)

let rungbound_ordline_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
needs "FLT/twpresentationflat.ml";;
needs "FLT/twprimesq.ml";;
needs "FLT/complexconj.ml";;
needs "FLT/contduality.ml";;
needs "FLT/gslocalization.ml";;
needs "FLT/sunit_h3.ml";;
needs "FLT/gseuler.ml";;
needs "FLT/gstail.ml";;
needs "FLT/poitoutate.ml";;
needs "FLT/gsselmer.ml";;
needs "FLT/levelbounds.ml";;
needs "FLT/tamepowers.ml";;
needs "FLT/flatrep_padic.ml";;
needs "FLT/flattangent.ml";;
needs "FLT/ordline.ml";;
needs "FLT/flatordline.ml";;
needs "FLT/ordinaryline_lemmas.ml";;
type_invention_error := true;;

let rungbound_ordline_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;


(* ------------------------------------------------------------------------- *)
(* Coordinates in a^2 and in 2 x 2 matrices; a matrix that acts trivially is *)
(* 1.                                                                        *)
(* ------------------------------------------------------------------------- *)

let UNSHIFT_VECTOR_EQ = prove
 (`!x y:A^N. unshift_vector x = unshift_vector y <=> x = y`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->A)->A^N`) THEN
  REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR]);;

let FREE_MODULE_2_EXTENSIONAL_OPERATIONS = prove
 (`!(a:A ring) z (u:num->A) v.
        EXTENSIONAL {j:num | j < 2}
          (SND(free_module a {j:num | j < 2}) z v) /\
        EXTENSIONAL {j:num | j < 2}
          (group_mul (FST(free_module a {j:num | j < 2})) u v) /\
        SND(free_module a {j:num | j < 2}) z v 0 = ring_mul a z (v 0) /\
        SND(free_module a {j:num | j < 2}) z v 1 = ring_mul a z (v 1) /\
        group_mul (FST(free_module a {j:num | j < 2})) u v 0 =
        ring_add a (u 0) (v 0) /\
        group_mul (FST(free_module a {j:num | j < 2})) u v 1 =
        ring_add a (u 1) (v 1)`,
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP] THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH]);;

let RING_MATRIX_2_ENTRIES_DET = prove
 (`!(a:A ring) (m:A^2^2).
        ring_matrix a m
        ==> (m$1$1 IN ring_carrier a /\ m$1$2 IN ring_carrier a /\
             m$2$1 IN ring_carrier a /\ m$2$2 IN ring_carrier a) /\
            ring_matrix_det a m =
            ring_sub a (ring_mul a (m$1$1) (m$2$2))
                       (ring_mul a (m$1$2) (m$2$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_MAT2_EXPAND]) THEN
  REWRITE_TAC[RING_MATRIX_MAT2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2]);;

let MATRIX_ACTION_2_COMPONENTS = prove
 (`!(a:A ring) (rh:H->A^2^2) s (v:num->A).
        ring_matrix a (rh s) /\
        v 0 IN ring_carrier a /\ v 1 IN ring_carrier a
        ==> matrix_action a rh s v 0 =
            ring_add a (ring_mul a ((rh s)$1$1) (v 0))
                       (ring_mul a ((rh s)$1$2) (v 1)) /\
            matrix_action a rh s v 1 =
            ring_add a (ring_mul a ((rh s)$2$1) (v 0))
                       (ring_mul a ((rh s)$2$2) (v 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o
    MATCH_MP RING_MATRIX_2_ENTRIES_DET) THEN
  SIMP_TAC[MATRIX_ACTION_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; ARITH]);;

let MATRIX_ACTION_TRIVIAL_IMP_MATRIX_1 = prove
 (`!(a:A ring) (r:H->A^2^2) s.
        ring_matrix a (r s) /\
        (!v. v IN group_carrier(FST(free_module a {i:num | i < dimindex(:2)}))
             ==> matrix_action a r s v = v)
        ==> r s = ring_matrix_1 a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o
    MATCH_MP RING_MATRIX_2_ENTRIES_DET) THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= 2
        ==> ring_matrix_vector_mul a ((r:H->A^2^2) s)
              ((lambda k. if k = j then ring_1 a else ring_0 a):A^2) =
            ((lambda k. if k = j then ring_1 a else ring_0 a):A^2)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `unshift_vector
        ((lambda k. if k = j then ring_1 a else ring_0 a):A^2)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC UNSHIFT_VECTOR_IN_FREE_MODULE THEN
      SIMP_TAC[ring_vector; LAMBDA_BETA] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
      REWRITE_TAC[matrix_action; SHIFT_VECTOR_UNSHIFT_VECTOR;
                  UNSHIFT_VECTOR_EQ]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th)) THEN
  REWRITE_TAC[ARITH] THEN
  SIMP_TAC[CART_EQ; FORALL_2; DIMINDEX_2; RING_MATRIX_VECTOR_MUL_COMPONENT;
           LAMBDA_BETA; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_0; RING_1; LAMBDA_BETA;
               DIMINDEX_2; ARITH; RING_MUL_RZERO; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO] THEN
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; FORALL_2; DIMINDEX_2; RING_MATRIX_1_COMPONENT; ARITH] THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The components of sums, products, negatives and differences of dual       *)
(* numbers, the first projection, and two identities with the element eps =  *)
(* (0,1).                                                                    *)
(* ------------------------------------------------------------------------- *)

let PAIR_EQ_COMPONENTWISE = prove
 (`!p q:A#B. p = q <=> FST p = FST q /\ SND p = SND q`,
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ; FST; SND]);;

let DUAL_NUMBERS_FST_SND_OPERATIONS = prove
 (`!(a:A ring) x y.
        FST(ring_add (dual_numbers_ring a) x y) =
        ring_add a (FST x) (FST y) /\
        SND(ring_add (dual_numbers_ring a) x y) =
        ring_add a (SND x) (SND y) /\
        FST(ring_mul (dual_numbers_ring a) x y) =
        ring_mul a (FST x) (FST y) /\
        SND(ring_mul (dual_numbers_ring a) x y) =
        ring_add a (ring_mul a (FST x) (SND y)) (ring_mul a (FST y) (SND x))`,
  REWRITE_TAC[FORALL_PAIR_THM; DUAL_NUMBERS_RING; FST; SND]);;

let IN_DUAL_NUMBERS_RING_CARRIER = prove
 (`!(a:A ring) x.
        x IN ring_carrier(dual_numbers_ring a) <=>
        FST x IN ring_carrier a /\ SND x IN ring_carrier a`,
  REWRITE_TAC[FORALL_PAIR_THM; DUAL_NUMBERS_RING; IN_CROSS; FST; SND]);;

let DUAL_NUMBERS_NEG_PAIR = prove
 (`!(a:A ring) x y.
        x IN ring_carrier a /\ y IN ring_carrier a
        ==> ring_neg (dual_numbers_ring a) (x,y) =
            (ring_neg a x,ring_neg a y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`dual_numbers_ring(a:A ring)`; `(x,y):A#A`;
                 `(ring_neg a x,ring_neg a y):A#A`] RING_ADD_EQ_0) THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_RING; IN_CROSS; RING_NEG; RING_ADD_RNEG]);;

let DUAL_NUMBERS_SUB_PAIR = prove
 (`!(a:A ring) x y x' y'.
        x IN ring_carrier a /\ y IN ring_carrier a /\
        x' IN ring_carrier a /\ y' IN ring_carrier a
        ==> ring_sub (dual_numbers_ring a) (x,y) (x',y') =
            (ring_sub a x x',ring_sub a y y')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_NEG_PAIR; DUAL_NUMBERS_RING]);;

let RING_HOMOMORPHISM_DUAL_NUMBERS_FST = prove
 (`!a:A ring. ring_homomorphism(dual_numbers_ring a,a) FST`,
  GEN_TAC THEN REWRITE_TAC[dual_numbers_ring] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_TRIVIAL_EXTENSION_FST THEN
  REWRITE_TAC[MODULE_RING_MODULE]);;

let DUAL_NUMBERS_SPLIT_PAIR = prove
 (`!(a:A ring) x y.
        x IN ring_carrier a /\ y IN ring_carrier a
        ==> ring_add (dual_numbers_ring a) (x,ring_0 a)
              (ring_mul (dual_numbers_ring a) (ring_0 a,ring_1 a)
                 (y,ring_0 a)) = (x,y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_RING; RING_MUL_LZERO; RING_MUL_RID;
               RING_ADD_LZERO; RING_ADD_RZERO; RING_0; RING_1; PAIR_EQ]);;

let DUAL_NUMBERS_SQUARE_SUB_1_MUL = prove
 (`!(a:A ring) x v.
        x IN ring_carrier(dual_numbers_ring a) /\ v IN ring_carrier a
        ==> ring_mul (dual_numbers_ring a)
              (ring_sub (dual_numbers_ring a)
                 (ring_pow (dual_numbers_ring a) x 2)
                 (ring_1 (dual_numbers_ring a)))
              (ring_0 a,v) =
            (ring_0 a,
             ring_mul a (ring_sub a (ring_pow a (FST x) 2) (ring_1 a)) v)`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DUAL_NUMBERS_RING_CARRIER; FST; SND] THEN
  MAP_EVERY X_GEN_TAC [`b:A`; `w:A`; `v:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_pow (dual_numbers_ring a) (b:A,w) 2 =
    (ring_mul a b b,ring_add a (ring_mul a b w) (ring_mul a b w))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`dual_numbers_ring(a:A ring)`; `(b:A,w:A)`] RING_POW_2)
    THEN
    ASM_REWRITE_TAC[IN_DUAL_NUMBERS_RING_CARRIER; FST; SND] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DUAL_NUMBERS_RING];
    ALL_TAC] THEN
  REWRITE_TAC[DUAL_NUMBERS_RING] THEN
  ASM_SIMP_TAC[DUAL_NUMBERS_SUB_PAIR; RING_MUL; RING_ADD; RING_0; RING_1] THEN
  REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ] THEN
  ASM_SIMP_TAC[RING_POW_2; RING_MUL_RZERO; RING_SUB; RING_MUL; RING_ADD;
               RING_0; RING_1] THEN
  RING_TAC);;


(* ------------------------------------------------------------------------- *)
(* Ring maps and conjugates P^-1 M P of matrices; the first column and the   *)
(* corner of a conjugate of a 2 x 2 matrix; p^N = 0 in l / m^(n+1) for p in  *)
(* m and N > n.                                                              *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_MAP_COMPOSE = prove
 (`!(f:B->C) (h:A->B) (m:A^N^M).
        ring_matrix_map f (ring_matrix_map h m) = ring_matrix_map (f o h) m`,
  SIMP_TAC[CART_EQ; ring_matrix_map; LAMBDA_BETA; o_THM]);;

let RING_MATRIX_MAP_INV_UNIT_DET = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (P:A^N^N).
        ring_homomorphism(a,b) f /\ ring_matrix a P /\
        ring_unit a (ring_matrix_det a P)
        ==> ring_matrix_map f (ring_matrix_inv a P) =
            ring_matrix_inv b (ring_matrix_map f P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`; `P:A^N^N`]
    RING_MATRIX_MAP_UNIT_DET) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix b (ring_matrix_map (f:A->B) (ring_matrix_inv a (P:A^N^N)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `a:A ring` THEN
    ASM_REWRITE_TAC[RING_MATRIX_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul b (ring_matrix_map (f:A->B) (ring_matrix_inv a P))
      (ring_matrix_map f (P:A^N^N)) = ring_matrix_1 b`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:A ring`; `b:B ring`; `f:A->B`;
                   `ring_matrix_inv a (P:A^N^N)`; `P:A^N^N`]
      RING_MATRIX_MAP_MUL) THEN
    ASM_REWRITE_TAC[RING_MATRIX_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_LINV] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul b
      (ring_matrix_mul b (ring_matrix_map (f:A->B) (ring_matrix_inv a P))
         (ring_matrix_map f (P:A^N^N)))
      (ring_matrix_inv b (ring_matrix_map f P))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV;
                 RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_RID];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MUL_LID THEN
    REWRITE_TAC[RING_MATRIX_INV]]);;

let RING_MATRIX_MAP_CONJUGATE_1 = prove
 (`!(a:A ring) (b:B ring) (f:A->B) (P:A^N^N) (M:A^N^N).
        ring_homomorphism(a,b) f /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        ring_matrix a M /\ ring_matrix_map f M = ring_matrix_1 b
        ==> ring_matrix_map f (ring_matrix_mul a (ring_matrix_inv a P)
                                 (ring_matrix_mul a M P)) =
            ring_matrix_1 b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun hom ->
    let mm = MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_MATRIX_MAP_MUL) hom
    and m1 = MATCH_MP RING_MATRIX_MAP_1 hom in
    ASM_SIMP_TAC[mm; RING_MATRIX_MUL; RING_MATRIX_INV] THEN
    SUBGOAL_THEN `ring_matrix b (ring_matrix_map (f:A->B) (P:A^N^N))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN EXISTS_TAC `a:A ring` THEN
      ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SIMP_TAC[RING_MATRIX_MUL_LID]] THEN
    ASM_SIMP_TAC[GSYM mm; RING_MATRIX_INV; RING_MATRIX_MUL_LINV; m1]));;

let RING_OF_NUM_EXP_QUOTIENT_IDEAL_POW = prove
 (`!(l:L ring) m p n N.
        ring_ideal l m /\ ring_of_num l p IN m /\ SUC n <= N
        ==> ring_of_num (quotient_ring l (ideal_pow l m (SUC n))) (p EXP N) =
            ring_0 (quotient_ring l (ideal_pow l m (SUC n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
         [`l:L ring`; `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
                 `ring_coset (l:L ring) (ideal_pow l m (SUC n))`]
         RING_HOMOMORPHISM_RING_OF_NUM) THEN
  REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_COSET
               (SPEC_ALL RING_IDEAL_IDEAL_POW)] THEN
  DISCH_THEN(SUBST1_TAC o SYM o SPEC `p EXP N`) THEN
  SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL; RING_OF_NUM;
           RING_IDEAL_IDEAL_POW] THEN
  REWRITE_TAC[RING_OF_NUM_EXP] THEN
  MATCH_MP_TAC(SET_RULE `!s t x:A. x IN s /\ s SUBSET t ==> x IN t`) THEN
  EXISTS_TAC `ideal_pow (l:L ring) m N` THEN
  ASM_SIMP_TAC[RING_POW_IN_IDEAL_POW; IDEAL_POW_ANTIMONO;
               RING_IDEAL_IMP_SUBSET]);;


let RING_MATRIX_CONJUGATE_COLUMN_1 = prove
 (`!(a:A ring) (P:A^2^2) (M:A^2^2).
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        ring_matrix a M /\
        (ring_matrix_mul a (ring_matrix_inv a P)
           (ring_matrix_mul a M P))$2$1 = ring_0 a
        ==> ring_add a (ring_mul a (M$1$1) (P$1$1))
                       (ring_mul a (M$1$2) (P$2$1)) =
            ring_mul a ((ring_matrix_mul a (ring_matrix_inv a P)
                           (ring_matrix_mul a M P))$1$1) (P$1$1) /\
            ring_add a (ring_mul a (M$2$1) (P$1$1))
                       (ring_mul a (M$2$2) (P$2$1)) =
            ring_mul a ((ring_matrix_mul a (ring_matrix_inv a P)
                           (ring_matrix_mul a M P))$1$1) (P$2$1)`,
  let RING_HYP_TAC thl =
    W(fun (asl,w) -> let th = RING_RULE w in
      MATCH_ACCEPT_TAC th ORELSE (MATCH_MP_TAC th THEN ASM_SIMP_TAC thl)) in
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `Q = ring_matrix_mul a (ring_matrix_inv a P)
          (ring_matrix_mul a M (P:A^2^2))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix a (Q:A^2^2)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[RING_MATRIX_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix_mul a M (P:A^2^2) = ring_matrix_mul a P (Q:A^2^2)`
  MP_TAC THENL
   [EXPAND_TAC "Q" THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_ASSOC; RING_MATRIX_INV; RING_MATRIX_MUL;
                 RING_MATRIX_MUL_RINV; RING_MATRIX_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o
    MATCH_MP RING_MATRIX_2_ENTRIES_DET o
    check (fun th -> concl th = `ring_matrix (a:A ring) (P:A^2^2)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o
    MATCH_MP RING_MATRIX_2_ENTRIES_DET o
    check (fun th -> concl th = `ring_matrix (a:A ring) (M:A^2^2)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o CONJUNCT1 o
    MATCH_MP RING_MATRIX_2_ENTRIES_DET o
    check (fun th -> concl th = `ring_matrix (a:A ring) (Q:A^2^2)`)) THEN
  DISCH_THEN(fun th -> MP_TAC(AP_TERM `\mx:A^2^2. mx$1$1` th) THEN
                       MP_TAC(AP_TERM `\mx:A^2^2. mx$2$1` th)) THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; RING_0] THEN
  MATCH_MP_TAC(TAUT
   `(u ==> v ==> w) /\ (u ==> v ==> z) ==> u ==> v ==> w /\ z`) THEN
  CONJ_TAC THEN RING_HYP_TAC[]);;

let RING_MATRIX_MAP_SND_1_CORNER = prove
 (`!(a:A ring) (P:A^2^2) (Q:A^2^2).
        ring_matrix a P /\ ring_matrix a Q
        ==> (ring_matrix_mul a Q
               (ring_matrix_mul a
                  (ring_matrix_map SND (ring_matrix_1 (dual_numbers_ring a)))
                  P))$1$2 = ring_0 a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 2
        ==> (ring_matrix_mul a
               (ring_matrix_map SND (ring_matrix_1 (dual_numbers_ring a)))
               (P:A^2^2))$k$2 = ring_0 a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
    MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT;
                 DIMINDEX_2] THEN
    REWRITE_TAC[COND_RAND; DUAL_NUMBERS_RING; SND; COND_ID] THEN
    MATCH_MP_TAC RING_MUL_LZERO THEN
    UNDISCH_TAC `ring_matrix a (P:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2; ARITH] THEN
  MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC `k:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RING_MUL_RZERO THEN
  UNDISCH_TAC `ring_matrix a (Q:A^2^2)` THEN
  REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let RING_MATRIX_CORNER_LINEAR = prove
 (`!(a:A ring) (P:A^2^2) (Q:A^2^2) (M1:A^2^2) (M2:A^2^2) c.
        ring_matrix a P /\ ring_matrix a Q /\ ring_matrix a M1 /\
        ring_matrix a M2 /\ c IN ring_carrier a
        ==> (ring_matrix_mul a Q
               (ring_matrix_mul a (ring_matrix_add a M1 M2) P))$1$2 =
            ring_add a ((ring_matrix_mul a Q (ring_matrix_mul a M1 P))$1$2)
                       ((ring_matrix_mul a Q (ring_matrix_mul a M2 P))$1$2) /\
            (ring_matrix_mul a Q
               (ring_matrix_mul a
                  (ring_matrix_mul a (ring_matrix_scalar a c) M1) P))$1$2 =
            ring_mul a c
              ((ring_matrix_mul a Q (ring_matrix_mul a M1 P))$1$2)`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_MUL_ADD; RING_MATRIX_MUL] THEN
    SIMP_TAC[RING_MATRIX_ADD_COMPONENT; DIMINDEX_2; ARITH];
    SUBGOAL_THEN `ring_matrix a (ring_matrix_scalar a c:A^2^2)` ASSUME_TAC
    THENL [ASM_SIMP_TAC[RING_MATRIX_SCALAR]; ALL_TAC] THEN
    MP_TAC(ISPECL [`a:A ring`; `ring_matrix_scalar a c:A^2^2`; `M1:A^2^2`;
                   `P:A^2^2`] RING_MATRIX_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`a:A ring`; `Q:A^2^2`; `ring_matrix_scalar a c:A^2^2`;
                   `ring_matrix_mul a (M1:A^2^2) (P:A^2^2)`]
      RING_MATRIX_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `c:A`; `Q:A^2^2`]
      RING_MATRIX_SCALAR_CENTRAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`a:A ring`; `ring_matrix_scalar a c:A^2^2`; `Q:A^2^2`;
                   `ring_matrix_mul a (M1:A^2^2) (P:A^2^2)`]
      RING_MATRIX_MUL_ASSOC) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`a:A ring`; `c:A`;
                   `ring_matrix_mul a (Q:A^2^2)
                      (ring_matrix_mul a (M1:A^2^2) (P:A^2^2))`]
      RING_MATRIX_MUL_SCALAR) THEN
    ASM_REWRITE_TAC[RING_MATRIX_MUL] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]]);;


(* ------------------------------------------------------------------------- *)
(* The frame of a lift over the dual numbers with an ordinary line. Over a   *)
(* ring a, with P a 2 x 2 matrix of unit determinant and columns v1, v2: let *)
(* rh be a homomorphism of G to GL_2 of the dual numbers over a whose first  *)
(* component is upper triangular after conjugation by P, with a line a u     *)
(* stable under G modulo which the elements of isub act trivially, and let   *)
(* t0 in isub act on v1 by a scalar z0 with z0 - 1 a unit. Then rh is upper  *)
(* triangular in a frame d1, d2 with d1 on the line and d2 = (v2, 0): unit   *)
(* characters chi1, chi2 and a corner cn with the cocycle identities; chi2   *)
(* is 1 on isub, and the components of cn and the first component of chi2    *)
(* are read off from the conjugates by P of the two component matrices.      *)
(* ------------------------------------------------------------------------- *)

let DUAL_NUMBERS_ORDINARY_FRAME_2 = prove
 (`!(G:H group) (a:A ring) (rh:H->(A#A)^2^2) (P:A^2^2) (isub:H->bool)
    (u:num->A#A) t0.
        group_homomorphism (G,general_linear_group(dual_numbers_ring a)) rh /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        (!t. t IN group_carrier G
             ==> (ring_matrix_mul a (ring_matrix_inv a P)
                    (ring_matrix_mul a (ring_matrix_map FST (rh t)) P))$2$1 =
                 ring_0 a) /\
        u IN group_carrier(FST(free_module (dual_numbers_ring a)
                                           {i:num | i < 2})) /\
        (!t. t IN group_carrier G
             ==> ?z. z IN ring_carrier(dual_numbers_ring a) /\
                     matrix_action (dual_numbers_ring a) rh t u =
                     SND(free_module (dual_numbers_ring a) {i:num | i < 2})
                       z u) /\
        (!t v. t IN isub /\
               v IN group_carrier(FST(free_module (dual_numbers_ring a)
                                                  {i:num | i < 2}))
               ==> ?c. c IN ring_carrier(dual_numbers_ring a) /\
                       matrix_action (dual_numbers_ring a) rh t v =
                       group_mul (FST(free_module (dual_numbers_ring a)
                                                  {i:num | i < 2})) v
                         (SND(free_module (dual_numbers_ring a)
                                          {i:num | i < 2}) c u)) /\
        isub SUBSET group_carrier G /\ t0 IN isub /\
        ring_unit a
          (ring_sub a
             ((ring_matrix_mul a (ring_matrix_inv a P)
                (ring_matrix_mul a (ring_matrix_map FST (rh t0)) P))$1$1)
             (ring_1 a))
        ==> ?(d1:num->A#A) (d2:num->A#A) (chi1:H->A#A) (chi2:H->A#A)
             (cn:H->A#A).
              d1 IN group_carrier(FST(free_module (dual_numbers_ring a)
                                                  {j:num | j < 2})) /\
              d2 IN group_carrier(FST(free_module (dual_numbers_ring a)
                                                  {j:num | j < 2})) /\
              ring_unit (dual_numbers_ring a)
                (ring_sub (dual_numbers_ring a)
                   (ring_mul (dual_numbers_ring a) (d1 0) (d2 1))
                   (ring_mul (dual_numbers_ring a) (d1 1) (d2 0))) /\
              (!s. s IN group_carrier G
                   ==> chi1 s IN ring_carrier(dual_numbers_ring a) /\
                       chi2 s IN ring_carrier(dual_numbers_ring a) /\
                       cn s IN ring_carrier(dual_numbers_ring a) /\
                       ring_unit (dual_numbers_ring a) (chi1 s) /\
                       ring_unit (dual_numbers_ring a) (chi2 s) /\
                       matrix_action (dual_numbers_ring a) rh s d1 =
                       SND(free_module (dual_numbers_ring a) {j:num | j < 2})
                         (chi1 s) d1 /\
                       matrix_action (dual_numbers_ring a) rh s d2 =
                       group_mul (FST(free_module (dual_numbers_ring a)
                                                  {j:num | j < 2}))
                         (SND(free_module (dual_numbers_ring a)
                                          {j:num | j < 2}) (cn s) d1)
                         (SND(free_module (dual_numbers_ring a)
                                          {j:num | j < 2}) (chi2 s) d2) /\
                       ring_mul (dual_numbers_ring a) (chi1 s) (chi2 s) =
                       ring_matrix_det (dual_numbers_ring a) (rh s)) /\
              (!s t. s IN group_carrier G /\ t IN group_carrier G
                     ==> chi1(group_mul G s t) =
                         ring_mul (dual_numbers_ring a) (chi1 s) (chi1 t) /\
                         chi2(group_mul G s t) =
                         ring_mul (dual_numbers_ring a) (chi2 s) (chi2 t) /\
                         cn(group_mul G s t) =
                         ring_add (dual_numbers_ring a)
                           (ring_mul (dual_numbers_ring a) (chi1 s) (cn t))
                           (ring_mul (dual_numbers_ring a) (cn s)
                              (chi2 t))) /\
              (!t. t IN isub ==> chi2 t = ring_1 (dual_numbers_ring a)) /\
              (!t. t IN group_carrier G
                   ==> FST(cn t) =
                       (ring_matrix_mul a (ring_matrix_inv a P)
                          (ring_matrix_mul a (ring_matrix_map FST (rh t))
                             P))$1$2 /\
                       FST(chi2 t) =
                       (ring_matrix_mul a (ring_matrix_inv a P)
                          (ring_matrix_mul a (ring_matrix_map FST (rh t))
                             P))$2$2 /\
                       SND(cn t) =
                       (ring_matrix_mul a (ring_matrix_inv a P)
                          (ring_matrix_mul a (ring_matrix_map SND (rh t))
                             P))$1$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(t0:H) IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> ring_matrix (dual_numbers_ring a) ((rh:H->(A#A)^2^2) t)`
  (LABEL_TAC "rhm") THENL
   [UNDISCH_TAC
     `group_homomorphism (G,general_linear_group(dual_numbers_ring a))
                         (rh:H->(A#A)^2^2)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`dual_numbers_ring(a:A ring)`; `G:H group`;
                 `rh:H->(A#A)^2^2`] GROUP_MODULE_MATRIX_ACTION) THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  (* w1 = (first column of P, 0); inertia at t0 moves it along the line *)
  SUBGOAL_THEN
   `!i. i < 2 ==> (P:A^2^2)$(i+1)$1 IN ring_carrier a`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_matrix a (P:A^2^2)` THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `w1 = RESTRICTION {i:num | i < 2}
           (\i. (P:A^2^2)$(i+1)$1,ring_0(a:A ring))` THEN
  SUBGOAL_THEN
   `w1 IN group_carrier(FST(free_module (dual_numbers_ring a)
                                        {i:num | i < 2})) /\
    (w1:num->A#A) 0 = ((P:A^2^2)$1$1,ring_0(a:A ring)) /\
    w1 1 = (P$2$1,ring_0 a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "w1" THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM; ARITH] THEN
    MATCH_MP_TAC RESTRICTION_IN_FREE_MODULE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; IN_DUAL_NUMBERS_RING_CARRIER;
                FST; SND; RING_0] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t0:H`; `w1:num->A#A`] o check (fun th ->
    is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
    can (find_term ((=) `isub:H->bool`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:A#A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(u:num->A#A) 0 IN ring_carrier(dual_numbers_ring a) /\
    u 1 IN ring_carrier(dual_numbers_ring a) /\
    (w1:num->A#A) 0 IN ring_carrier(dual_numbers_ring a) /\
    w1 1 IN ring_carrier(dual_numbers_ring a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_MODULE_2_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add a (ring_mul a (FST(((rh:H->(A#A)^2^2) t0)$1$1))
                           ((P:A^2^2)$1$1))
               (ring_mul a (FST((rh t0)$1$2)) (P$2$1)) =
    ring_add a (P$1$1) (ring_mul a (FST(c1:A#A)) (FST((u:num->A#A) 0))) /\
    ring_add a (ring_mul a (FST((rh t0)$2$1)) (P$1$1))
               (ring_mul a (FST((rh t0)$2$2)) (P$2$1)) =
    ring_add a (P$2$1) (ring_mul a (FST c1) (FST(u 1)))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `c1:A#A`)) (concl th))) THEN
    DISCH_THEN(fun th -> MP_TAC(AP_TERM `\v:num->A#A. FST(v 1)` th) THEN
                         MP_TAC(AP_TERM `\v:num->A#A. FST(v 0)` th)) THEN
    REWRITE_TAC[FREE_MODULE_2_EXTENSIONAL_OPERATIONS] THEN
    MP_TAC(ISPECL [`dual_numbers_ring(a:A ring)`; `rh:H->(A#A)^2^2`;
                   `t0:H`; `w1:num->A#A`] MATRIX_ACTION_2_COMPONENTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "rhm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REWRITE_TAC[DUAL_NUMBERS_FST_SND_OPERATIONS; FST] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `P:A^2^2`;
                 `ring_matrix_map FST ((rh:H->(A#A)^2^2) t0)`]
    RING_MATRIX_CONJUGATE_COLUMN_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
    EXISTS_TAC `dual_numbers_ring(a:A ring)` THEN
    REWRITE_TAC[RING_HOMOMORPHISM_DUAL_NUMBERS_FST] THEN
    USE_THEN "rhm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the line: u is a unit multiple of (v1, s v2) *)
  MP_TAC(ISPECL
   [`a:A ring`; `P:A^2^2`; `u:num->A#A`;
    `(ring_matrix_mul a (ring_matrix_inv a P)
        (ring_matrix_mul a (ring_matrix_map FST ((rh:H->(A#A)^2^2) t0))
           (P:A^2^2)))$1$1`;
    `FST(c1:A#A)`] (CONJUNCT1 DUAL_NUMBERS_LINE_FRAME_2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`a:A ring`;
        `ring_matrix_mul a (ring_matrix_inv a P)
           (ring_matrix_mul a (ring_matrix_map FST ((rh:H->(A#A)^2^2) t0))
              (P:A^2^2))`] RING_MATRIX_2_ENTRIES_DET) THEN
      REWRITE_TAC[RING_MATRIX_MUL] THEN SIMP_TAC[];
      UNDISCH_TAC `(c1:A#A) IN ring_carrier(dual_numbers_ring a)` THEN
      SIMP_TAC[IN_DUAL_NUMBERS_RING_CARRIER];
      REWRITE_TAC[ARITH_RULE `i < 2 <=> i = 0 \/ i = 1`] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A#A` (X_CHOOSE_THEN `s:A`
   (X_CHOOSE_THEN `d1:num->A#A` (X_CHOOSE_THEN `d2:num->A#A`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhs(concl th) = `d1:num->A#A`)) THEN
  SUBGOAL_THEN `(w:A#A) IN ring_carrier(dual_numbers_ring a)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  (* d1 = w u spans the same stable line *)
  SUBGOAL_THEN
   `!t. t IN group_carrier G
        ==> ?z. z IN ring_carrier(dual_numbers_ring a) /\
                matrix_action (dual_numbers_ring a) (rh:H->(A#A)^2^2) t
                  (SND(free_module (dual_numbers_ring a) {i:num | i < 2})
                     w (u:num->A#A)) =
                SND(free_module (dual_numbers_ring a) {j:num | j < 2}) z
                  (SND(free_module (dual_numbers_ring a) {i:num | i < 2})
                     w u)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:H` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `t:H` o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 1 &&
      can (find_term ((=) `u:num->A#A`)) (concl th) &&
      not(can (find_term ((=) `isub:H->bool`)) (concl th)))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A#A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:A#A` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`dual_numbers_ring(a:A ring)`;
      `FST(free_module (dual_numbers_ring(a:A ring)) {i:num | i < 2})`;
      `SND(free_module (dual_numbers_ring(a:A ring)) {i:num | i < 2})`]
      MODULE_SMUL_SMUL_SYM) THEN
    REWRITE_TAC[PAIR; MODULE_FREE_MODULE] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the triangular form in the frame d1, d2 *)
  MP_TAC(ISPECL
   [`G:H group`; `dual_numbers_ring(a:A ring)`; `rh:H->(A#A)^2^2`;
    `SND(free_module (dual_numbers_ring a) {i:num | i < 2}) w
       (u:num->A#A)`; `d2:num->A#A`] MATRIX_ACTION_LINE_FRAME_2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi1:H->A#A` (X_CHOOSE_THEN `chi2:H->A#A`
   (X_CHOOSE_THEN `cn:H->A#A` (CONJUNCTS_THEN2 (LABEL_TAC "fr1")
     (CONJUNCTS_THEN2 (LABEL_TAC "fr2") (LABEL_TAC "fr3")))))) THEN
  MAP_EVERY EXISTS_TAC
   [`SND(free_module (dual_numbers_ring a) {i:num | i < 2}) w
       (u:num->A#A)`; `d2:num->A#A`; `chi1:H->A#A`; `chi2:H->A#A`;
    `cn:H->A#A`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fr1" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "fr2" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:H` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:H) IN group_carrier G` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "fr3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[RING_1] THEN
    X_GEN_TAC `v:num->A#A` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`t:H`; `v:num->A#A`] o check (fun th ->
      is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
      can (find_term ((=) `isub:H->bool`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:A#A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_mul (dual_numbers_ring a) (c:A#A)
        (ring_inv (dual_numbers_ring a) (w:A#A))` THEN
    ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
    MP_TAC(ISPECL [`dual_numbers_ring(a:A ring)`;
      `free_module (dual_numbers_ring(a:A ring)) {i:num | i < 2}`]
      MODULE_1_SMUL_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`dual_numbers_ring(a:A ring)`;
      `free_module (dual_numbers_ring(a:A ring)) {i:num | i < 2}`]
      MODULE_MUL_SMUL_GEN) THEN
    REWRITE_TAC[MODULE_FREE_MODULE] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[GSYM th; RING_MUL; RING_INV]) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
                 RING_MUL_RID];
    ALL_TAC] THEN
  X_GEN_TAC `t:H` THEN DISCH_TAC THEN
  USE_THEN "fr1" (MP_TAC o SPEC `t:H`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `P:A^2^2`; `s:A`;
    `SND(free_module (dual_numbers_ring a) {i:num | i < 2}) w
       (u:num->A#A)`; `d2:num->A#A`; `rh:H->(A#A)^2^2`; `t:H`;
    `(cn:H->A#A) t`; `(chi2:H->A#A) t`]
    (CONJUNCT2 DUAL_NUMBERS_LINE_FRAME_2)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* The lift of a point. For a ring homomorphism ps of rr to a ring b in      *)
(* which p^N = 0, a representation rho of G over rr and dres : Gc -> G: the  *)
(* lift s |-> ring_matrix_map ps (rho(dres s)) is a homomorphism to GL_2(b), *)
(* its kernel is a subgroup on which the lift is the matrix 1, and a         *)
(* cyclotomic determinant is e at every s that acts on the p^N-th roots of   *)
(* unity by z |-> z^e.                                                       *)
(* ------------------------------------------------------------------------- *)

let POINT_LIFT_TRIVIAL_DET_CYCLOTOMIC = prove
 (`!(G:H group) (rr:R ring) (b:B ring) (ps:R->B) (rho:H->R^2^2) p
    (c:C ring) hp (dres:(C->C)->H) N.
        ring_homomorphism(rr,b) ps /\
        group_homomorphism (G,general_linear_group rr) rho /\
        group_homomorphism(galois_group(padic_integer_ring p,c)
          (hp o padic_integer_inclusion p),G) dres /\
        (!s e a.
            s IN group_carrier(galois_group(padic_integer_ring p,c)
              (hp o padic_integer_inclusion p)) /\
            (!z. z IN ring_carrier c /\ ring_pow c z (p EXP e) = ring_1 c
                 ==> s z = ring_pow c z a)
            ==> ring_sub b
                  (ring_matrix_det b (ring_matrix_map ps (rho(dres s))))
                  (ring_of_num b a) IN
                ideal_generated b {ring_of_num b (p EXP e)}) /\
        ring_of_num b (p EXP N) = ring_0 b
        ==> group_homomorphism
              (galois_group(padic_integer_ring p,c)
                 (hp o padic_integer_inclusion p),
               general_linear_group b)
              (\s. ring_matrix_map ps (rho(dres s))) /\
            lift_kernel (galois_group(padic_integer_ring p,c)
                           (hp o padic_integer_inclusion p))
              (dimindex(:2)) b
              (\s. matrix_action b (\gg. ring_matrix_map ps (rho gg))
                     (dres s)) subgroup_of
            galois_group(padic_integer_ring p,c)
              (hp o padic_integer_inclusion p) /\
            (!s. s IN lift_kernel (galois_group(padic_integer_ring p,c)
                                     (hp o padic_integer_inclusion p))
                        (dimindex(:2)) b
                        (\s. matrix_action b
                               (\gg. ring_matrix_map ps (rho gg)) (dres s))
                 ==> ring_matrix_map ps (rho(dres s)) = ring_matrix_1 b) /\
            (!s e. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                        (hp o padic_integer_inclusion p)) /\
                   (!z. z IN ring_carrier c /\
                        ring_pow c z (p EXP N) = ring_1 c
                        ==> s z = ring_pow c z e)
                   ==> ring_matrix_det b (ring_matrix_map ps (rho(dres s))) =
                       ring_of_num b e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (G,general_linear_group b)
      (\gg:H. ring_matrix_map (ps:R->B) ((rho:H->R^2^2) gg))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `rr:R ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
      (galois_group(padic_integer_ring p,(c:C ring))
         (hp o padic_integer_inclusion p),
       general_linear_group b)
      (\s. ring_matrix_map (ps:R->B) ((rho:H->R^2^2) ((dres:(C->C)->H) s)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\s. ring_matrix_map (ps:R->B) ((rho:H->R^2^2) ((dres:(C->C)->H) s))) =
      (\gg. ring_matrix_map ps (rho gg)) o dres`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `G:H group` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. matrix_action b (\gg. ring_matrix_map (ps:R->B) ((rho:H->R^2^2) gg))
           ((dres:(C->C)->H) s)) =
    matrix_action b (\s. ring_matrix_map ps (rho(dres s)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; matrix_action]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC LIFT_KERNEL_SUBGROUP THEN
    MATCH_MP_TAC GROUP_MODULE_MATRIX_ACTION THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[lift_kernel; IN_ELIM_THM] THEN X_GEN_TAC `s:C->C` THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`b:B ring`;
      `\s. ring_matrix_map (ps:R->B) ((rho:H->R^2^2) ((dres:(C->C)->H) s))`;
      `s:C->C`] MATRIX_ACTION_TRIVIAL_IMP_MATRIX_1) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`galois_group(padic_integer_ring p,(c:C ring))
         (hp o padic_integer_inclusion p)`;
      `b:B ring`;
      `\s. ring_matrix_map (ps:R->B) ((rho:H->R^2^2) ((dres:(C->C)->H) s))`;
      `s:C->C`] GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:C->C`; `e:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:C->C`; `N:num`; `e:num`] o
      check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
    ASM_REWRITE_TAC[IDEAL_GENERATED_0; IN_SING] THEN
    SIMP_TAC[RING_SUB_EQ_0; RING_MATRIX_DET; RING_OF_NUM]]);;


(* ------------------------------------------------------------------------- *)
(* The point x0 o th modulo m^(n+1). When p^N = 0 in l / m^(n+1), the        *)
(* representation x0 o th o rho o dres over l is trivial modulo m^(n+1) on   *)
(* an open subgroup of Gc, and its determinant is e modulo m^(n+1) at every  *)
(* s that acts on the p^N-th roots of unity by z |-> z^e: the hypotheses on  *)
(* the determinant and on the kernel at the point with second component 0.   *)
(* ------------------------------------------------------------------------- *)

let POINT_QUOTIENT_OPEN_TRIVIAL_DET_CYCLOTOMIC_REP = prove
 (`!(G:H group) (l:L ring) m (rr:R ring) (h:L->R) (t:T ring) (th:R->T)
    (x0:T->L) (rho:H->R^2^2) p (c:C ring) hp (dres:(C->C)->H) n N.
        ring_homomorphism(rr,t) th /\ ring_homomorphism(t,l) x0 /\
        group_homomorphism (G,general_linear_group rr) rho /\
        (!n ps s e a.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p)) /\
            (!z. z IN ring_carrier c /\ ring_pow c z (p EXP e) = ring_1 c
                 ==> s z = ring_pow c z a)
            ==> ring_sub (dual_numbers_ring (quotient_ring l (ideal_pow l m
              (SUC n))))
                  (ring_matrix_det (dual_numbers_ring (quotient_ring l
                    (ideal_pow l m (SUC n))))
                     (ring_matrix_map ps (rho(dres s))))
                  (ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) a) IN
                ideal_generated (dual_numbers_ring (quotient_ring l (ideal_pow
                  l m (SUC n))))
                  {ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) (p EXP e)}) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n))))
            ==> open_in (krull_topology(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p))
                  (lift_kernel (galois_group(padic_integer_ring p,c) (hp o
                    padic_integer_inclusion p))
                     (dimindex(:2)) (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                     (\s. matrix_action (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                            (\gg. ring_matrix_map ps (rho gg)) (dres s)))) /\
        group_homomorphism(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p),G) dres /\
        ring_of_num (quotient_ring l (ideal_pow l m (SUC n))) (p EXP N) =
        ring_0 (quotient_ring l (ideal_pow l m (SUC n)))
        ==> ?U. U subgroup_of galois_group(padic_integer_ring p,c)
                                (hp o padic_integer_inclusion p) /\
                open_in (krull_topology(padic_integer_ring p,c)
                           (hp o padic_integer_inclusion p)) U /\
                (!s. s IN U
                     ==> ring_matrix_map
                           (ring_coset l (ideal_pow l m (SUC n)))
                           (ring_matrix_map (x0 o th) (rho(dres s))) =
                         ring_matrix_1
                           (quotient_ring l (ideal_pow l m (SUC n)))) /\
                (!s e. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                           (hp o padic_integer_inclusion p)) /\
                       (!z. z IN ring_carrier c /\
                            ring_pow c z (p EXP N) = ring_1 c
                            ==> s z = ring_pow c z e)
                       ==> ring_coset l (ideal_pow l m (SUC n))
                             (ring_matrix_det l
                               (ring_matrix_map (x0 o th) (rho(dres s)))) =
                           ring_of_num
                             (quotient_ring l (ideal_pow l m (SUC n))) e)`,
  let GVAR_TAC (f:(string->term)->tactic) : tactic =
    fun (asl,w as gl) ->
      let fv = itlist (union o frees o concl o snd) asl (frees w) in
      f (fun nm -> find (fun t -> fst(dest_var t) = nm) fv) gl in
  let has_const nm th =
    can (find_term (fun t -> try fst(dest_const t) = nm
                             with Failure _ -> false)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier(galois_group(padic_integer_ring p,c)
                             (hp o padic_integer_inclusion p))
         ==> (dres:(C->C)->H) s IN group_carrier G) /\
    (!gg. gg IN group_carrier G ==> ring_matrix rr ((rho:H->R^2^2) gg))`
  (CONJUNCTS_THEN2 (LABEL_TAC "dres") (LABEL_TAC "rhom")) THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]
       o
        check (fun th -> try rand(concl th) = `dres:(C->C)->H`
                         with Failure _ -> false)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]
        o
        check (fun th -> try rand(concl th) = `rho:H->R^2^2`
                         with Failure _ -> false)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM]
        THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(rr,l) ((x0:T->L) o (th:R->T)) /\
    ring_homomorphism(l,quotient_ring l (ideal_pow l m (SUC n)))
      (ring_coset (l:L ring) (ideal_pow l m (SUC n)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
      EXISTS_TAC `t:T ring` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  (* the point with second component 0 *)
  ABBREV_TAC
   `ps0 = \y:R. ring_coset (l:L ring) (ideal_pow l m (SUC n))
                  ((x0:T->L) ((th:R->T) y)),
                ring_0(quotient_ring l (ideal_pow l m (SUC n)))` THEN
  SUBGOAL_THEN
   `ring_homomorphism
      (rr,dual_numbers_ring(quotient_ring l (ideal_pow l m (SUC n))))
      (ps0:R->(L->bool)#(L->bool)) /\
    (!y. FST(ps0 y) =
         ring_coset (l:L ring) (ideal_pow l m (SUC n))
           ((x0:T->L) ((th:R->T) y))) /\
    (!y. SND((ps0:R->(L->bool)#(L->bool)) y) =
         ring_0(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ps0" THEN REWRITE_TAC[FST; SND] THEN
    SUBGOAL_THEN
     `(\y:R. ring_coset (l:L ring) (ideal_pow l m (SUC n))
               ((x0:T->L) ((th:R->T) y)),
             ring_0(quotient_ring l (ideal_pow l m (SUC n)))) =
      (\x. x,ring_0(quotient_ring l (ideal_pow l m (SUC n)))) o
      ring_coset l (ideal_pow l m (SUC n)) o (x0 o th)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `quotient_ring (l:L ring) (ideal_pow l m (SUC n))` THEN
    REWRITE_TAC[RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_of_num
      (dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))
      (p EXP N) =
    ring_0 (dual_numbers_ring(quotient_ring l (ideal_pow l m (SUC n))))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DUAL_NUMBERS_RING_OF_NUM; DUAL_NUMBERS_RING];
    ALL_TAC] THEN

  (* its lift: kernel and determinant *)
  GVAR_TAC(fun v -> MP_TAC(ISPECL
   [v "G"; v "rr";
    `dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
    v "ps0"; v "rho"; v "p"; v "c"; v "hp"; v "dres"; v "N"]
   POINT_LIFT_TRIVIAL_DET_CYCLOTOMIC)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      length(fst(strip_forall(concl th))) = 5)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "triv") (LABEL_TAC "pdet")))) THEN
  SUBGOAL_THEN
   `!M. ring_matrix rr M
        ==> ring_matrix_map (ring_coset (l:L ring) (ideal_pow l m (SUC n)))
              (ring_matrix_map ((x0:T->L) o (th:R->T)) (M:R^2^2)) =
            ring_matrix_map FST
              (ring_matrix_map (ps0:R->(L->bool)#(L->bool)) M)`
  (LABEL_TAC "fstmap") THENL
   [X_GEN_TAC `M:R^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`rr:R ring`;
      `\y:R. ring_coset (l:L ring) (ideal_pow l m (SUC n))
               ((x0:T->L) ((th:R->T) y))`;
      `ring_coset (l:L ring) (ideal_pow l m (SUC n))`;
      `(x0:T->L) o (th:R->T)`; `M:R^2^2`]
     RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    MP_TAC(ISPECL
     [`rr:R ring`;
      `\y:R. ring_coset (l:L ring) (ideal_pow l m (SUC n))
               ((x0:T->L) ((th:R->T) y))`;
      `FST:(L->bool)#(L->bool)->(L->bool)`;
      `ps0:R->(L->bool)#(L->bool)`; `M:R^2^2`]
     RING_MATRIX_MAP_MAP_COMPATIBLE) THEN
    ASM_REWRITE_TAC[o_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC
   `lift_kernel (galois_group(padic_integer_ring p,(c:C ring))
                  (hp o padic_integer_inclusion p))
      (dimindex(:2))
      (dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))
      (\s. matrix_action
             (dual_numbers_ring(quotient_ring l (ideal_pow l m (SUC n))))
             (\gg. ring_matrix_map (ps0:R->(L->bool)#(L->bool))
                     ((rho:H->R^2^2) gg))
             ((dres:(C->C)->H) s))` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && has_const "open_in" th)) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:C->C` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,(c:C ring))
                                 (hp o padic_integer_inclusion p))`
    ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC[lift_kernel; IN_ELIM_THM] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "dres" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
     `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,(c:C ring))
                                 (hp o padic_integer_inclusion p))`))) THEN
    USE_THEN "rhom" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
     `(dres:(C->C)->H) s IN group_carrier G`))) THEN
    USE_THEN "fstmap" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "triv" (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC RING_MATRIX_MAP_1 THEN
    REWRITE_TAC[RING_HOMOMORPHISM_DUAL_NUMBERS_FST];
    MAP_EVERY X_GEN_TAC [`s:C->C`; `e:num`] THEN STRIP_TAC THEN
    USE_THEN "dres" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
     `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,(c:C ring))
                                 (hp o padic_integer_inclusion p))`))) THEN
    USE_THEN "rhom" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
     `(dres:(C->C)->H) s IN group_carrier G`))) THEN
    USE_THEN "pdet" (MP_TAC o SPECL [`s:C->C`; `e:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `FST:(L->bool)#(L->bool)->(L->bool)`) THEN
    MP_TAC(ISPECL
     [`dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
      `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
      `FST:(L->bool)#(L->bool)->(L->bool)`;
      `ring_matrix_map (ps0:R->(L->bool)#(L->bool))
         ((rho:H->R^2^2) ((dres:(C->C)->H) s))`]
     RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[RING_HOMOMORPHISM_DUAL_NUMBERS_FST] THEN
      MATCH_MP_TAC RING_MATRIX_MAP THEN EXISTS_TAC `rr:R ring` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM
      (ISPEC `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`
         RING_HOMOMORPHISM_DUAL_NUMBERS_FST)] THEN
    USE_THEN "fstmap" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
     `ring_matrix rr ((rho:H->R^2^2) ((dres:(C->C)->H) s))`))]) THEN
    MP_TAC(ISPECL
     [`l:L ring`; `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
      `ring_coset (l:L ring) (ideal_pow l m (SUC n))`;
      `ring_matrix_map ((x0:T->L) o (th:R->T))
         ((rho:H->R^2^2) ((dres:(C->C)->H) s))`]
     RING_MATRIX_DET_MAP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MATRIX_MAP THEN
      EXISTS_TAC `rr:R ring` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN SIMP_TAC[]]]);;


(* ------------------------------------------------------------------------- *)
(* A functional whose point has a flat module. If f is given on the classes  *)
(* of the kernel of x0 o th by the second component of a point ps, and the   *)
(* module of the lift of ps is flat, then ps kills the kernel of th and f    *)
(* vanishes on the classes of the y with th y in the square of the kernel of *)
(* x0 (COTANGENT_FUNCTION_VANISHES_KERNEL).                                  *)
(* ------------------------------------------------------------------------- *)

let COTANGENT_FUNCTION_VANISHES_FLAT_REP = prove
 (`!(l:L ring) m (rr:R ring) (h:L->R) (t:T ring) (th:R->T) (x0:T->L)
    (rho:H->R^2^2) p (c:C ring) hp (dres:(C->C)->H) n ps f.
        ring_homomorphism(rr,t) th /\ ring_homomorphism(t,l) x0 /\
        IMAGE th (ring_carrier rr) = ring_carrier t /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            flat_galois_module (padic_integer_ring p,c)
              (hp o padic_integer_inclusion p)
              (FST(free_module (dual_numbers_ring (quotient_ring l (ideal_pow l
                m (SUC n)))) {j | j < dimindex(:2)}))
              (matrix_action (dual_numbers_ring (quotient_ring l (ideal_pow l m
                (SUC n))))
                 (\s. ring_matrix_map ps (rho(dres s))))
            ==> !y. y IN ring_carrier rr /\ th y = ring_0 t
                    ==> ps y = ring_0 (dual_numbers_ring (quotient_ring l
                      (ideal_pow l m (SUC n))))) /\
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            flat_galois_module (padic_integer_ring p,c)
              (hp o padic_integer_inclusion p)
              (FST(free_module (dual_numbers_ring (quotient_ring l (ideal_pow l
                m (SUC n)))) {j | j < dimindex(:2)}))
              (matrix_action (dual_numbers_ring (quotient_ring l (ideal_pow l m
                (SUC n))))
                 (\s. ring_matrix_map ps (rho(dres s))))
            /\
        (!a. a IN ring_kernel(rr,l) (x0 o th)
             ==> f(right_coset
                     (subgroup_generated (ring_additive_group rr)
                        (ring_kernel(rr,l) (x0 o th)))
                     (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2) a) =
                 SND(ps a))
        ==> !a. a IN ring_kernel(rr,l) (x0 o th) /\
                th a IN ideal_pow t (ring_kernel(t,l) x0) 2
                ==> f(right_coset
                        (subgroup_generated (ring_additive_group rr)
                           (ring_kernel(rr,l) (x0 o th)))
                        (ideal_pow rr (ring_kernel(rr,l) (x0 o th)) 2) a) =
                    ring_0 (quotient_ring l (ideal_pow l m (SUC n)))`,
  let has_const nm th =
    can (find_term (fun t -> try fst(dest_const t) = nm
                             with Failure _ -> false)) (concl th) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC COTANGENT_FUNCTION_VANISHES_KERNEL THEN
  EXISTS_TAC `SND o (ps:R->(L->bool)#(L->bool))` THEN
  ASM_REWRITE_TAC[o_THM] THEN
  X_GEN_TAC `a:R` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `ps:R->(L->bool)#(L->bool)`] o
    check (fun th -> is_forall(concl th) &&
                     has_const "flat_galois_module" th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `a:R`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DUAL_NUMBERS_RING; SND]);;


(* ------------------------------------------------------------------------- *)
(* The corner of the point x0 o th. For all large N and zeta of order p^N    *)
(* the corner cocycle s |-> (P0^-1 X(s) P0)$1$2 modulo m^(n+1), X = x0 o th  *)
(* o rho o dres, has Kummer data on inertia with valuation sum 0: the corner *)
(* identity PADIC_CORNER_KUMMER_VALUATION at sg gives (alpha^2 - 1) v = 0    *)
(* for the valuation sum v at the deeper level m^(n+1+d), d the loss of      *)
(* m-adic order in a division by alpha^2 - 1 (PID_LOCAL_IDEAL_POW_CANCEL);   *)
(* the point at that level is trivial on an open subgroup and has            *)
(* cyclotomic determinant (POINT_QUOTIENT_OPEN_TRIVIAL_DET_CYCLOTOMIC_REP).  *)
(* ------------------------------------------------------------------------- *)

let POINT_KUMMER_VALUATION_ZERO_REP = prove
 (`!(G:H group) (k:K ring) (l:L ring) (pl:L->K) m (rr:R ring) (h:L->R)
    (t:T ring) (th:R->T) (x0:T->L) (rho:H->R^2^2) p (c:C ring) hp gv
    (dres:(C->C)->H) (P0:L^2^2) alpha (sg:C->C) n.
        residue_map (l,k) pl /\ FINITE(ring_carrier k) /\
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        ring_homomorphism(rr,t) th /\ ring_homomorphism(t,l) x0 /\
        group_homomorphism (G,general_linear_group rr) rho /\
        (!n ps s e a.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p)) /\
            (!z. z IN ring_carrier c /\ ring_pow c z (p EXP e) = ring_1 c
                 ==> s z = ring_pow c z a)
            ==> ring_sub (dual_numbers_ring (quotient_ring l (ideal_pow l m
              (SUC n))))
                  (ring_matrix_det (dual_numbers_ring (quotient_ring l
                    (ideal_pow l m (SUC n))))
                     (ring_matrix_map ps (rho(dres s))))
                  (ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) a) IN
                ideal_generated (dual_numbers_ring (quotient_ring l (ideal_pow
                  l m (SUC n))))
                  {ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) (p EXP e)}) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n))))
            ==> open_in (krull_topology(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p))
                  (lift_kernel (galois_group(padic_integer_ring p,c) (hp o
                    padic_integer_inclusion p))
                     (dimindex(:2)) (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                     (\s. matrix_action (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                            (\gg. ring_matrix_map ps (rho gg)) (dres s)))) /\
        prime p /\ ~(p = 2) /\ ring_of_num l p IN m /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hp /\
        nonarchimedean_absolute_value c gv /\
        (!x. x IN ring_carrier c
             ==> (gv x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (hp o padic_integer_inclusion p) x)) /\
        group_homomorphism(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p),G) dres /\
        ring_matrix l P0 /\ ring_unit l (ring_matrix_det l P0) /\
        (!s. s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p))
             ==> ring_matrix_vector_mul l
                   (ring_matrix_map (x0 o th) (rho(dres s))) (lambda i. P0$i$1)
                     IN
                 ring_vector_line l (lambda i. P0$i$1)) /\
        (!s x. s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ gv y <= &1
                    ==> gv(ring_sub c (s y) y) < &1) /\
               ring_vector l x
               ==> ((lambda i. ring_sub l
                       (ring_matrix_vector_mul l
                          (ring_matrix_map (x0 o th) (rho(dres s))) x$i)
                       (x$i)):L^2) IN
                   ring_vector_line l (lambda i. P0$i$1)) /\
        sg IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p)) /\
        alpha IN ring_carrier l /\
        (!x. ring_vector l x
             ==> ((lambda i. ring_sub l
                     (ring_matrix_vector_mul l
                        (ring_matrix_map (x0 o th) (rho(dres sg))) x$i)
                     (ring_mul l alpha (x$i))):L^2) IN
                 ring_vector_line l (lambda i. P0$i$1)) /\
        ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l)
        ==> ?N0. !N zeta.
              N0 <= N /\ zeta IN ring_carrier c /\ ring_order c zeta = p EXP N
              ==> ring_of_num (quotient_ring l (ideal_pow l m (SUC n)))
                    (p EXP N) =
                  ring_0 (quotient_ring l (ideal_pow l m (SUC n))) /\
                  (?nk (bk:num->C) (nnk:num->num) (uk:num->C)
                    (ak:num->L->bool).
                     (!i. 1 <= i /\ i <= nk
                          ==> bk i IN ring_carrier c /\
                              uk i IN ring_carrier c /\ gv(uk i) = &1 /\
                              (!s. s IN group_carrier
                                     (galois_group(padic_integer_ring p,c)
                                       (hp o padic_integer_inclusion p)) /\
                                   (!y. y IN ring_carrier c /\ gv y <= &1
                                        ==> gv(ring_sub c (s y) y) < &1)
                                   ==> s(uk i) = uk i) /\
                              ring_pow c (bk i) (p EXP N) =
                              ring_mul c (ring_pow c (ring_of_num c p) (nnk i))
                                (uk i) /\
                              ak i IN
                              ring_carrier
                                (quotient_ring l (ideal_pow l m (SUC n)))) /\
                     (!s kx. s IN group_carrier
                                (galois_group(padic_integer_ring p,c)
                                  (hp o padic_integer_inclusion p)) /\
                             (!y. y IN ring_carrier c /\ gv y <= &1
                                  ==> gv(ring_sub c (s y) y) < &1) /\
                             (!i. 1 <= i /\ i <= nk
                                  ==> s(bk i) =
                                      ring_mul c (ring_pow c zeta (kx i))
                                        (bk i))
                             ==> ring_coset l (ideal_pow l m (SUC n))
                                   ((ring_matrix_mul l (ring_matrix_inv l P0)
                                       (ring_matrix_mul l
                                          (ring_matrix_map (x0 o th)
                                             (rho(dres s))) P0))$1$2) =
                                 ring_sum
                                   (quotient_ring l (ideal_pow l m (SUC n)))
                                   (1..nk)
                                   (\i. ring_mul
                                          (quotient_ring l
                                             (ideal_pow l m (SUC n)))
                                          (ring_of_num
                                             (quotient_ring l
                                                (ideal_pow l m (SUC n)))
                                             (kx i))
                                          (ak i))) /\
                     ring_sum (quotient_ring l (ideal_pow l m (SUC n))) (1..nk)
                       (\i. ring_mul (quotient_ring l (ideal_pow l m (SUC n)))
                              (ring_of_num
                                 (quotient_ring l (ideal_pow l m (SUC n)))
                                 (nnk i))
                              (ak i)) =
                     ring_0 (quotient_ring l (ideal_pow l m (SUC n))))`,
  let GVAR_TAC (f:(string->term)->tactic) : tactic =
    fun (asl,w as gl) ->
      let fv = itlist (union o frees o concl o snd) asl (frees w) in
      f (fun nm -> find (fun t -> fst(dest_var t) = nm) fv) gl in

  REPEAT GEN_TAC THEN SPEC_TAC(`t:T ring`,`tq:T ring`) THEN GEN_TAC THEN
  STRIP_TAC THEN
  (* l is noetherian; the powers of m lie in m, and m in the kernel of pl *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_NOETHERIAN_RING) THEN
  SUBGOAL_THEN
   `ring_ideal (l:L ring) m /\
    (!M. 1 <= M ==> ideal_pow l m M SUBSET m) /\
    m SUBSET ring_kernel (l,k) (pl:L->K)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mpow")
    ASSUME_TAC)) THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `1`; `M:num`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET];
      MP_TAC(ISPECL [`l:L ring`; `m:L->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
      SIMP_TAC[residue_map; SUBSET_REFL]];
    ALL_TAC] THEN
  (* d: the loss of m-adic order in a division by alpha^2 - 1 *)
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`;
                 `ring_sub l (ring_pow l alpha 2) (ring_1 l):L`]
    PID_LOCAL_IDEAL_POW_CANCEL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (LABEL_TAC "cancel")) THEN
  EXISTS_TAC `SUC n + d` THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `zeta:C`] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_OF_NUM_EXP_QUOTIENT_IDEAL_POW THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* the deeper level m^(SUC n + d) *)
  SUBGOAL_THEN
   `ring_ideal l (ideal_pow (l:L ring) m (SUC n + d)) /\
    ideal_pow (l:L ring) m (SUC n + d) SUBSET ring_kernel (l,k) (pl:L->K) /\
    artinian_ring (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))) /\
    ring_of_num (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))) (p EXP
      N)
      = ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))) /\
    ring_homomorphism(l,quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))
      (ring_coset l (ideal_pow (l:L ring) m (SUC n + d)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    SUBGOAL_THEN `ideal_pow (l:L ring) m (SUC n + d) SUBSET m` ASSUME_TAC THENL
     [USE_THEN "mpow" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `m:L->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_LOCAL_POW THEN
      MAP_EVERY EXISTS_TAC [`m:L->bool`; `SUC n + d`] THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL];
      REWRITE_TAC[ADD_CLAUSES] THEN
      MATCH_MP_TAC RING_OF_NUM_EXP_QUOTIENT_IDEAL_POW THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  (* the point at that level: an open subgroup and the determinant *)
  GVAR_TAC(fun v -> MP_TAC(PURE_REWRITE_RULE[ARITH_RULE `SUC(n + d) = SUC n +
    d`]
   (ISPECL
    [v "G"; v "l"; v "m"; v "rr"; v "h"; v "tq"; v "th"; v "x0"; v "rho";
     v "p"; v "c"; v "hp"; v "dres"; `n + d:num`; v "N"]
    POINT_QUOTIENT_OPEN_TRIVIAL_DET_CYCLOTOMIC_REP))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(C->C)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "U1")
    (LABEL_TAC "Udet"))))) THEN
  (* X(t) = x0 o th o rho o dres is a homomorphism to GL_2(l) *)
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(padic_integer_ring p,c) (hp o padic_integer_inclusion p),
      general_linear_group l)
     (\t. ring_matrix_map ((x0:T->L) o th)
            ((rho:H->R^2^2) ((dres:(C->C)->H) t)))`
  (LABEL_TAC "xgl") THENL
   [SUBGOAL_THEN
     `(\t. ring_matrix_map ((x0:T->L) o th)
            ((rho:H->R^2^2) ((dres:(C->C)->H) t))) =
      (\gg. ring_matrix_map (x0 o th) (rho gg)) o dres`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `G:H group` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `rr:R ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tq:T ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                             (hp o padic_integer_inclusion p))
        ==> ring_matrix l
          (ring_matrix_map ((x0:T->L) o th)
                             ((rho:H->R^2^2)
                              ((dres:(C->C)->H) t)))`
  (LABEL_TAC "xmat") THENL
   [USE_THEN "xgl" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the frame yf(t) = P0^-1 X(t) P0 over l *)
  ABBREV_TAC
   `yf = \t. ring_matrix_mul (l:L ring) (ring_matrix_inv l P0)
              (ring_matrix_mul l
               (ring_matrix_map ((x0:T->L) o th)
                 ((rho:H->R^2^2) ((dres:(C->C)->H) t)))
                   P0)` THEN
  MP_TAC(ISPECL
   [`galois_group(padic_integer_ring p,(c:C ring))
       (hp o padic_integer_inclusion p)`;
    `l:L ring`;
    `\t. ring_matrix_map ((x0:T->L) o th)
           ((rho:H->R^2^2) ((dres:(C->C)->H) t))`;
    `P0:L^2^2`; `yf:(C->C)->L^2^2`] RING_MATRIX_CONJUGATE_LINE_FRAME_2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "xgl" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "yf" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yb") (CONJUNCTS_THEN2
   (LABEL_TAC "ym") (CONJUNCTS_THEN2 (LABEL_TAC "yz") (LABEL_TAC "y1")))) THEN
  SUBGOAL_THEN
   `(!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                             (hp o padic_integer_inclusion p)) /\
         (!y. y IN ring_carrier c /\ (gv:C->real) y <= &1
              ==> gv(ring_sub c (t y) y) < &1)
         ==> ((yf:(C->C)->L^2^2) t)$2$2 = ring_1 l) /\
    ((yf:(C->C)->L^2^2) sg)$2$2 = alpha`
  (CONJUNCTS_THEN2 (LABEL_TAC "y22i") (LABEL_TAC "y22s")) THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "y1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_vector"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "yz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the diagonal and the corner modulo m^(SUC n + d) *)
  USE_THEN "yb" (fun yb ->
  USE_THEN "ym" (fun ym ->
  FIRST_ASSUM(fun cjh ->
    if concl cjh <>
      `ring_homomorphism(l,quotient_ring (l:L ring) (ideal_pow l m (SUC n +
        d)))
       (ring_coset l (ideal_pow (l:L ring) m (SUC n + d)))`
    then failwith "cjh" else
    let hmul = MATCH_MP RING_HOMOMORPHISM_MUL cjh
    and hadd = MATCH_MP RING_HOMOMORPHISM_ADD cjh
    and hin = MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_HOMOMORPHISM_IN_CARRIER)
                cjh in
    SUBGOAL_THEN
     `(!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                               (hp o padic_integer_inclusion p))
           ==> ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
             (((yf:(C->C)->L^2^2) t)$1$1) IN
               ring_carrier(quotient_ring (l:L ring)
                            (ideal_pow l m (SUC n + d))) /\
               ring_coset l (ideal_pow (l:L ring) m (SUC n + d)) ((yf t)$2$2)
                 IN
                 ring_carrier(quotient_ring (l:L ring)
                              (ideal_pow l m (SUC n + d))) /\
               ring_coset l (ideal_pow (l:L ring) m (SUC n + d)) ((yf t)$1$2)
                 IN
                 ring_carrier(quotient_ring (l:L ring)
                              (ideal_pow l m (SUC n + d))) /\
               ring_unit (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))
                 (ring_coset l (ideal_pow (l:L ring) m (SUC n + d)) ((yf
                   t)$1$1))
                   /\
               ring_unit (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))
                 (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                  ((yf t)$2$2))) /\
      (!s t. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (hp o padic_integer_inclusion p)) /\
             t IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (hp o padic_integer_inclusion p))
             ==> ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                   (((yf:(C->C)->L^2^2)
                      (group_mul (galois_group(padic_integer_ring p,c)
                                   (hp o padic_integer_inclusion p)) s t))$1$1)
                                     =
                 ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n +
                   d)))
                   (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                    ((yf s)$1$1))
                   (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                    ((yf t)$1$1)) /\
                 ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                   ((yf (group_mul (galois_group(padic_integer_ring p,c)
                                    (hp o padic_integer_inclusion p)) s
                                      t))$2$2) =
                 ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n +
                   d)))
                   (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                    ((yf s)$2$2))
                   (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                    ((yf t)$2$2)) /\
                 ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                   ((yf (group_mul (galois_group(padic_integer_ring p,c)
                                    (hp o padic_integer_inclusion p)) s
                                      t))$1$2) =
                 ring_add (quotient_ring (l:L ring) (ideal_pow l m (SUC n +
                   d)))
                   (ring_mul
                    (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))
                      (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                       ((yf s)$1$1))
                      (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                       ((yf t)$1$2)))
                   (ring_mul
                    (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))
                      (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                       ((yf s)$1$2))
                      (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                       ((yf t)$2$2)))) /\
      (!s e. s IN group_carrier(galois_group(padic_integer_ring p,c)
                                 (hp o padic_integer_inclusion p)) /\
             (!z. z IN ring_carrier c /\ ring_pow c z (p EXP N) = ring_1 c
                  ==> s z = ring_pow c z e)
             ==> ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n +
               d)))
               (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                (((yf:(C->C)->L^2^2) s)$1$1))
                   (ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
                    ((yf s)$2$2)) =
                 ring_of_num
                   (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))) e)`
    (CONJUNCTS_THEN2 (LABEL_TAC "cin") (CONJUNCTS_THEN2 (LABEL_TAC "cmul")
      (LABEL_TAC "cdet"))) THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP yb) THEN
        ASM_SIMP_TAC[hin] THEN CONJ_TAC THEN
        MATCH_MP_TAC RING_UNIT_HOMOMORPHIC_IMAGE THEN
        EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`] THEN STRIP_TAC THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP yb o check (fun th ->
          concl th = `(s:C->C) IN group_carrier(galois_group
            (padic_integer_ring p,c) (hp o padic_integer_inclusion p))`)) THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP yb o check (fun th ->
          concl th = `(t:C->C) IN group_carrier(galois_group
            (padic_integer_ring p,c) (hp o padic_integer_inclusion p))`)) THEN
        ASM_SIMP_TAC[ym; hmul; hadd; RING_MUL];
        MAP_EVERY X_GEN_TAC [`s:C->C`; `e:num`] THEN STRIP_TAC THEN
        FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP yb) THEN
        ASM_SIMP_TAC[GSYM hmul] THEN USE_THEN "Udet" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC]))) THEN
  (* the quotient l / m^(SUC n + d) is finite *)
  SUBGOAL_THEN
    `FINITE(ring_carrier(quotient_ring (l:L ring) (ideal_pow l m (SUC n +
      d))))`
      ASSUME_TAC THENL
   [MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_FINITE THEN
    MAP_EVERY EXISTS_TAC
     [`l:L ring`; `k:K ring`; `pl:L->K`;
      `ring_coset l (ideal_pow (l:L ring) m (SUC n + d)) o I`;
      `ring_quotient_lift l (ideal_pow (l:L ring) m (SUC n + d)) (pl:L->K)`]
        THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_ARTINIAN_QUOTIENT THEN
    ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  (* Kummer data for the corner cocycle modulo m^(SUC n + d) *)
  GVAR_TAC(fun v -> MP_TAC(ISPECL
    [v "p"; v "c"; v "hp"; v "gv"; v "N"; v "zeta"]
    (INST_TYPE [`:L->bool`,`:R`; `:L->bool`,`:S`]
       PADIC_INERTIA_KUMMER_DATA_LINEAR))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "kda" (CONJUNCT1 th) THEN
    LABEL_TAC "kdd" (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
  USE_THEN "kda" (MP_TAC o BETA_RULE o ISPECL
   [`quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))`;
    `\t. ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
     (((yf:(C->C)->L^2^2) t)$1$2)`;
    `U:(C->C)->bool`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "cin" (fun th -> MESON_TAC[th]);
      MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`; `e:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `((yf:(C->C)->L^2^2) s)$2$2 = ring_1 l /\ (yf t)$2$2 = ring_1 l`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN USE_THEN "y22i" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "cin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(s:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (hp o padic_integer_inclusion p))`))) THEN
      USE_THEN "cin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (hp o padic_integer_inclusion p))`))) THEN
      SUBGOAL_THEN
       `ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
        (((yf:(C->C)->L^2^2) s)$1$1) =
        ring_of_num (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))) e`
      ASSUME_TAC THENL
       [USE_THEN "cdet" (MP_TAC o SPECL [`s:C->C`; `e:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
          concl th = `((yf:(C->C)->L^2^2) s)$2$2 = ring_1 l`)) THEN
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
          `ring_homomorphism(l,quotient_ring (l:L ring)
                             (ideal_pow l m (SUC n + d)))
                               (ring_coset l
                                (ideal_pow (l:L ring) m (SUC n + d)))`);
          RING_MUL_RID];
        ALL_TAC] THEN
      USE_THEN "cmul" (fun th -> ASM_SIMP_TAC[th]) THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        concl th = `((yf:(C->C)->L^2^2) t)$2$2 = ring_1 l`)) THEN
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
          `ring_homomorphism(l,quotient_ring (l:L ring)
                             (ideal_pow l m (SUC n + d)))
                               (ring_coset l
                                (ideal_pow (l:L ring) m (SUC n + d)))`);
          RING_MUL_RID; RING_MUL] THEN
      MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
      X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (hp o padic_integer_inclusion p))`
      ASSUME_TAC THENL
       [FIRST_ASSUM(fun th -> MATCH_MP_TAC(REWRITE_RULE[SUBSET]
          (MATCH_MP SUBGROUP_OF_IMP_SUBSET th))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MP_TAC(ISPECL
       [`l:L ring`; `quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))`;
        `ring_coset l (ideal_pow (l:L ring) m (SUC n + d))`; `P0:L^2^2`;
        `ring_matrix_map ((x0:T->L) o th)
           ((rho:H->R^2^2) ((dres:(C->C)->H) t))`]
             RING_MATRIX_MAP_CONJUGATE_1) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "yf" THEN REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o AP_TERM `\M:(L->bool)^2^2. M$1$2`) THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; RING_MATRIX_1_COMPONENT;
               DIMINDEX_2; ARITH]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n1:num` (X_CHOOSE_THEN `b1:num->C`
   (X_CHOOSE_THEN `nn1:num->num` (X_CHOOSE_THEN `u1:num->C`
    (X_CHOOSE_THEN `a1:num->L->bool`
     (CONJUNCTS_THEN2 (LABEL_TAC "kd1") (LABEL_TAC "kd2"))))))) THEN
  (* the corner identity modulo m^(SUC n + d) at sg *)
  GVAR_TAC(fun v -> MP_TAC(BETA_RULE(ISPECL
    [v "p"; v "c"; v "hp"; v "gv";
     `quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))`; v "N"; v "zeta";
     `\t. ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
      (((yf:(C->C)->L^2^2) t)$1$1)`;
     `\t. ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
      (((yf:(C->C)->L^2^2) t)$2$2)`;
     `\t. ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
      (((yf:(C->C)->L^2^2) t)$1$2)`;
     v "n1"; v "b1"; v "nn1"; v "u1"; v "a1"; v "sg"]
    PADIC_CORNER_KUMMER_VALUATION))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
    SUBGOAL_THEN `((yf:(C->C)->L^2^2) t)$2$2 = ring_1 l` SUBST1_TAC THENL
     [USE_THEN "y22i" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RING_HOMOMORPHISM_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "y22s" (fun th -> REWRITE_TAC[th]) THEN
  ABBREV_TAC
   `V1 = ring_sum (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))
     (1..n1)
          (\i. ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))
           (ring_of_num
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))) (nn1 i))
                 ((a1:num->L->bool) i))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
    `?v. v IN ring_carrier l /\
     V1 = ring_coset l (ideal_pow (l:L ring) m (SUC n + d)) v`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
    `(V1:L->bool) IN
     ring_carrier(quotient_ring (l:L ring) (ideal_pow l m (SUC n + d)))`
       MP_TAC THENL
     [EXPAND_TAC "V1" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
    SIMP_TAC[QUOTIENT_RING; RING_IDEAL_IDEAL_POW; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `V1 = ring_coset l (ideal_pow (l:L ring) m (SUC n + d)) v`))
      THEN
  (* (alpha^2 - 1) v is in m^(SUC n + d), so v is in m^(SUC n) *)
  SUBGOAL_THEN `(v:L) IN ideal_pow (l:L ring) m (SUC n)` ASSUME_TAC THENL
   [USE_THEN "cancel" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_pow (l:L ring) m (SUC n + d)`;
                   `ring_mul l (ring_sub l (ring_pow l alpha 2) (ring_1 l))
                      (v:L)`] RING_COSET_EQ_IDEAL) THEN
    ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_POW; RING_1; RING_IDEAL_IDEAL_POW]
      THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`l:L ring`; `ideal_pow (l:L ring) m (SUC n + d)`]
           QUOTIENT_RING_0) THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    FIRST_ASSUM(fun cjh ->
      if concl cjh <>
        `ring_homomorphism(l,quotient_ring (l:L ring)
                           (ideal_pow l m (SUC n + d)))
                             (ring_coset l
                              (ideal_pow (l:L ring) m (SUC n + d)))`
      then failwith "cjh" else
      ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL cjh;
                   MATCH_MP RING_HOMOMORPHISM_SUB cjh;
                   MATCH_MP RING_HOMOMORPHISM_POW cjh;
                   MATCH_MP RING_HOMOMORPHISM_1 cjh;
                   RING_SUB; RING_POW; RING_1]);
    ALL_TAC] THEN
  (* reduction to l / m^(SUC n) *)
  MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `SUC n`; `SUC n + d`]
    RING_QUOTIENT_LIFT_IDEAL_POW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0h") (LABEL_TAC "f0c")) THEN
  USE_THEN "kdd" (MP_TAC o BETA_RULE o ISPECL
   [`quotient_ring (l:L ring) (ideal_pow l m (SUC n + d))`;
    `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
      `ring_quotient_lift l (ideal_pow (l:L ring) m (SUC n + d))
       (ring_coset l (ideal_pow (l:L ring) m (SUC n)))`;
    `\t. ring_coset l (ideal_pow (l:L ring) m (SUC n + d))
     (((yf:(C->C)->L^2^2) t)$1$2)`;
    `n1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`;
    `a1:num->L->bool`]) THEN
  ANTS_TAC THENL
   [USE_THEN "f0h" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
     [USE_THEN "kd1" (fun th -> SMT_TAC[th]); USE_THEN "kd2" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "r1") (CONJUNCTS_THEN2
    (LABEL_TAC "r2") (LABEL_TAC "r3"))) THEN
  MAP_EVERY EXISTS_TAC
   [`n1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`;
    `\i. ring_quotient_lift l (ideal_pow (l:L ring) m (SUC n + d))
     (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
           ((a1:num->L->bool) i)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "kd1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
      `1 <= i /\ i <= n1`))) THEN
    USE_THEN "r1" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME
      `1 <= i /\ i <= n1`))) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`t:C->C`; `kx:num->num`] THEN STRIP_TAC THEN
    USE_THEN "r2" (MP_TAC o SPECL [`t:C->C`; `kx:num->num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     `ring_matrix_mul (l:L ring) (ring_matrix_inv l P0)
        (ring_matrix_mul l
         (ring_matrix_map ((x0:T->L) o th)
           ((rho:H->R^2^2) ((dres:(C->C)->H) t))) P0) =
      (yf:(C->C)->L^2^2) t`
    SUBST1_TAC THENL [EXPAND_TAC "yf" THEN REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "cin" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (hp o padic_integer_inclusion p))`))) THEN
    USE_THEN "yb" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME
       `(t:C->C) IN group_carrier(galois_group(padic_integer_ring p,c)
                                   (hp o padic_integer_inclusion p))`))) THEN
    CONV_TAC SYM_CONV THEN USE_THEN "f0c" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    USE_THEN "r3" SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "f0c" (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; RING_COSET_EQ_IDEAL;
      RING_IDEAL_IDEAL_POW]]);;


(* ------------------------------------------------------------------------- *)
(* The local invariant of the ordinary line: the functional lam on the       *)
(* tangent vectors at the level n0 (the Kummer valuation sum of the corner   *)
(* of the lift of a tangent vector), killed by alpha^2 - 1, whose kernel     *)
(* consists of tangent vectors of the smaller ring.                          *)
(* ------------------------------------------------------------------------- *)

let ORDINARY_LINE_LOCAL_INVARIANT_REP = prove
 (`!(G:H group) (k:K ring) (l:L ring) (pl:L->K) m (rr:R ring) (h:L->R)
   (t:T ring) (ht:L->T) (th:R->T) (x0:T->L) (rho:H->R^2^2) p (c:C ring)
   hp gv (dres:(C->C)->H) (P0:L^2^2) alpha (sg:C->C) n0.
        residue_map (l,k) pl /\ FINITE(ring_carrier k) /\
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        noetherian_ring rr /\ ring_homomorphism(l,rr) h /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(rr,t) th /\
        IMAGE th (ring_carrier rr) = ring_carrier t /\
        (!x. x IN ring_carrier l ==> th(h x) = ht x) /\
        ring_homomorphism(t,l) x0 /\
        (!x. x IN ring_carrier l ==> x0(ht x) = x) /\
        group_homomorphism (G,general_linear_group rr) rho /\
        (!n ps s e a.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p)) /\
            (!z. z IN ring_carrier c /\ ring_pow c z (p EXP e) = ring_1 c
                 ==> s z = ring_pow c z a)
            ==> ring_sub (dual_numbers_ring (quotient_ring l (ideal_pow l m
              (SUC n))))
                  (ring_matrix_det (dual_numbers_ring (quotient_ring l
                    (ideal_pow l m (SUC n))))
                     (ring_matrix_map ps (rho(dres s))))
                  (ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) a) IN
                ideal_generated (dual_numbers_ring (quotient_ring l (ideal_pow
                  l m (SUC n))))
                  {ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) (p EXP e)}) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n))))
            ==> ?u. u IN group_carrier(FST(free_module (dual_numbers_ring
              (quotient_ring l (ideal_pow l m (SUC n)))) {i:num | i < 2})) /\
                    (ring_unit (dual_numbers_ring (quotient_ring l (ideal_pow l
                      m (SUC n)))) (u 0) \/
                     ring_unit (dual_numbers_ring (quotient_ring l (ideal_pow l
                       m (SUC n)))) (u 1)) /\
                    (!s. s IN group_carrier(galois_group(padic_integer_ring
                      p,c) (hp o padic_integer_inclusion p))
                         ==> ?z. z IN ring_carrier (dual_numbers_ring
                           (quotient_ring l (ideal_pow l m (SUC n)))) /\
                                 matrix_action (dual_numbers_ring
                                   (quotient_ring l (ideal_pow l m (SUC n))))
                                   (\gg. ring_matrix_map ps (rho gg)) (dres s)
                                     u =
                                 SND(free_module (dual_numbers_ring
                                   (quotient_ring l (ideal_pow l m (SUC n))))
                                   {i:num | i < 2}) z u) /\
                    (!s v. s IN group_carrier(galois_group(padic_integer_ring
                      p,c) (hp o padic_integer_inclusion p)) /\
                           (!y. y IN ring_carrier c /\ gv y <= &1
                                ==> gv(ring_sub c (s y) y) < &1) /\
                           v IN group_carrier(FST(free_module
                             (dual_numbers_ring (quotient_ring l (ideal_pow l m
                             (SUC n)))) {i:num | i < 2}))
                           ==> ?z. z IN ring_carrier (dual_numbers_ring
                             (quotient_ring l (ideal_pow l m (SUC n)))) /\
                                   matrix_action (dual_numbers_ring
                                     (quotient_ring l (ideal_pow l m (SUC n))))
                                     (\gg. ring_matrix_map ps (rho gg)) (dres
                                       s) v =
                                   group_mul (FST(free_module
                                     (dual_numbers_ring (quotient_ring l
                                     (ideal_pow l m (SUC n)))) {i:num | i <
                                     2})) v
                                     (SND(free_module (dual_numbers_ring
                                       (quotient_ring l (ideal_pow l m (SUC
                                       n)))) {i:num | i < 2}) z u))) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            flat_galois_module (padic_integer_ring p,c)
              (hp o padic_integer_inclusion p)
              (FST(free_module (dual_numbers_ring (quotient_ring l (ideal_pow l
                m (SUC n)))) {j | j < dimindex(:2)}))
              (matrix_action (dual_numbers_ring (quotient_ring l (ideal_pow l m
                (SUC n))))
                 (\s. ring_matrix_map ps (rho(dres s))))
            ==> !y. y IN ring_carrier rr /\ th y = ring_0 t
                    ==> ps y = ring_0 (dual_numbers_ring (quotient_ring l
                      (ideal_pow l m (SUC n))))) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n))))
            ==> open_in (krull_topology(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p))
                  (lift_kernel (galois_group(padic_integer_ring p,c) (hp o
                    padic_integer_inclusion p))
                     (dimindex(:2)) (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                     (\s. matrix_action (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                            (\gg. ring_matrix_map ps (rho gg)) (dres s)))) /\
        prime p /\ ~(p = 2) /\ ring_of_num l p IN m /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hp /\
        nonarchimedean_absolute_value c gv /\
        (!x. x IN ring_carrier c
             ==> (gv x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (hp o padic_integer_inclusion p) x)) /\
        group_homomorphism(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p),G) dres /\
        ring_matrix l P0 /\ ring_unit l (ring_matrix_det l P0) /\
        (!s. s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p))
             ==> ring_matrix_vector_mul l
                   (ring_matrix_map (x0 o th) (rho(dres s))) (lambda i. P0$i$1)
                     IN
                 ring_vector_line l (lambda i. P0$i$1)) /\
        (!s x. s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ gv y <= &1
                    ==> gv(ring_sub c (s y) y) < &1) /\
               ring_vector l x
               ==> ((lambda i. ring_sub l
                       (ring_matrix_vector_mul l
                          (ring_matrix_map (x0 o th) (rho(dres s))) x$i)
                       (x$i)):L^2) IN
                   ring_vector_line l (lambda i. P0$i$1)) /\
        sg IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p)) /\
        alpha IN ring_carrier l /\
        (!x. ring_vector l x
             ==> ((lambda i. ring_sub l
                     (ring_matrix_vector_mul l
                        (ring_matrix_map (x0 o th) (rho(dres sg))) x$i)
                     (ring_mul l alpha (x$i))):L^2) IN
                 ring_vector_line l (lambda i. P0$i$1)) /\
        ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l)
        ==> ?lam. module_homomorphism l
                    (hom_module l
                        (cotangent_module l (rr,h) (x0 o th),
                         quotient_module (ring_module l) (ideal_pow l m (SUC
                           n0))),
                     quotient_module (ring_module l) (ideal_pow l m (SUC n0)))
                       lam /\
                  (!f. f IN group_carrier(FST(hom_module l
                                             (cotangent_module l (rr,h) (x0 o
                                               th),
                                              quotient_module (ring_module l)
                                                (ideal_pow l m (SUC n0)))))
                       ==> SND(quotient_module (ring_module l) (ideal_pow l m
                         (SUC n0)))
                             (ring_sub l (ring_pow l alpha 2) (ring_1 l)) (lam
                               f) =
                           group_id(FST(quotient_module (ring_module l)
                             (ideal_pow l m (SUC n0))))) /\
                  (!f. f IN group_carrier(FST(hom_module l
                                             (cotangent_module l (rr,h) (x0 o
                                               th),
                                              quotient_module (ring_module l)
                                                (ideal_pow l m (SUC n0))))) /\
                       lam f = group_id(FST(quotient_module (ring_module l)
                         (ideal_pow l m (SUC n0))))
                       ==> !z. z IN
                               {right_coset
                                  (subgroup_generated (ring_additive_group rr)
                                     (ring_kernel(rr,l) (x0 o th)))
                                  (ideal_pow rr (ring_kernel(rr,l) (x0 o th))
                                    2) y |y|
                                y IN ring_kernel(rr,l) (x0 o th) /\
                                th y IN ideal_pow t (ring_kernel(t,l) x0) 2}
                               ==> f z = group_id(FST(quotient_module
                                 (ring_module l) (ideal_pow l m (SUC n0)))))`,
  let GVAR_TAC (f:(string->term)->tactic) : tactic =
    fun (asl,w as gl) ->
      let fv = itlist (union o frees o concl o snd) asl (frees w) in
      f (fun nm -> find (fun t -> fst(dest_var t) = nm) fv) gl in
  let has_const nm th =
    can (find_term (fun t -> try fst(dest_const t) = nm
                             with Failure _ -> false)) (concl th) in

  REPEAT GEN_TAC THEN SPEC_TAC(`n0:num`,`n:num`) THEN
  SPEC_TAC(`t:T ring`,`tq:T ring`) THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* l is noetherian; the powers of m lie in m, and m in the kernel of pl *)
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PID_IMP_NOETHERIAN_RING) THEN
  SUBGOAL_THEN
   `ring_ideal (l:L ring) m /\
    (!M. 1 <= M ==> ideal_pow l m M SUBSET m) /\
    m SUBSET ring_kernel (l,k) (pl:L->K)`
  (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mpow")
    ASSUME_TAC)) THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `1`; `M:num`]
        IDEAL_POW_ANTIMONO) THEN
      ASM_SIMP_TAC[IDEAL_POW_1; RING_IDEAL_IMP_SUBSET];
      MP_TAC(ISPECL [`l:L ring`; `m:L->bool`]
        LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `residue_map (l,k) (pl:L->K)` THEN
      SIMP_TAC[residue_map; SUBSET_REFL]];
    ALL_TAC] THEN
  (* the corner of the point x0 o th: Kummer data of valuation sum 0 *)
  GVAR_TAC(fun v -> MP_TAC(ISPECL
   (map v ["G"; "k"; "l"; "pl"; "m"; "rr"; "h"; "tq"; "th"; "x0"; "rho";
           "p"; "c"; "hp"; "gv"; "dres"; "P0"; "alpha"; "sg"; "n"])
   POINT_KUMMER_VALUATION_ZERO_REP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "k39")) THEN
  (* c is a field of characteristic 0; N and zeta *)
  SUBGOAL_THEN `field(c:C ring) /\ ring_char(c:C ring) = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
    GVAR_TAC(fun v -> MP_TAC(ISPECL [`padic_number_field p`; v "c"; v "hp"]
      RING_CHAR_MONOMORPHIC_IMAGE)) THEN
    ASM_SIMP_TAC[FIELD_EXTENSION_IMP_MONOMORPHISM] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[PADIC_NUMBER_FIELD_CHAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `?N:num. N0 <= N /\ 1 <= N`
  (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `SUC N0` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:C ring`; `p EXP N`]
    ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_ZERO; EXP_EQ_0] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PRIME_IMP_NZ th]);
    DISCH_THEN(X_CHOOSE_THEN `zeta:C` STRIP_ASSUME_TAC o CONJUNCT2)] THEN
  USE_THEN "k39" (MP_TAC o SPECL [`N:num`; `zeta:C`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pNE") (X_CHOOSE_THEN `nk:num`
   (X_CHOOSE_THEN `bk:num->C` (X_CHOOSE_THEN `nnk:num->num`
   (X_CHOOSE_THEN `uk:num->C` (X_CHOOSE_THEN `ak:num->L->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "kd0a") (CONJUNCTS_THEN2 (LABEL_TAC "kd0b")
     (LABEL_TAC "kd0c"))))))))) THEN
  (* the level m^(SUC n) *)
  SUBGOAL_THEN
   `ring_ideal l (ideal_pow (l:L ring) m (SUC n)) /\
    ideal_pow (l:L ring) m (SUC n) SUBSET ring_kernel (l,k) (pl:L->K) /\
    artinian_ring (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) /\
    ring_homomorphism(l,quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
      (ring_coset l (ideal_pow (l:L ring) m (SUC n)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
    SUBGOAL_THEN `ideal_pow (l:L ring) m (SUC n) SUBSET m` ASSUME_TAC THENL
     [USE_THEN "mpow" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `m:L->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC ARTINIAN_QUOTIENT_RING_LOCAL_POW THEN
      MAP_EVERY EXISTS_TAC [`m:L->bool`; `SUC n`] THEN
      ASM_REWRITE_TAC[RING_IDEAL_IDEAL_POW; SUBSET_REFL];
      MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      REWRITE_TAC[RING_IDEAL_IDEAL_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_FINITE THEN
    MAP_EVERY EXISTS_TAC
     [`l:L ring`; `k:K ring`; `pl:L->K`;
      `ring_coset l (ideal_pow (l:L ring) m (SUC n)) o I`;
      `ring_quotient_lift l (ideal_pow (l:L ring) m (SUC n)) (pl:L->K)`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ARTINIAN_LOCAL_ALGEBRA_ARTINIAN_QUOTIENT THEN
    ASM_REWRITE_TAC[I_THM; RING_HOMOMORPHISM_I];
    ALL_TAC] THEN
  (* the determinant of the point x0 o th modulo m^(SUC n) *)
  GVAR_TAC(fun v -> MP_TAC(ISPECL
    [v "G"; v "l"; v "m"; v "rr"; v "h"; v "tq"; v "th"; v "x0"; v "rho";
     v "p"; v "c"; v "hp"; v "dres"; v "n"; v "N"]
    POINT_QUOTIENT_OPEN_TRIVIAL_DET_CYCLOTOMIC_REP)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U0:(C->C)->bool` (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (LABEL_TAC "U0det"))))) THEN
  (* X(t) = x0 o th o rho o dres is a homomorphism to GL_2(l); the frame
     yf(t) = P0^-1 X(t) P0 *)
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(padic_integer_ring p,c) (hp o padic_integer_inclusion p),
      general_linear_group l)
     (\t. ring_matrix_map ((x0:T->L) o th)
            ((rho:H->R^2^2) ((dres:(C->C)->H) t)))`
  (LABEL_TAC "xgl") THENL
   [SUBGOAL_THEN
     `(\t. ring_matrix_map ((x0:T->L) o th)
            ((rho:H->R^2^2) ((dres:(C->C)->H) t))) =
      (\gg. ring_matrix_map (x0 o th) (rho gg)) o dres`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `G:H group` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_MATRIX_MAP_COMPOSE THEN
    EXISTS_TAC `rr:R ring` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tq:T ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                             (hp o padic_integer_inclusion p))
        ==> ring_matrix l
              (ring_matrix_map ((x0:T->L) o th)
                 ((rho:H->R^2^2)
                    ((dres:(C->C)->H) t)))`
  (LABEL_TAC "xmat") THENL
   [USE_THEN "xgl" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `yf = \t. ring_matrix_mul (l:L ring) (ring_matrix_inv l P0)
              (ring_matrix_mul l
                 (ring_matrix_map ((x0:T->L) o th)
                    ((rho:H->R^2^2)
                       ((dres:(C->C)->H) t))) P0)` THEN
  MP_TAC(ISPECL
   [`galois_group(padic_integer_ring p,(c:C ring))
       (hp o padic_integer_inclusion p)`;
    `l:L ring`;
    `\t. ring_matrix_map ((x0:T->L) o th)
           ((rho:H->R^2^2) ((dres:(C->C)->H) t))`;
    `P0:L^2^2`; `yf:(C->C)->L^2^2`] RING_MATRIX_CONJUGATE_LINE_FRAME_2) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [USE_THEN "xgl" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "yf" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "yb") (CONJUNCTS_THEN2
   (LABEL_TAC "ym") (CONJUNCTS_THEN2 (LABEL_TAC "yz") (LABEL_TAC "y1")))) THEN
  SUBGOAL_THEN
   `(!t. t IN group_carrier(galois_group(padic_integer_ring p,c)
                             (hp o padic_integer_inclusion p)) /\
         (!y. y IN ring_carrier c /\ (gv:C->real) y <= &1
              ==> gv(ring_sub c (t y) y) < &1)
         ==> ((yf:(C->C)->L^2^2) t)$2$2 = ring_1 l) /\
    ((yf:(C->C)->L^2^2) sg)$2$2 = alpha`
  (CONJUNCTS_THEN2 (LABEL_TAC "y22i") (LABEL_TAC "y22s")) THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "y1" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        length(fst(strip_forall(concl th))) = 2 &&
        can (find_term (fun t -> try fst(dest_const t) = "ring_vector"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "yz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* zeta^(p^(N-1)) has order p; an inertia element t0 moves it *)
  SUBGOAL_THEN `~(p EXP (N - 1) = 0) /\ ~(p = 0) /\ 1 <= p EXP N`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP PRIME_IMP_NZ); ALL_TAC] THEN
    ASM_REWRITE_TAC[EXP_EQ_0; ARITH_RULE `1 <= x <=> ~(x = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_order c (ring_pow c (zeta:C) (p EXP (N - 1))) = p`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `p EXP N = p EXP (N - 1) * p` ASSUME_TAC THENL
     [SUBGOAL_THEN `N = SUC(N - 1)`
       (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP; MULT_SYM]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:C ring`; `zeta:C`; `p EXP (N - 1)`] RING_ORDER_POW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[divides] THEN MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC DIV_MULT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_pow c (zeta:C) (p EXP (N - 1)) IN ring_carrier c`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_pow c (ring_pow c (zeta:C) (p EXP (N - 1))) p = ring_1 c /\
    ~(ring_pow c (zeta:C) (p EXP (N - 1)) = ring_1 c) /\
    ring_pow c (ring_pow c (zeta:C) (p EXP (N - 1))) (p EXP N) = ring_1 c`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!k. ring_pow c (ring_pow c (zeta:C) (p EXP (N - 1))) k = ring_1 c <=>
          p divides k`
    (LABEL_TAC "z1ord") THENL
     [MP_TAC(ISPECL [`c:C ring`; `ring_pow c (zeta:C) (p EXP (N - 1))`;
       `p:num`]
        RING_ORDER_UNIQUE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "z1ord" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[DIVIDES_REFL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:C ring`; `ring_pow c (zeta:C) (p EXP (N - 1))`]
        RING_POW_1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
      USE_THEN "z1ord" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[DIVIDES_ONE] THEN DISCH_TAC THEN
      UNDISCH_TAC `prime p` THEN ASM_REWRITE_TAC[PRIME_1];
      SUBGOAL_THEN `N = SUC(N - 1)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; REWRITE_TAC[EXP; divides] THEN MESON_TAC[]]];
    ALL_TAC] THEN
  GVAR_TAC(fun v -> MP_TAC(ISPECL
    [v "p"; v "c"; v "hp"; v "gv"; `ring_pow c (zeta:C) (p EXP (N - 1))`]
    PADIC_INERTIA_MOVES_PRIME_ROOT_OF_UNITY)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:C->C` STRIP_ASSUME_TAC) THEN
  GVAR_TAC(fun v -> MP_TAC(ISPECL
    [`padic_integer_ring p`; v "c";
     list_mk_icomb "o" [v "hp"; `padic_integer_inclusion p`];
     `t0:C->C`; `zeta:C`; `p EXP N`]
    GALOIS_GROUP_ROOTS_OF_UNITY_EXPONENT)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN ASM_REWRITE_TAC[EXP_EQ_0];
    DISCH_THEN(X_CHOOSE_THEN `a0:num` (LABEL_TAC "t0exp"))] THEN
  SUBGOAL_THEN
   `!z. z IN ring_carrier c /\ ring_pow c z (p EXP N) = ring_1 c
        ==> (t0:C->C) z = ring_pow c z (a0 + p EXP N)`
  (LABEL_TAC "t0act") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_POW_ADD; RING_MUL_RID; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p divides (a0 + p EXP N) - 1)` ASSUME_TAC THENL
   [REWRITE_TAC[divides] THEN DISCH_THEN(X_CHOOSE_TAC `q0:num`) THEN
    UNDISCH_TAC
     `~((t0:C->C) (ring_pow c zeta (p EXP (N - 1))) =
        ring_pow c zeta (p EXP (N - 1)))` THEN
    REWRITE_TAC[] THEN
    USE_THEN "t0act" (fun th -> MP_TAC(SPEC
      `ring_pow c (zeta:C) (p EXP (N - 1))` th)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `a0 + p EXP N = 1 + p * q0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_POW_MUL; RING_POW_1; RING_POW_ONE;
                 RING_MUL_RID];
    ALL_TAC] THEN
  (* z0 = the class of yf(t0)$1$1 is a number, and z0 - 1 is a unit *)
  SUBGOAL_THEN
   `ring_coset l (ideal_pow (l:L ring) m (SUC n))
      (((yf:(C->C)->L^2^2) t0)$1$1) =
    ring_of_num (quotient_ring l (ideal_pow l m (SUC n))) (a0 + p EXP N) /\
    ring_unit (quotient_ring l (ideal_pow l m (SUC n)))
      (ring_sub (quotient_ring l (ideal_pow l m (SUC n)))
         (ring_of_num (quotient_ring l (ideal_pow l m (SUC n)))
            (a0 + p EXP N))
         (ring_1 (quotient_ring l (ideal_pow l m (SUC n)))))`
  (CONJUNCTS_THEN2 (LABEL_TAC "z0e") (LABEL_TAC "z0u")) THENL
   [CONJ_TAC THENL
     [USE_THEN "yb" (MP_TAC o SPEC `t0:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      SUBGOAL_THEN `((yf:(C->C)->L^2^2) t0)$2$2 = ring_1 l` ASSUME_TAC THENL
       [USE_THEN "y22i" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `((yf:(C->C)->L^2^2) t0)$1$1 =
        ring_matrix_det l
          (ring_matrix_map ((x0:T->L) o th)
             ((rho:H->R^2^2) ((dres:(C->C)->H) t0)))`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "ring_matrix_det"
                                   with Failure _ -> false)) (concl th) &&
          can (find_term (fun t -> try fst(dest_const t) = "ring_mul"
                                   with Failure _ -> false))
                                     (lhs(concl th)))) THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_MUL_RID THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      USE_THEN "U0det" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`; `m:L->bool`; `p:num`; `(a0 + p EXP N) - 1`]
      RING_UNIT_OF_NUM_COPRIME_MAXIMAL) THEN
    ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
                   `ring_coset l (ideal_pow (l:L ring) m (SUC n))`;
                   `ring_of_num l ((a0 + p EXP N) - 1):L`]
      RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (ASSUME
     `ring_homomorphism(l,quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
        (ring_coset l (ideal_pow (l:L ring) m (SUC n)))`)] THEN
    SUBGOAL_THEN `a0 + p EXP N = ((a0 + p EXP N) - 1) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(x + 1) - 1 = x`; RING_OF_NUM_ADD;
                RING_OF_NUM_1] THEN
    SIMP_TAC[RING_RULE
             `ring_sub (r:A ring) (ring_add r x (ring_1 r)) (ring_1 r) = x`;
             RING_OF_NUM];
    ALL_TAC] THEN
  (* modulo m^(SUC n): the class of yf(t) is P'^-1 X'(t) P' *)
  SUBGOAL_THEN
   `ring_matrix (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
    (ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                 (P0:L^2^2)) /\
    ring_unit (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
      (ring_matrix_det (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
       (ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                 (P0:L^2^2)))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RING_MATRIX_MAP_UNIT_DET THEN EXISTS_TAC `l:L ring` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                      (hp o padic_integer_inclusion p))
        ==> ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
          ((yf:(C->C)->L^2^2) t) =
            ring_matrix_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
              (ring_matrix_inv
               (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
               (ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                 (P0:L^2^2)))
              (ring_matrix_mul
               (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
               (ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                (ring_matrix_map ((x0:T->L) o th)
          ((rho:H->R^2^2) ((dres:(C->C)->H) t))))
                 (ring_matrix_map
                  (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                 (P0:L^2^2)))`
  (LABEL_TAC "ymap") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN EXPAND_TAC "yf" THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
                   `ring_coset l (ideal_pow (l:L ring) m (SUC n))`;
      `ring_matrix_inv l (P0:L^2^2)`;
      `ring_matrix_mul l
       (ring_matrix_map ((x0:T->L) o th)
          ((rho:H->R^2^2) ((dres:(C->C)->H) t)))
            (P0:L^2^2)`] RING_MATRIX_MAP_MUL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_INV; RING_MATRIX_MUL]; DISCH_THEN
      SUBST1_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
                   `ring_coset l (ideal_pow (l:L ring) m (SUC n))`;
                   `ring_matrix_map ((x0:T->L) o th)
          ((rho:H->R^2^2)
           ((dres:(C->C)->H) t))`; `P0:L^2^2`]
      RING_MATRIX_MAP_MUL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`l:L ring`;
                   `quotient_ring (l:L ring) (ideal_pow l m (SUC n))`;
                   `ring_coset l (ideal_pow (l:L ring) m (SUC n))`; `P0:L^2^2`]
      RING_MATRIX_MAP_INV_UNIT_DET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REFL_TAC;
    ALL_TAC] THEN
  (* x0 o th is a homomorphism over l *)
  SUBGOAL_THEN `ring_homomorphism(rr,l) ((x0:T->L) o (th:R->T))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `tq:T ring` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier l ==> ((x0:T->L) o (th:R->T)) ((h:L->R) c) = c`
  (LABEL_TAC "xconst") THENL
   [REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  (* the points pt f in the dual numbers, f a functional *)
  ABBREV_TAC
   `pt = \(f:(R->bool)->(L->bool))
          (y:R).
          ring_coset l (ideal_pow (l:L ring) m (SUC n))
            (((x0:T->L) o th) y),
          f(right_coset
             (subgroup_generated
               (ring_additive_group(rr:R ring))
               (ring_kernel((rr:R ring),l)
                  (x0 o th)))
             (ideal_pow (rr:R ring)
               (ring_kernel((rr:R ring),l)
                  (x0 o th)) 2)
             (ring_sub (rr:R ring) y
               ((h:L->R) ((x0 o th) y))))` THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
        ==> module_homomorphism l
              (cotangent_module l
                 ((rr:R ring),
                  (h:L->R))
                 (x0 o th),
               quotient_module (ring_module l) (ideal_pow l m (SUC n))) f /\
            ring_homomorphism
              ((rr:R ring),
               dual_numbers_ring(quotient_ring l (ideal_pow l m (SUC n))))
              ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f) /\
            (!y. FST(pt f y) =
                 ring_coset l (ideal_pow l m (SUC n)) (x0(th y))) /\
            (!c. c IN ring_carrier l
                 ==> pt f (((h:L->R) c)) =
                     ring_coset l (ideal_pow l m (SUC n)) c,
                     ring_0(quotient_ring l (ideal_pow l m (SUC n)))) /\
            (!a. a IN ring_kernel((rr:R ring),l) (x0 o th)
                 ==> f(right_coset
                        (subgroup_generated
                          (ring_additive_group(rr:R ring))
                          (ring_kernel((rr:R ring),l) (x0 o th)))
                        (ideal_pow (rr:R ring)
                          (ring_kernel((rr:R ring),l) (x0 o th))
                          2) a) =
                     SND(pt f a))`
  (LABEL_TAC "psf") THENL
   [X_GEN_TAC `f:(R->bool)->(L->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`l:L ring`;
      `cotangent_module l
         ((rr:R ring),
          (h:L->R))
         ((x0:T->L) o th)`;
      `quotient_module (ring_module l) (ideal_pow (l:L ring) m (SUC n))`]
      HOM_MODULE_GEN) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_COTANGENT_MODULE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC MODULE_QUOTIENT_RING_MODULE THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN(fun th -> UNDISCH_TAC
     `(f:(R->bool)->(L->bool)) IN
      group_carrier(FST(hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))` THEN
      REWRITE_TAC[th]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "pt" THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC COTANGENT_POINT_DUAL_NUMBERS THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "pt" THEN REWRITE_TAC[o_THM; FST];
      X_GEN_TAC `c:L` THEN DISCH_TAC THEN EXPAND_TAC "pt" THEN
      REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
       [AP_TERM_TAC THEN USE_THEN "xconst" (MP_TAC o SPEC `c:L`) THEN
        REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`l:L ring`;
          `(rr:R ring)`;
          `(h:L->R)`;
          `(x0:T->L) o
           (th:R->T)`;
          `ideal_pow (l:L ring) m (SUC n)`;
          `f:(R->bool)->(L->bool)`]
          COTANGENT_CLASS_FUNCTIONAL_DERIVATION) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPEC `c:L` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2)
          THEN
        ASM_REWRITE_TAC[o_THM]];
      X_GEN_TAC `a:R` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(a:R) IN
        ring_carrier(rr:R ring) /\
        ((x0:T->L) o th) a = ring_0 l`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          can (find_term ((=) `a:R`)) (concl th))) THEN
        REWRITE_TAC[ring_kernel; IN_ELIM_THM];
        ALL_TAC] THEN
      EXPAND_TAC "pt" THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_0 (ASSUME
       `ring_homomorphism (l,(rr:R ring))
          (h:L->R)`)) THEN
      DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RING_SUB_RZERO]];
    ALL_TAC] THEN
  (* mc f t = the corner of P'^-1 M P', M the second component of the lift *)
  ABBREV_TAC
   `mc = \(f:(R->bool)->(L->bool)) (t:C->C).
          (ring_matrix_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
           (ring_matrix_inv (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
            (ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                  (P0:L^2^2)))
             (ring_matrix_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC
               n)))
                (ring_matrix_map
                 (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                   ((rho:H->R^2^2)
                      ((dres:(C->C)->H) t)))
                (ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC
                  n)))
                  (P0:L^2^2))))$1$2` THEN
  (* the frame of each point *)
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST(hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
        ==> ?(d1:num->(L->bool)#(L->bool)) (d2:num->(L->bool)#(L->bool))
             (chi1:(C->C)->(L->bool)#(L->bool))
             (chi2:(C->C)->(L->bool)#(L->bool))
             (cn:(C->C)->(L->bool)#(L->bool)) (U:(C->C)->bool).
              group_homomorphism ((galois_group(padic_integer_ring
                p,(c:C ring))
                 (hp o padic_integer_inclusion p)),general_linear_group
                   (dual_numbers_ring(quotient_ring (l:L ring)
                                      (ideal_pow l m (SUC n)))))
                   (\t. ring_matrix_map
                    ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                 ((rho:H->R^2^2)
                  ((dres:(C->C)->H) t))) /\
              open_in (krull_topology(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
                (lift_kernel (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) (dimindex(:2))
                   (dual_numbers_ring(quotient_ring (l:L ring)
                                      (ideal_pow l m (SUC n))))
                   (matrix_action (dual_numbers_ring(quotient_ring (l:L ring)
                                                     (ideal_pow l m (SUC n))))
                    (\t. ring_matrix_map
                     ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                 ((rho:H->R^2^2)
                  ((dres:(C->C)->H) t))))) /\
              d1 IN group_carrier(FST (free_module
                                       (dual_numbers_ring(quotient_ring
                                                          (l:L ring) (ideal_pow
                                                                      l m
                                                                      (SUC
                                                                        n))))
                                       {j:num | j < 2})) /\
              d2 IN group_carrier(FST (free_module
                                       (dual_numbers_ring(quotient_ring
                                                          (l:L ring) (ideal_pow
                                                                      l m
                                                                      (SUC
                                                                        n))))
                                       {j:num | j < 2})) /\
              ring_unit (dual_numbers_ring(quotient_ring (l:L ring)
                                           (ideal_pow l m (SUC n))))
                (ring_sub (dual_numbers_ring(quotient_ring (l:L ring)
                                             (ideal_pow l m (SUC n))))
                 (ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                              (ideal_pow l m (SUC n))))
                  (d1 0) (d2 1))
                   (ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                                (ideal_pow l m (SUC n))))
                    (d1 1) (d2 0))) /\
              (!s. s IN group_carrier
               (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
                   ==> chi1 s IN ring_carrier
                     (dual_numbers_ring(quotient_ring (l:L ring)
                                        (ideal_pow l m (SUC n)))) /\
                       chi2 s IN ring_carrier
                         (dual_numbers_ring(quotient_ring (l:L ring)
                                            (ideal_pow l m (SUC n)))) /\
                       cn s IN ring_carrier
                         (dual_numbers_ring(quotient_ring (l:L ring)
                                            (ideal_pow l m (SUC n)))) /\
                       ring_unit (dual_numbers_ring(quotient_ring (l:L ring)
                                                    (ideal_pow l m (SUC n))))
                         (chi1 s) /\ ring_unit
                         (dual_numbers_ring(quotient_ring (l:L ring)
                                            (ideal_pow l m (SUC
                                                            n)))) (chi2 s) /\
                       matrix_action (dual_numbers_ring(quotient_ring
                         (l:L ring)
                                                        (ideal_pow l m (SUC
                                                                        n))))
                         (\t. ring_matrix_map
                          ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                            f)
                 ((rho:H->R^2^2)
                  ((dres:(C->C)->H) t))) s d1 =
                       SND (free_module
                            (dual_numbers_ring(quotient_ring (l:L ring)
                                               (ideal_pow l m (SUC n))))
                            {j:num | j < 2}) (chi1 s) d1 /\
                       matrix_action (dual_numbers_ring(quotient_ring
                         (l:L ring)
                                                        (ideal_pow l m (SUC
                                                                        n))))
                         (\t. ring_matrix_map
                          ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                            f)
                 ((rho:H->R^2^2)
                  ((dres:(C->C)->H) t))) s d2 =
                       group_mul (FST (free_module
                                       (dual_numbers_ring(quotient_ring
                                                          (l:L ring) (ideal_pow
                                                                      l m
                                                                      (SUC
                                                                        n))))
                                       {j:num | j < 2}))
                         (SND (free_module
                               (dual_numbers_ring(quotient_ring (l:L ring)
                                                  (ideal_pow l m (SUC n))))
                               {j:num | j < 2}) (cn s) d1)
                         (SND (free_module
                               (dual_numbers_ring(quotient_ring (l:L ring)
                                                  (ideal_pow l m (SUC n))))
                               {j:num | j < 2}) (chi2 s) d2) /\
                       ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                                   (ideal_pow l m (SUC n))))
                         (chi1 s) (chi2 s) =
                       ring_matrix_det (dual_numbers_ring(quotient_ring
                                                          (l:L ring) (ideal_pow
                                                                      l m
                                                                      (SUC
                                                                        n))))
                         (ring_matrix_map
                          ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                            f)
                  (rho(dres s)))) /\
              (!s t. s IN group_carrier
               (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\ t IN group_carrier
                   (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
                     ==> chi1(group_mul
                              (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) s t) =
                         ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                                     (ideal_pow l m (SUC n))))
                           (chi1 s) (chi1 t) /\
                         chi2(group_mul (galois_group(padic_integer_ring
                                                      p,(c:C ring))
                 (hp o padic_integer_inclusion p)) s t) =
                         ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                                     (ideal_pow l m (SUC n))))
                           (chi2 s) (chi2 t) /\
                         cn(group_mul (galois_group(padic_integer_ring
                                                    p,(c:C ring))
                 (hp o padic_integer_inclusion p)) s t) =
                         ring_add (dual_numbers_ring(quotient_ring (l:L ring)
                                                     (ideal_pow l m (SUC n))))
                           (ring_mul (dual_numbers_ring(quotient_ring
                             (l:L ring)
                                                        (ideal_pow l m (SUC
                                                                        n))))
                            (chi1 s) (cn t))
                           (ring_mul (dual_numbers_ring(quotient_ring
                             (l:L ring)
                                                        (ideal_pow l m (SUC
                                                                        n))))
                            (cn s) (chi2 t))) /\
              (!t. t IN group_carrier
               (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ (gv:C->real) y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)
                   ==> chi2 t = ring_1
                     (dual_numbers_ring(quotient_ring (l:L ring)
                                        (ideal_pow l m (SUC n))))) /\
              (!s e. s IN group_carrier
               (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                     (!z. z IN ring_carrier c /\
                          ring_pow c z (p EXP N) = ring_1 c
                          ==> s z = ring_pow c z e)
                     ==> ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                                     (ideal_pow l m (SUC n))))
                       (chi1 s) (chi2 s) =
                         ring_of_num (dual_numbers_ring(quotient_ring
                           (l:L ring)
                                                        (ideal_pow l m (SUC
                                                                        n))))
                           e) /\
              (!t. t IN group_carrier
               (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
                   ==> cn t = (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                     (((yf:(C->C)->L^2^2) t)$1$2),
                   (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t) /\
              FST(chi2 sg) = (ring_coset l
                              (ideal_pow (l:L ring) m (SUC n))) alpha /\
              U subgroup_of (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\ open_in
                   (krull_topology(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) U /\
              (!t. t IN U ==>
               (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t = ring_0
                     (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`
  (LABEL_TAC "perf") THENL
   [X_GEN_TAC `f:(R->bool)->(L->bool)` THEN
    DISCH_TAC THEN
    USE_THEN "psf" (MP_TAC o SPEC
      `f:(R->bool)->(L->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    (* the lift of the point: a homomorphism, its kernel, its determinant *)
    GVAR_TAC(fun v -> MP_TAC(ISPECL
      [v "G"; v "rr";
       `dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
       `(pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f`;
       v "rho"; v "p"; v "c"; v "hp"; v "dres"; v "N"]
      POINT_LIFT_TRIVIAL_DET_CYCLOTOMIC)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          length(fst(strip_forall(concl th))) = 5)) THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[DUAL_NUMBERS_RING_OF_NUM; DUAL_NUMBERS_RING] THEN
        USE_THEN "pNE" SUBST1_TAC THEN REFL_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rhgl") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Udet")))) THEN
    SUBGOAL_THEN
     `?U. U subgroup_of galois_group(padic_integer_ring p,(c:C ring))
                          (hp o padic_integer_inclusion p) /\
          open_in (krull_topology(padic_integer_ring p,c)
                     (hp o padic_integer_inclusion p)) U /\
          (!t. t IN U
               ==> ring_matrix_map
                     ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                     ((rho:H->R^2^2) ((dres:(C->C)->H) t)) =
                   ring_matrix_1
                     (dual_numbers_ring(quotient_ring (l:L ring)
                        (ideal_pow l m (SUC n)))))`
    (X_CHOOSE_THEN `U:(C->C)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U1")))) THENL
     [EXISTS_TAC
       `lift_kernel (galois_group(padic_integer_ring p,(c:C ring))
                      (hp o padic_integer_inclusion p))
          (dimindex(:2))
          (dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))
          (\s. matrix_action
                 (dual_numbers_ring(quotient_ring l (ideal_pow l m (SUC n))))
                 (\gg. ring_matrix_map
                         ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                           f)
                         ((rho:H->R^2^2) gg))
                 ((dres:(C->C)->H) s))` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has_const "open_in" th)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
          ==> ring_matrix_map FST
                (ring_matrix_map
                 ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                   ((rho:H->R^2^2)
                      ((dres:(C->C)->H) t))) =
              ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                (ring_matrix_map ((x0:T->L) o th)
                 ((rho:H->R^2^2)
                  ((dres:(C->C)->H) t)))`
    (LABEL_TAC "fstrh") THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[RING_MATRIX_MAP_COMPOSE] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!t. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
          ==> ring_matrix_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC
            n)))
            (ring_matrix_inv (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
             (ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                  (P0:L^2^2)))
                (ring_matrix_mul
                 (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
                   (ring_matrix_map FST
                      (ring_matrix_map
                       ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                         ((rho:H->R^2^2)
                            ((dres:(C->C)->H) t))))
                              (ring_matrix_map
                               (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                  (P0:L^2^2))) =
              ring_matrix_map (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                ((yf:(C->C)->L^2^2) t)`
    (LABEL_TAC "fsty") THENL
     [REPEAT STRIP_TAC THEN USE_THEN "fstrh" (fun th -> ASM_SIMP_TAC[th]) THEN
      USE_THEN "ymap" (fun th -> ASM_SIMP_TAC[th]);
      ALL_TAC] THEN
    (* the line of the lift of the point *)
    FIRST_ASSUM(MP_TAC o SPECL
     [`n:num`; `(pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f`] o
     check (fun th -> is_forall(concl th) && has_const "ring_unit" th &&
                      has_const "matrix_action" th)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num->(L->bool)#(L->bool)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (LABEL_TAC "hord2") (LABEL_TAC "hord3"))))) THEN
    (* the frame of the lift *)
    MP_TAC(ISPECL
     [`(galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`;
                 `(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                 `(\t. ring_matrix_map
                   ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                 ((rho:H->R^2^2)
                  ((dres:(C->C)->H) t)))`;
                 `(ring_matrix_map
                   (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                  (P0:L^2^2))`;
      `{t:C->C | t IN group_carrier
        (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ (gv:C->real) y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)}`;
      `u:num->(L->bool)#(L->bool)`; `t0:C->C`] DUAL_NUMBERS_ORDINARY_FRAME_2)
        THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
        USE_THEN "fsty" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
          `(t:C->C) IN group_carrier
           (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)]) THEN
        SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
        USE_THEN "yb" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_0 THEN ASM_REWRITE_TAC[];
        USE_THEN "hord2" MP_TAC THEN REWRITE_TAC[matrix_action] THEN
        SIMP_TAC[];
        USE_THEN "hord3" MP_TAC THEN REWRITE_TAC[matrix_action] THEN
        SIMP_TAC[GSYM CONJ_ASSOC];
        SIMP_TAC[];
        USE_THEN "fsty" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
          `(t0:C->C) IN group_carrier
           (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)]) THEN
        SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:num->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `d2:num->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `chi1:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `chi2:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `cn:(C->C)->(L->bool)#(L->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "df1")
       (CONJUNCTS_THEN2 (LABEL_TAC "df2") (CONJUNCTS_THEN2 (LABEL_TAC "df3")
         (LABEL_TAC "df4"))))))) o BETA_RULE))))) THEN
    MAP_EVERY EXISTS_TAC
     [`d1:num->(L->bool)#(L->bool)`; `d2:num->(L->bool)#(L->bool)`;
      `chi1:(C->C)->(L->bool)#(L->bool)`; `chi2:(C->C)->(L->bool)#(L->bool)`;
      `cn:(C->C)->(L->bool)#(L->bool)`; `U:(C->C)->bool`] THEN
    CONJ_TAC THENL [USE_THEN "rhgl" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       `matrix_action
          (dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))
          (\t. ring_matrix_map
                 ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                 ((rho:H->R^2^2) ((dres:(C->C)->H) t))) =
        (\s. matrix_action
               (dual_numbers_ring(quotient_ring l (ideal_pow l m (SUC n))))
               (\gg. ring_matrix_map (pt f) (rho gg)) (dres s))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; matrix_action]; ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && has_const "open_in" th)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "df1" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "df2" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "df3" MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`s:C->C`; `e:num`] THEN STRIP_TAC THEN
      USE_THEN "df1" (MP_TAC o SPEC `s:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "Udet" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN
      USE_THEN "df4" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ONCE_REWRITE_TAC[PAIR_EQ_COMPONENTWISE] THEN REWRITE_TAC[FST; SND] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "fsty" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
          `(t:C->C) IN group_carrier
           (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)]) THEN
        SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH];
        EXPAND_TAC "mc" THEN REWRITE_TAC[RING_MATRIX_MAP_COMPOSE]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "df4" (MP_TAC o SPEC `sg:C->C`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "fsty"
        (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
          `(sg:C->C) IN group_carrier
           (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)]) THEN
      SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:C->C` THEN DISCH_TAC THEN EXPAND_TAC "mc" THEN
    REWRITE_TAC[GSYM RING_MATRIX_MAP_COMPOSE] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC RING_MATRIX_MAP_SND_1_CORNER THEN
      ASM_REWRITE_TAC[RING_MATRIX_INV];
    ALL_TAC] THEN
  (* Kummer data over l / m^(SUC n) and over its dual numbers *)
  GVAR_TAC(fun v -> MP_TAC(ISPECL
    [v "p"; v "c"; v "hp"; v "gv"; v "N"; v "zeta"]
    (INST_TYPE [`:L->bool`,`:R`; `:(L->bool)#(L->bool)`,`:S`]
       PADIC_INERTIA_KUMMER_DATA_LINEAR))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "kda") (CONJUNCTS_THEN2
    (LABEL_TAC "kdb") (CONJUNCTS_THEN2 (LABEL_TAC "kdc") (CONJUNCTS_THEN2
    (LABEL_TAC "kdd") (CONJUNCTS_THEN2 (LABEL_TAC "kde") (K ALL_TAC)))))) THEN
  GVAR_TAC(fun v -> MP_TAC(ISPECL
    [v "p"; v "c"; v "hp"; v "gv"; v "N"; v "zeta"]
    (INST_TYPE [`:(L->bool)#(L->bool)`,`:R`; `:(L->bool)#(L->bool)`,`:S`]
       PADIC_INERTIA_KUMMER_DATA_LINEAR))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "kBc") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "kBe") (LABEL_TAC "kBf")))))) THEN
  (* lam f = the valuation sum of Kummer data of mc f *)
  ABBREV_TAC
   `lam = \f:(R->bool)->(L->bool).
      @v:L->bool. ?nd (b:num->C) (nn:num->num) (u:num->C) (a:num->L->bool).
    (!i. 1 <= i /\ i <= nd
      ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
          (gv:C->real)(u i) = &1 /\
          (!t. t IN group_carrier (galois_group(padic_integer_ring
            p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)
               ==> t(u i) = u i) /\
          ring_pow c (b i) (p EXP N) =
          ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
          a i IN ring_carrier
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))) /\
    (!t kx. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1) /\
        (!i. 1 <= i /\ i <= nd
             ==> t(b i) = ring_mul c (ring_pow c zeta (kx i)) (b i))
        ==>
          (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t = ring_sum
              (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
                     (\i. ring_mul (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))
                      (ring_of_num (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n))) (kx i)) (a i))) /\
    ring_sum (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
      (\i. ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
       (ring_of_num (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (nn i))
       (a i)) = v` THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
        ==> (?nd (b:num->C) (nn:num->num) (u:num->C) (a:num->L->bool).
    (!i. 1 <= i /\ i <= nd
      ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
          (gv:C->real)(u i) = &1 /\
          (!t. t IN group_carrier (galois_group(padic_integer_ring
            p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)
               ==> t(u i) = u i) /\
          ring_pow c (b i) (p EXP N) =
          ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
          a i IN ring_carrier
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))) /\
    (!t kx. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1) /\
        (!i. 1 <= i /\ i <= nd
             ==> t(b i) = ring_mul c (ring_pow c zeta (kx i)) (b i))
        ==>
          (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t = ring_sum
              (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
                     (\i. ring_mul (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))
                      (ring_of_num (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n))) (kx i)) (a i))))
                                      /\
            (!nd (b:num->C) (nn:num->num) (u:num->C) (a:num->L->bool).
    (!i. 1 <= i /\ i <= nd
      ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
          gv(u i) = &1 /\
          (!t. t IN group_carrier (galois_group(padic_integer_ring
            p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)
               ==> t(u i) = u i) /\
          ring_pow c (b i) (p EXP N) =
          ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
          a i IN ring_carrier
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))) /\
    (!t kx. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1) /\
        (!i. 1 <= i /\ i <= nd
             ==> t(b i) = ring_mul c (ring_pow c zeta (kx i)) (b i))
        ==>
          (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t = ring_sum
              (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
                     (\i. ring_mul (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))
                      (ring_of_num (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n))) (kx i)) (a i)))
    ==> ring_sum (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
      (\i. ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
       (ring_of_num (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (nn i))
       (a i)) = (lam:((R->bool)->(L->bool))->(L->bool))
      f) /\
            (lam:((R->bool)->(L->bool))->(L->bool))
              f IN ring_carrier
              (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`
  (LABEL_TAC "lamf") THENL
   [X_GEN_TAC `(f:(R->bool)->(L->bool))` THEN
    DISCH_TAC THEN
    USE_THEN "perf" (MP_TAC o SPEC
                     `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d1:num->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `d2:num->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `chi1:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `chi2:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `cn:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `U:(C->C)->bool`
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "q1")
      (CONJUNCTS_THEN2 (LABEL_TAC "q2") (CONJUNCTS_THEN2 (LABEL_TAC "q3")
      (CONJUNCTS_THEN2 (LABEL_TAC "q4") (CONJUNCTS_THEN2 (LABEL_TAC "q5")
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "q6")))))))))))))))))))) THEN
    SUBGOAL_THEN
     `?nd (b:num->C) (nn:num->num) (u:num->C) (a:num->L->bool).
    (!i. 1 <= i /\ i <= nd
      ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
          (gv:C->real)(u i) = &1 /\
          (!t. t IN group_carrier (galois_group(padic_integer_ring
            p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)
               ==> t(u i) = u i) /\
          ring_pow c (b i) (p EXP N) =
          ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
          a i IN ring_carrier
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))) /\
    (!t kx. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1) /\
        (!i. 1 <= i /\ i <= nd
             ==> t(b i) = ring_mul c (ring_pow c zeta (kx i)) (b i))
        ==>
          (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t = ring_sum
              (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
                     (\i. ring_mul (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))
                      (ring_of_num (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n))) (kx i)) (a i)))`
    (LABEL_TAC "ex") THENL
     [USE_THEN "kda" (MP_TAC o ISPECL
        [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
         `(mc:((R->bool)->(L->bool))->(C->C)->(L->bool))
           (f:(R->bool)->(L->bool))`; `U:(C->C)->bool`]) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "pNE" ACCEPT_TAC;
        X_GEN_TAC `t:C->C` THEN STRIP_TAC THEN
        USE_THEN "q5" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
        USE_THEN "q1" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        UNDISCH_TAC `(cn:(C->C)->(L->bool)#(L->bool)) t IN
                     ring_carrier (dual_numbers_ring(quotient_ring (l:L ring)
                                                     (ideal_pow l m (SUC
                                                                     n))))`
                                                                       THEN
        ASM_REWRITE_TAC[IN_DUAL_NUMBERS_RING_CARRIER] THEN SIMP_TAC[];
        MAP_EVERY X_GEN_TAC [`s:C->C`; `t:C->C`; `e:num`] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         `group_mul (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) s t IN group_carrier
                   (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`
        ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
        USE_THEN "q1" (MP_TAC o SPEC `s:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        USE_THEN "q1" (MP_TAC o SPEC `t:C->C`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
        SUBGOAL_THEN
         `(chi2:(C->C)->(L->bool)#(L->bool)) s = ring_1
          (dual_numbers_ring(quotient_ring (l:L ring)
                             (ideal_pow l m (SUC n)))) /\
          chi2 t = ring_1 (dual_numbers_ring(quotient_ring (l:L ring)
                                             (ideal_pow l m (SUC n))))`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN USE_THEN "q3" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(chi1:(C->C)->(L->bool)#(L->bool)) s = ring_of_num
          (dual_numbers_ring(quotient_ring (l:L ring)
                             (ideal_pow l m (SUC n)))) e`
        ASSUME_TAC THENL
         [USE_THEN "q4" (MP_TAC o SPECL [`s:C->C`; `e:num`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
            concl th = `(chi2:(C->C)->(L->bool)#(L->bool)) s =
                        ring_1 (dual_numbers_ring(quotient_ring (l:L ring)
                                                  (ideal_pow l m (SUC
                                                                  n))))`)) THEN
          MP_TAC(ISPECL [`(dual_numbers_ring(quotient_ring (l:L ring)
                                             (ideal_pow l m (SUC n))))`;
                         `(chi1:(C->C)->(L->bool)#(L->bool)) s`]
            RING_MUL_RID) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          SIMP_TAC[];
          ALL_TAC] THEN
        USE_THEN "q2" (MP_TAC o SPECL [`s:C->C`; `t:C->C`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
        USE_THEN "q5" (fun th ->
          MP_TAC(MATCH_MP th
                 (ASSUME `(s:C->C) IN group_carrier
                          (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)) THEN
          MP_TAC(MATCH_MP th
                 (ASSUME `(t:C->C) IN group_carrier
                          (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)) THEN
          MP_TAC(MATCH_MP th (ASSUME
            `group_mul (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) s t IN group_carrier
                   (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`))) THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[DUAL_NUMBERS_RING_OF_NUM; DUAL_NUMBERS_RING] THEN
        REWRITE_TAC[PAIR_EQ] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
        DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN
         `(mc:((R->bool)->(L->bool))->(C->C)->(L->bool))
           (f:(R->bool)->(L->bool)) s IN ring_carrier
               (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) /\
          (mc:((R->bool)->(L->bool))->(C->C)->(L->bool))
            (f:(R->bool)->(L->bool)) t IN ring_carrier
                (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) /\
          (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
            (((yf:(C->C)->L^2^2) s)$1$2) IN ring_carrier
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) /\
          (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
            (((yf:(C->C)->L^2^2) t)$1$2) IN ring_carrier
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`
        STRIP_ASSUME_TAC THENL
         [MP_TAC(ASSUME `(cn:(C->C)->(L->bool)#(L->bool)) s IN
           ring_carrier (dual_numbers_ring(quotient_ring (l:L ring)
             (ideal_pow l m (SUC n))))`) THEN
          MP_TAC(ASSUME `(cn:(C->C)->(L->bool)#(L->bool)) t IN
            ring_carrier (dual_numbers_ring(quotient_ring (l:L ring)
              (ideal_pow l m (SUC n))))`) THEN
          USE_THEN "q5" (fun th -> REWRITE_TAC
           [MATCH_MP th (ASSUME
                         `(s:C->C) IN group_carrier
                          (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`);
            MATCH_MP th (ASSUME
                         `(t:C->C) IN group_carrier
                          (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)]) THEN
          REWRITE_TAC[IN_DUAL_NUMBERS_RING_CARRIER; FST; SND] THEN SIMP_TAC[];
          ALL_TAC] THEN
        ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_ADD_LZERO;
                     RING_MUL_LID; RING_MUL; RING_OF_NUM] THEN
        MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_MUL; RING_OF_NUM];
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        REPEAT STRIP_TAC THEN USE_THEN "q6" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `?nd (b:num->C) (nn:num->num) (u:num->C) (a:num->L->bool).
    (!i. 1 <= i /\ i <= nd
      ==> b i IN ring_carrier c /\ u i IN ring_carrier c /\
          (gv:C->real)(u i) = &1 /\
          (!t. t IN group_carrier (galois_group(padic_integer_ring
            p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)
               ==> t(u i) = u i) /\
          ring_pow c (b i) (p EXP N) =
          ring_mul c (ring_pow c (ring_of_num c p) (nn i)) (u i) /\
          a i IN ring_carrier
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))) /\
    (!t kx. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1) /\
        (!i. 1 <= i /\ i <= nd
             ==> t(b i) = ring_mul c (ring_pow c zeta (kx i)) (b i))
        ==>
          (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t = ring_sum
              (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
                     (\i. ring_mul (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))
                      (ring_of_num (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n))) (kx i)) (a i))) /\
    ring_sum (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nd)
      (\i. ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
       (ring_of_num (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (nn i))
       (a i)) = (lam:((R->bool)->(L->bool))->(L->bool))
      (f:(R->bool)->(L->bool))`
    (LABEL_TAC "sel") THENL
     [EXPAND_TAC "lam" THEN REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
      USE_THEN "ex" (X_CHOOSE_THEN `nd:num` (X_CHOOSE_THEN `b:num->C`
       (X_CHOOSE_THEN `nn:num->num` (X_CHOOSE_THEN `u:num->C`
       (X_CHOOSE_THEN `a:num->L->bool` STRIP_ASSUME_TAC))))) THEN
      EXISTS_TAC `ring_sum (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
                  (1..nd) (\i. ring_mul
                           (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
                           (ring_of_num (quotient_ring (l:L ring)
                                         (ideal_pow l m (SUC n))) (nn i))
                           (a i))` THEN
      MAP_EVERY EXISTS_TAC [`nd:num`; `b:num->C`; `nn:num->num`; `u:num->C`;
                            `a:num->L->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [USE_THEN "ex" ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`nd:num`; `b:num->C`; `nn:num->num`; `u:num->C`;
                           `a:num->L->bool`] THEN STRIP_TAC THEN
      USE_THEN "sel" (X_CHOOSE_THEN `nd':num` (X_CHOOSE_THEN `b':num->C`
       (X_CHOOSE_THEN `nn':num->num` (X_CHOOSE_THEN `u':num->C`
       (X_CHOOSE_THEN `a':num->L->bool` STRIP_ASSUME_TAC))))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) =
          `(lam:((R->bool)->(L->bool))->(L->bool))
           (f:(R->bool)->(L->bool))`)) THEN
      USE_THEN "kdb" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC
        [`(mc:((R->bool)->(L->bool))->(C->C)->(L->bool))
          (f:(R->bool)->(L->bool))`; `b:num->C`; `u:num->C`;
                            `b':num->C`; `u':num->C`] THEN
      ASM_REWRITE_TAC[];
      USE_THEN "sel" (X_CHOOSE_THEN `nd':num` (X_CHOOSE_THEN `b':num->C`
       (X_CHOOSE_THEN `nn':num->num` (X_CHOOSE_THEN `u':num->C`
       (X_CHOOSE_THEN `a':num->L->bool` STRIP_ASSUME_TAC))))) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
        rhs(concl th) =
          `(lam:((R->bool)->(L->bool))->(L->bool))
           (f:(R->bool)->(L->bool))`)) THEN
      REWRITE_TAC[RING_SUM]];
    ALL_TAC] THEN

  (* the second component of pt f on matrices; mc is linear in f *)
  SUBGOAL_THEN
   `!fq (z:R^2^2).
        ring_matrix_map (SND o
                         (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                           fq) z =
                  ((lambda i k. fq((right_coset
             (subgroup_generated
               (ring_additive_group
                (rr:R ring))
               (ring_kernel((rr:R ring),l)
                ((x0:T->L) o
           (th:R->T))))
             (ideal_pow (rr:R ring)
              (ring_kernel((rr:R ring),l)
               ((x0:T->L) o
           (th:R->T))) 2))
               (ring_sub (rr:R ring)
                ((z:R^2^2)$i$k)
                 ((h:L->R)
                  (((x0:T->L) o
           (th:R->T))
             (z$i$k)))))):(L->bool)^2^2)`
  (LABEL_TAC "mapl") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "pt" THEN
    REWRITE_TAC[ring_matrix_map; o_THM; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!fq (z:R^2^2).
        fq IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) /\
             ring_matrix (rr:R ring) z
        ==> ring_matrix (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
          (ring_matrix_map
           (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) fq) z)`
  (LABEL_TAC "mapm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MATRIX_MAP_RING_MATRIX THEN
    EXISTS_TAC `(rr:R ring)` THEN ASM_REWRITE_TAC[o_THM] THEN
    X_GEN_TAC `y:R` THEN DISCH_TAC THEN
    USE_THEN "psf" (MP_TAC o SPEC
                    `((fq:(R->bool)->(L->bool)))`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`(rr:R ring)`;
                   `(dual_numbers_ring(quotient_ring (l:L ring)
                                       (ideal_pow l m (SUC n))))`;
                   `(pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) fq`;
                   `y:R`]
      RING_HOMOMORPHISM_IN_CARRIER) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_DUAL_NUMBERS_RING_CARRIER] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
        ==> ring_matrix (rr:R ring)
          ((rho:H->R^2^2) ((dres:(C->C)->H) t))`
  (LABEL_TAC "rhomt") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(dres:(C->C)->H) t IN group_carrier G` ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]
       o
        check (fun th -> try rand(concl th) = `dres:(C->C)->H`
                         with Failure _ -> false)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism] o
      check (fun th -> try rand(concl th) =
        `rho:H->R^2^2` with Failure _ -> false)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP; IN_ELIM_THM]
      THEN
    DISCH_THEN(MP_TAC o SPEC `(dres:(C->C)->H) t`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f f' t. f IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) /\ f' IN
             group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) /\ t IN
             group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
             ==>
               (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) (group_mul (FST
                 (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) f f') t =
                 ring_add (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
                   (mc f t) (mc f' t)`
  (LABEL_TAC "mcadd") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix
                  (rr:R ring) ((rho:H->R^2^2)
                        ((dres:(C->C)->H) t))` ASSUME_TAC THENL
     [USE_THEN "rhomt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_map
      (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                  (group_mul (FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) f f'))
             ((rho:H->R^2^2) ((dres:(C->C)->H) t)) =
      ring_matrix_add (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
        (ring_matrix_map
         (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t)))
        (ring_matrix_map
         (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f')
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t)))`
    SUBST1_TAC THENL
     [USE_THEN "mapl" (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`l:L ring`;
                     `(rr:R ring)`;
                     `(h:L->R)`;
                `((x0:T->L) o
           (th:R->T))`;
                     `ideal_pow (l:L ring) m (SUC n)`;
                     `((rho:H->R^2^2)
                       ((dres:(C->C)->H) t))`;
                     `(f:(R->bool)->(L->bool))`;
                     `(f':(R->bool)->(L->bool))`;
                     `ring_1 l:L`]
        COTANGENT_HOM_LAMBDA_LINEAR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                   `(ring_matrix_map
                     (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                  (P0:L^2^2))`; `ring_matrix_inv
                                 (quotient_ring (l:L ring)
                                  (ideal_pow l m (SUC n)))
                                 (ring_matrix_map
                                  (ring_coset l (ideal_pow
                                                 (l:L ring) m (SUC n)))
                  (P0:L^2^2))`;
                   `ring_matrix_map
                    (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                      f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t))`;
                   `ring_matrix_map
                    (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                      f')
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t))`;
                   `ring_1 (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`]
                     RING_MATRIX_CORNER_LINEAR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MATRIX_INV; RING_1]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(a:L) f t. a IN ring_carrier l /\ f IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) /\
                t IN group_carrier
                  (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
                ==>
                  (mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) (SND
                    (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))) a f) t =
                    ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
                      ((ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                       a) (mc f t)`
  (LABEL_TAC "mcsc") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_matrix
                  (rr:R ring) ((rho:H->R^2^2)
                        ((dres:(C->C)->H) t))` ASSUME_TAC THENL
     [USE_THEN "rhomt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "mc" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_matrix_map
      (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                  (SND (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))) a f))
             ((rho:H->R^2^2) ((dres:(C->C)->H) t)) =
      ring_matrix_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
        (ring_matrix_scalar (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
         ((ring_coset l (ideal_pow (l:L ring) m (SUC n))) a))
        (ring_matrix_map
         (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t)))`
    SUBST1_TAC THENL
     [USE_THEN "mapl" (fun th -> REWRITE_TAC[th]) THEN
      MP_TAC(ISPECL [`l:L ring`;
                     `(rr:R ring)`;
                     `(h:L->R)`;
                `((x0:T->L) o
           (th:R->T))`;
                     `ideal_pow (l:L ring) m (SUC n)`;
                     `((rho:H->R^2^2)
                       ((dres:(C->C)->H) t))`;
                     `(f:(R->bool)->(L->bool))`;
                     `(f:(R->bool)->(L->bool))`; `a:L`]
        COTANGENT_HOM_LAMBDA_LINEAR) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                   `(ring_matrix_map
                     (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
                  (P0:L^2^2))`; `ring_matrix_inv
                                 (quotient_ring (l:L ring)
                                  (ideal_pow l m (SUC n)))
                                 (ring_matrix_map
                                  (ring_coset l (ideal_pow
                                                 (l:L ring) m (SUC n)))
                  (P0:L^2^2))`;
                   `ring_matrix_map
                    (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                      f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t))`;
                   `ring_matrix_map
                    (SND o (pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool))
                      f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t))`;
                   `(ring_coset l (ideal_pow (l:L ring) m (SUC n))) a`]
                     RING_MATRIX_CORNER_LINEAR) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_MATRIX_INV] THEN
      MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN

  (* lam is additive *)
  SUBGOAL_THEN
   `!f f'. f IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) /\ f' IN
             group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
        ==> (lam:((R->bool)->(L->bool))->(L->bool))
          (group_mul (FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) f f') =
            ring_add (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
              ((lam:((R->bool)->(L->bool))->(L->bool))
               f)
              ((lam:((R->bool)->(L->bool))->(L->bool))
               f')`
  (LABEL_TAC "lamadd") THENL
   [MAP_EVERY X_GEN_TAC
    [`(f:(R->bool)->(L->bool))`;
     `(f':(R->bool)->(L->bool))`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_mul (FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
             (f:(R->bool)->(L->bool))
             (f':(R->bool)->(L->bool)) IN
             group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "lamf" (MP_TAC o SPEC
                     `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `nd1:num` (X_CHOOSE_THEN `b1:num->C`
      (X_CHOOSE_THEN `nn1:num->num` (X_CHOOSE_THEN `u1:num->C`
      (X_CHOOSE_THEN `a1:num->L->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "dc1") (LABEL_TAC "dr1")))))))
     (MP_TAC o SPECL [`nd1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`;
                      `a1:num->L->bool`] o CONJUNCT1)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(LABEL_TAC "e1")] THEN
    USE_THEN "lamf" (MP_TAC o SPEC
                     `(f':(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `nd2:num` (X_CHOOSE_THEN `b2:num->C`
      (X_CHOOSE_THEN `nn2:num->num` (X_CHOOSE_THEN `u2:num->C`
      (X_CHOOSE_THEN `a2:num->L->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "dc2") (LABEL_TAC "dr2")))))))
     (MP_TAC o SPECL [`nd2:num`; `b2:num->C`; `nn2:num->num`; `u2:num->C`;
                      `a2:num->L->bool`] o CONJUNCT1)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(LABEL_TAC "e2")] THEN
    USE_THEN "kdc" (MP_TAC o SPECL
                    [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                     `(mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f`;
                       `(mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f'`;
      `nd1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`; `a1:num->L->bool`;
      `nd2:num`; `b2:num->C`; `nn2:num->num`; `u2:num->C`; `a2:num->L->bool`])
    THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `nd3:num` (X_CHOOSE_THEN `b3:num->C`
      (X_CHOOSE_THEN `nn3:num->num` (X_CHOOSE_THEN `u3:num->C`
      (X_CHOOSE_THEN `a3:num->L->bool` (CONJUNCTS_THEN2 (LABEL_TAC "dc3")
        (CONJUNCTS_THEN2 (LABEL_TAC "dr3") (LABEL_TAC "ds3")))))))) THEN
    USE_THEN "lamf" (MP_TAC o SPEC
      `group_mul (FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
             (f:(R->bool)->(L->bool))
             (f':(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
               [`nd3:num`; `b3:num->C`; `nn3:num->num`; `u3:num->C`;
                `a3:num->L->bool`] o
      CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "dc3" ACCEPT_TAC;
        MAP_EVERY X_GEN_TAC [`t:C->C`; `kx:num->num`] THEN STRIP_TAC THEN
        USE_THEN "mcadd"
          (MP_TAC o SPECL [`(f:(R->bool)->(L->bool))`;
                           `(f':(R->bool)->(L->bool))`;
                           `t:C->C`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "dr3" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ds3" SUBST1_TAC THEN
    USE_THEN "e1" SUBST1_TAC THEN USE_THEN "e2" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  (* lam commutes with scalars *)
  SUBGOAL_THEN
   `!(a:L) f. a IN ring_carrier l /\ f IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
        ==> (lam:((R->bool)->(L->bool))->(L->bool))
          (SND (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))) a f) =
            ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
              ((ring_coset l (ideal_pow (l:L ring) m (SUC n))) a)
              ((lam:((R->bool)->(L->bool))->(L->bool))
               f)`
  (LABEL_TAC "lamsc") THENL
   [MAP_EVERY X_GEN_TAC
    [`a:L`; `(f:(R->bool)->(L->bool))`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `SND (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))) a
             (f:(R->bool)->(L->bool)) IN
             group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))`
             ASSUME_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`; `(hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))`]
             MODULE_SMUL_GEN) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC MODULE_HOM_MODULE THEN CONJ_TAC THENL
         [MATCH_MP_TAC MODULE_COTANGENT_MODULE THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC MODULE_QUOTIENT_RING_MODULE THEN ASM_REWRITE_TAC[]];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "lamf" (MP_TAC o SPEC
                     `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `nd1:num` (X_CHOOSE_THEN `b1:num->C`
      (X_CHOOSE_THEN `nn1:num->num` (X_CHOOSE_THEN `u1:num->C`
      (X_CHOOSE_THEN `a1:num->L->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "dc1") (LABEL_TAC "dr1")))))))
     (MP_TAC o SPECL [`nd1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`;
                      `a1:num->L->bool`] o CONJUNCT1)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(LABEL_TAC "e1")] THEN
    USE_THEN "kde" (MP_TAC o SPECL
                    [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                     `(ring_coset l (ideal_pow (l:L ring) m (SUC n))) a`;
                     `(mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f`;
      `nd1:num`; `b1:num->C`; `nn1:num->num`; `a1:num->L->bool`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `l:L ring` THEN ASM_REWRITE_TAC[];
        USE_THEN "dc1" (fun th -> SMT_TAC[th]);
        USE_THEN "dr1" ACCEPT_TAC];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ka1")
        (CONJUNCTS_THEN2 (LABEL_TAC "kr1") (LABEL_TAC "ks1")))] THEN
    USE_THEN "lamf" (MP_TAC o SPEC `SND (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))) a
             (f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`nd1:num`; `b1:num->C`; `nn1:num->num`;
      `u1:num->C`; `\i. ring_mul
                    (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
                    ((ring_coset l (ideal_pow (l:L ring) m (SUC n))) a)
                    ((a1:num->L->bool) i)`] o
      CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "dc1" (fun th1 -> USE_THEN "ka1" (fun th2 ->
          SMT_TAC[th1; th2]));
        MAP_EVERY X_GEN_TAC [`t:C->C`; `kx:num->num`] THEN STRIP_TAC THEN
        USE_THEN "mcsc" (MP_TAC o SPECL
                         [`a:L`;
                          `(f:(R->bool)->(L->bool))`;
                          `t:C->C`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
        USE_THEN "kr1" MATCH_MP_TAC THEN
        REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "ks1" SUBST1_TAC THEN USE_THEN "e1" SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN

  (* (alpha^2 - 1) lam f = 0, and lam f = 0 makes f vanish: for one f *)
  SUBGOAL_THEN
   `!f. f IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n)))))
        ==> ring_mul (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
          (ring_sub (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
           (ring_pow (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
            ((ring_coset l (ideal_pow (l:L ring) m (SUC n))) alpha) 2)
              (ring_1 (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))))
                ((lam:((R->bool)->(L->bool))->(L->bool)) f) = ring_0
                    (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) /\
            ((lam:((R->bool)->(L->bool))->(L->bool))
             f = ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
             ==> !y. y IN ring_kernel((rr:R ring),
                                      l) ((x0:T->L) o
           (th:R->T)) /\ th
             y IN ideal_pow (tq:T ring)
             (ring_kernel((tq:T ring),l) x0) 2
                     ==> f((right_coset
             (subgroup_generated
               (ring_additive_group
                (rr:R ring))
               (ring_kernel((rr:R ring),l)
                ((x0:T->L) o
           (th:R->T))))
             (ideal_pow (rr:R ring)
              (ring_kernel((rr:R ring),l)
               ((x0:T->L) o
           (th:R->T))) 2))
             y) = ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`
  (LABEL_TAC "l67") THENL
   [X_GEN_TAC `(f:(R->bool)->(L->bool))` THEN
    DISCH_TAC THEN
    USE_THEN "psf" (MP_TAC o SPEC
                    `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "psrh")
     (CONJUNCTS_THEN2 (LABEL_TAC "psfst")
     (CONJUNCTS_THEN2 (LABEL_TAC "psc")
     (LABEL_TAC "psfi"))))) THEN
    USE_THEN "perf" (MP_TAC o SPEC
                     `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ee1:num->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `ee2:num->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `chi1:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `chi2:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `cn:(C->C)->(L->bool)#(L->bool)`
     (X_CHOOSE_THEN `U:(C->C)->bool` (CONJUNCTS_THEN2 (LABEL_TAC "rhgl")
     (CONJUNCTS_THEN2 (LABEL_TAC "rhlk")
     (CONJUNCTS_THEN2 (LABEL_TAC "ee1")
     (CONJUNCTS_THEN2 (LABEL_TAC "ee2")
     (CONJUNCTS_THEN2 (LABEL_TAC "eedet")
     (CONJUNCTS_THEN2 (LABEL_TAC "pfs")
     (CONJUNCTS_THEN2 (LABEL_TAC "pfm")
     (CONJUNCTS_THEN2 (LABEL_TAC "pfi")
     (CONJUNCTS_THEN2 (LABEL_TAC "pfc")
     (CONJUNCTS_THEN2 (LABEL_TAC "pfcc")
     (CONJUNCTS_THEN2 (LABEL_TAC "pfsg")
     (K ALL_TAC)))))))))))))))))) THEN
    USE_THEN "lamf" (MP_TAC o SPEC
                     `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `nd1:num` (X_CHOOSE_THEN `b1:num->C`
      (X_CHOOSE_THEN `nn1:num->num` (X_CHOOSE_THEN `u1:num->C`
      (X_CHOOSE_THEN `a1:num->L->bool`
       (CONJUNCTS_THEN2 (LABEL_TAC "dc1") (LABEL_TAC "dr1")))))))
     (MP_TAC o SPECL [`nd1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`;
                      `a1:num->L->bool`] o CONJUNCT1)) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(LABEL_TAC "e1")] THEN
    USE_THEN "lamf" (MP_TAC o SPEC
                     `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                    DISCH_THEN(LABEL_TAC "lfE" o CONJUNCT2 o CONJUNCT2)] THEN
    (* the Kummer data of the corner of the point x0 o th *)
    SUBGOAL_THEN `(!t kx. t IN group_carrier
                   (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ (gv:C->real) y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1) /\
        (!i. 1 <= i /\ i <= nk
             ==> t(bk i) = ring_mul c (ring_pow c zeta (kx i)) (bk i))
        ==> (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
          (((yf:(C->C)->L^2^2) t)$1$2) = ring_sum
          (quotient_ring (l:L ring) (ideal_pow l m (SUC n))) (1..nk)
                     (\i. ring_mul (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))
                      (ring_of_num (quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n))) (kx i)) (ak i)))`
    (LABEL_TAC "kd0y") THENL
     [EXPAND_TAC "yf" THEN REWRITE_TAC[] THEN USE_THEN "kd0b" ACCEPT_TAC;
      ALL_TAC] THEN
    (* into the dual numbers: (yf12,0) and eps (mc f,0) *)
    USE_THEN "kdd" (MP_TAC o SPECL
                    [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                     `(dual_numbers_ring(quotient_ring (l:L ring)
                                         (ideal_pow l m (SUC n))))`;
      `\x:L->bool. x,ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC
        n)))`;
      `\t:C->C. (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
       (((yf:(C->C)->L^2^2) t)$1$2)`;
      `nk:num`; `bk:num->C`; `nnk:num->num`; `uk:num->C`;
      `ak:num->L->bool`]) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "kd0a" (fun th -> SMT_TAC[th]);
                      USE_THEN "kd0y" ACCEPT_TAC];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ka0")
        (CONJUNCTS_THEN2 (LABEL_TAC "kr0") (LABEL_TAC "ks0")))] THEN
    USE_THEN "kdd" (MP_TAC o SPECL
                    [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                     `(dual_numbers_ring(quotient_ring (l:L ring)
                                         (ideal_pow l m (SUC n))))`;
      `\x:L->bool. x,ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC
        n)))`;
      `(mc:((R->bool)->(L->bool))->(C->C)->(L->bool))
       f`;
      `nd1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`;
      `a1:num->L->bool`]) THEN
    REWRITE_TAC[RING_HOMOMORPHISM_DUAL_NUMBERS_INCLUSION] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "dc1" (fun th -> SMT_TAC[th]);
                      USE_THEN "dr1" ACCEPT_TAC];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ka1")
        (CONJUNCTS_THEN2 (LABEL_TAC "kr1") (LABEL_TAC "ks1")))] THEN
    USE_THEN "kBe" (MP_TAC o SPECL
                    [`(dual_numbers_ring(quotient_ring (l:L ring)
                                         (ideal_pow l m (SUC n))))`;
                     `(ring_0 (quotient_ring (l:L ring)
                               (ideal_pow l m (SUC n))),ring_1
                       (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`;
      `\t:C->C. ((mc:((R->bool)->(L->bool))->(C->C)->(L->bool)) f t,ring_0
            (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`; `nd1:num`;
          `b1:num->C`;
      `nn1:num->num`; `\i. (a1:num->L->bool) i,ring_0
                       (quotient_ring (l:L ring)
                        (ideal_pow l m (SUC n)))`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[IN_DUAL_NUMBERS_RING_CARRIER; RING_0; RING_1];
        USE_THEN "ka1" ACCEPT_TAC; USE_THEN "kr1" ACCEPT_TAC];
      DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ka2")
        (CONJUNCTS_THEN2 (LABEL_TAC "kr2") (LABEL_TAC "ks2")))] THEN
    USE_THEN "kBc" (MP_TAC o SPECL
                    [`(dual_numbers_ring(quotient_ring (l:L ring)
                                         (ideal_pow l m (SUC n))))`;
      `\t:C->C. (ring_coset l (ideal_pow (l:L ring) m (SUC n)))
       (((yf:(C->C)->L^2^2) t)$1$2),ring_0
       (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
      `\t:C->C. ring_mul
       (dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))
       (ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC n))),ring_1
        (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))
       ((mc:((R->bool)->(L->bool))->(C->C)->(L->bool))
        f t,ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`;
      `nk:num`; `bk:num->C`; `nnk:num->num`; `uk:num->C`;
      `\i. (ak:num->L->bool) i,ring_0
       (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
      `nd1:num`; `b1:num->C`; `nn1:num->num`; `u1:num->C`;
      `\i. ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                       (ideal_pow l m (SUC n))))
       (ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC n))),ring_1
        (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))
       ((a1:num->L->bool) i,ring_0
        (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`]) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "kd0a" (fun th1 -> USE_THEN "ka0" (fun th2 ->
          SMT_TAC[th1; th2]));
        USE_THEN "kr0" ACCEPT_TAC;
        USE_THEN "dc1" (fun th1 -> USE_THEN "ka2" (fun th2 ->
          SMT_TAC[th1; th2]));
        USE_THEN "kr2" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `nd3:num` (X_CHOOSE_THEN `b3:num->C`
      (X_CHOOSE_THEN `nn3:num->num` (X_CHOOSE_THEN `u3:num->C`
      (X_CHOOSE_THEN `a3:num->(L->bool)#(L->bool)`
       (CONJUNCTS_THEN2 (LABEL_TAC "dc3")
        (CONJUNCTS_THEN2 (LABEL_TAC "dr3") (LABEL_TAC "ds3")))))))) THEN
    (* Kummer data of the corner cn with valuation sum (0, lam f) *)
    SUBGOAL_THEN `ring_sum
                  (dual_numbers_ring(quotient_ring (l:L ring)
                                     (ideal_pow l m (SUC n)))) (1..nd3)
                  (\i. ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                                   (ideal_pow l m (SUC n))))
                   (ring_of_num (dual_numbers_ring(quotient_ring (l:L ring)
                                                   (ideal_pow l m (SUC n))))
                    (nn3 i)) (a3 i)) =
                  (ring_0 (quotient_ring (l:L ring) (ideal_pow l m (SUC n))),
                   (lam:((R->bool)->(L->bool))->(L->bool)) f)`
    (LABEL_TAC "s3") THENL
     [USE_THEN "ds3" SUBST1_TAC THEN USE_THEN "ks0" SUBST1_TAC THEN
      USE_THEN "kd0c" SUBST1_TAC THEN USE_THEN "ks2" SUBST1_TAC THEN
      USE_THEN "ks1" SUBST1_TAC THEN USE_THEN "e1" SUBST1_TAC THEN
      MATCH_MP_TAC DUAL_NUMBERS_SPLIT_PAIR THEN REWRITE_TAC[RING_0] THEN
      USE_THEN "lfE" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(!t kx. t IN group_carrier
                   (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ (gv:C->real) y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1) /\
        (!i. 1 <= i /\ i <= nd3
             ==> t(b3 i) = ring_mul c (ring_pow c zeta (kx i)) (b3 i))
        ==> (cn:(C->C)->(L->bool)#(L->bool)) t = ring_sum
          (dual_numbers_ring(quotient_ring (l:L ring)
                             (ideal_pow l m (SUC n)))) (1..nd3)
                     (\i. ring_mul (dual_numbers_ring(quotient_ring (l:L ring)
                                                      (ideal_pow l m (SUC n))))
                      (ring_of_num (dual_numbers_ring(quotient_ring (l:L ring)
                                                      (ideal_pow l m (SUC n))))
                       (kx i)) (a3 i)))`
    (LABEL_TAC "r3") THENL
     [MAP_EVERY X_GEN_TAC [`t:C->C`; `kx:num->num`] THEN STRIP_TAC THEN
      USE_THEN "pfs" (MP_TAC o SPEC `t:C->C`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
      USE_THEN "pfcc" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(t:C->C) IN group_carrier
                 (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))`)]) THEN
      REWRITE_TAC[IN_DUAL_NUMBERS_RING_CARRIER] THEN STRIP_TAC THEN
      USE_THEN "dr3" (MP_TAC o SPECL [`t:C->C`; `kx:num->num`]) THEN
      ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]
        THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC DUAL_NUMBERS_SPLIT_PAIR THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    (* the dual numbers are finite, with p^N = 0 *)
    SUBGOAL_THEN `FINITE(ring_carrier
                         (dual_numbers_ring(quotient_ring (l:L ring)
                                            (ideal_pow l m (SUC n)))))`
      (LABEL_TAC "fB") THENL
     [REWRITE_TAC[DUAL_NUMBERS_RING] THEN MATCH_MP_TAC FINITE_CROSS THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_of_num
                  (dual_numbers_ring(quotient_ring (l:L ring)
                                     (ideal_pow l m (SUC n)))) (p EXP N) =
                  ring_0 (dual_numbers_ring(quotient_ring (l:L ring)
                                            (ideal_pow l m (SUC n))))`
      (LABEL_TAC "pB") THENL
     [REWRITE_TAC[DUAL_NUMBERS_RING_OF_NUM; DUAL_NUMBERS_RING] THEN
      USE_THEN "pNE" SUBST1_TAC THEN REFL_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s1. s1 IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
           ==> (chi1:(C->C)->(L->bool)#(L->bool)) s1 IN ring_carrier
             (dual_numbers_ring(quotient_ring (l:L ring)
                                (ideal_pow l m (SUC n)))) /\
               (chi2:(C->C)->(L->bool)#(L->bool)) s1 IN ring_carrier
                 (dual_numbers_ring(quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))) /\
               (cn:(C->C)->(L->bool)#(L->bool)) s1 IN ring_carrier
                 (dual_numbers_ring(quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))) /\
               ring_unit (dual_numbers_ring(quotient_ring (l:L ring)
                                            (ideal_pow l m (SUC n))))
                 (chi1 s1) /\ ring_unit
                 (dual_numbers_ring(quotient_ring (l:L ring)
                                    (ideal_pow l m (SUC n)))) (chi2 s1)`
    (LABEL_TAC "sfa") THENL
     [X_GEN_TAC `s1:C->C` THEN DISCH_TAC THEN
      USE_THEN "pfs" (MP_TAC o SPEC `s1:C->C`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    (* the corner identity over the dual numbers at sg *)
    GVAR_TAC(fun v -> MP_TAC(ISPECL
      [v "p"; v "c"; v "hp"; v "gv";
       `(dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`;
       v "N"; v "zeta"; v "chi1";
       v "chi2"; v "cn"; v "nd3"; v "b3"; v "nn3"; v "u3"; v "a3"; v "sg"]
      PADIC_CORNER_KUMMER_VALUATION)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "s3" SUBST1_TAC THEN
    MP_TAC(ISPECL [`(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                   `(chi2:(C->C)->(L->bool)#(L->bool)) sg`;
                   `(lam:((R->bool)->(L->bool))->(L->bool)) f`]
                     DUAL_NUMBERS_SQUARE_SUB_1_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "sfa" (MP_TAC o SPEC `sg:C->C`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
        USE_THEN "lfE" ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "pfsg" SUBST1_TAC THEN
    REWRITE_TAC[DUAL_NUMBERS_RING; PAIR_EQ] THEN
    DISCH_THEN(LABEL_TAC "st6") THEN
    CONJ_TAC THENL [USE_THEN "st6" ACCEPT_TAC; ALL_TAC] THEN
    (* lam f = 0: unit Kummer data, a flat module, f vanishes *)
    DISCH_THEN(LABEL_TAC "l0") THEN
    USE_THEN "kBf" (MP_TAC o SPECL
                    [`(dual_numbers_ring(quotient_ring (l:L ring)
                                         (ideal_pow l m (SUC n))))`;
      `cn:(C->C)->(L->bool)#(L->bool)`; `nd3:num`; `b3:num->C`;
      `nn3:num->num`; `u3:num->C`; `a3:num->(L->bool)#(L->bool)`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "dc3" (fun th -> SMT_TAC[th]);
        USE_THEN "r3" ACCEPT_TAC;
        USE_THEN "s3" SUBST1_TAC THEN USE_THEN "l0" SUBST1_TAC THEN
        REWRITE_TAC[DUAL_NUMBERS_RING]];
      DISCH_THEN(X_CHOOSE_THEN `xk:num->C`
        (CONJUNCTS_THEN2 (LABEL_TAC "xk1") (LABEL_TAC "xk2")))] THEN
    SUBGOAL_THEN `(!i. 1 <= i /\ i <= nd3
      ==> xk i IN ring_carrier c /\ u3 i IN ring_carrier c /\
          (gv:C->real)(u3 i) = &1 /\
          (!t. t IN group_carrier (galois_group(padic_integer_ring
            p,(c:C ring))
                 (hp o padic_integer_inclusion p)) /\
                   (!y. y IN ring_carrier c /\ gv y <= &1 ==>
                    gv(ring_sub c (t y) y) < &1)
               ==> t(u3 i) = u3 i) /\
          ring_pow c (xk i) (p EXP N) = u3 i /\
          a3 i IN ring_carrier
            (dual_numbers_ring(quotient_ring (l:L ring)
                               (ideal_pow l m (SUC n)))))`
    (LABEL_TAC "xd") THENL
     [USE_THEN "xk1" (fun th1 -> USE_THEN "dc3" (fun th2 ->
        SMT_TAC[th1; th2]));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!s1. s1 IN group_carrier (galois_group(padic_integer_ring p,(c:C ring))
                 (hp o padic_integer_inclusion p))
           ==> matrix_action
             (dual_numbers_ring(quotient_ring (l:L ring)
                                (ideal_pow l m (SUC n))))
             (\t. ring_matrix_map
              ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t))) s1 ee1 =
               SND (free_module
                    (dual_numbers_ring(quotient_ring (l:L ring)
                                       (ideal_pow l m (SUC n))))
                    {j:num | j < 2})
                 ((chi1:(C->C)->(L->bool)#(L->bool)) s1) ee1 /\
               matrix_action (dual_numbers_ring(quotient_ring (l:L ring)
                                                (ideal_pow l m (SUC n))))
                 (\t. ring_matrix_map
                  ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t))) s1 ee2 =
               group_mul (FST (free_module
                               (dual_numbers_ring(quotient_ring (l:L ring)
                                                  (ideal_pow l m (SUC n))))
                               {j:num | j < 2}))
                 (SND (free_module
                       (dual_numbers_ring(quotient_ring (l:L ring)
                                          (ideal_pow l m (SUC n))))
                       {j:num | j < 2})
                  ((cn:(C->C)->(L->bool)#(L->bool)) s1) ee1)
                 (SND (free_module
                       (dual_numbers_ring(quotient_ring (l:L ring)
                                          (ideal_pow l m (SUC n))))
                       {j:num | j < 2})
                  ((chi2:(C->C)->(L->bool)#(L->bool)) s1) ee2)`
    (LABEL_TAC "sact") THENL
     [X_GEN_TAC `s1:C->C` THEN DISCH_TAC THEN
      USE_THEN "pfs" (MP_TAC o SPEC `s1:C->C`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    USE_THEN "rhlk" (LABEL_TAC "rhlk2" o REWRITE_RULE[DIMINDEX_2]) THEN
    GVAR_TAC(fun v -> MP_TAC(ISPECL
      [v "p"; v "c"; v "hp"; v "gv";
       `(dual_numbers_ring(quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`;
       v "N"; v "zeta";
       `(\t. ring_matrix_map
         ((pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f)
                  ((rho:H->R^2^2)
                   ((dres:(C->C)->H) t)))`;
       v "ee1"; v "ee2"; v "chi1"; v "chi2"; v "cn"; v "nd3"; v "xk";
       v "u3"; v "a3"] FLAT_GALOIS_MODULE_PADIC_UNIT_KUMMER)) THEN
    ANTS_TAC THENL [REWRITE_TAC[DIMINDEX_2] THEN ASM_REWRITE_TAC[];
                    DISCH_THEN(LABEL_TAC "flat")] THEN
    (* the point kills the kernel of th, and f vanishes on the classes *)
    GVAR_TAC(fun v -> MP_TAC(ISPECL
      [v "l"; v "m"; v "rr"; v "h"; v "tq"; v "th"; v "x0"; v "rho"; v "p";
       v "c"; v "hp"; v "dres"; v "n";
       `(pt:((R->bool)->(L->bool))->R->(L->bool)#(L->bool)) f`;
       `f:(R->bool)->(L->bool)`]
      COTANGENT_FUNCTION_VANISHES_FLAT_REP)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN

  (* the conclusion *)
  SUBGOAL_THEN `!f. f IN group_carrier(FST (hom_module l
          (cotangent_module l
             ((rr:R ring),
              (h:L->R))
             ((x0:T->L) o th),
           quotient_module (ring_module l) (ideal_pow l m (SUC n))))) ==>
             (lam:((R->bool)->(L->bool))->(L->bool))
             f IN ring_carrier
             (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`
  (LABEL_TAC "lamE") THENL
   [X_GEN_TAC `(f:(R->bool)->(L->bool))` THEN
    DISCH_TAC THEN
    USE_THEN "lamf" (MP_TAC o SPEC
                     `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
    `(lam:((R->bool)->(L->bool))->(L->bool))` THEN
  MP_TAC(ISPECL [`l:L ring`; `ideal_pow (l:L ring) m (SUC n)`]
    QUOTIENT_RING_MODULE_OPERATIONS) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "qcar")
    (CONJUNCTS_THEN2 (LABEL_TAC "qid") (CONJUNCTS_THEN2 (LABEL_TAC "qadd")
    (LABEL_TAC "qsc"))))) THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; SUBSET;
              FORALL_IN_IMAGE] THEN
  USE_THEN "qcar" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "qid" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "lamE" ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
      [`(f:(R->bool)->(L->bool))`;
       `(f':(R->bool)->(L->bool))`] THEN STRIP_TAC THEN
    USE_THEN "lamadd"
      (MP_TAC o SPECL [`(f:(R->bool)->(L->bool))`;
                       `(f':(R->bool)->(L->bool))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "qadd" MATCH_MP_TAC THEN
    CONJ_TAC THEN USE_THEN "lamE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC
      [`a:L`; `(f:(R->bool)->(L->bool))`] THEN
    STRIP_TAC THEN
    USE_THEN "lamsc"
      (MP_TAC o SPECL [`a:L`;
                       `(f:(R->bool)->(L->bool))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "qsc" MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "lamE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    X_GEN_TAC `(f:(R->bool)->(L->bool))` THEN
    DISCH_TAC THEN
    USE_THEN "qsc" (MP_TAC o SPECL
      [`ring_sub (l:L ring) (ring_pow l alpha 2) (ring_1 l)`;
       `(lam:((R->bool)->(L->bool))->(L->bool))
        f`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUB THEN REWRITE_TAC[RING_1] THEN
        MATCH_MP_TAC RING_POW THEN FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "lamE" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN
     `(ring_coset l (ideal_pow (l:L ring) m (SUC n)))
      (ring_sub l (ring_pow l alpha 2) (ring_1 l)) =
      ring_sub (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
        (ring_pow (quotient_ring (l:L ring) (ideal_pow l m (SUC n)))
         ((ring_coset l (ideal_pow (l:L ring) m (SUC n))) alpha) 2)
        (ring_1 (quotient_ring (l:L ring) (ideal_pow l m (SUC n))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`l:L ring`;
                     `(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                     `(ring_coset l (ideal_pow (l:L ring) m (SUC n)))`]
             RING_HOMOMORPHISM_SUB) THEN
      MP_TAC(ISPECL [`l:L ring`;
                     `(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                     `(ring_coset l (ideal_pow (l:L ring) m (SUC n)))`]
             RING_HOMOMORPHISM_POW) THEN
      MP_TAC(ISPECL [`l:L ring`;
                     `(quotient_ring (l:L ring) (ideal_pow l m (SUC n)))`;
                     `(ring_coset l (ideal_pow (l:L ring) m (SUC n)))`]
             RING_HOMOMORPHISM_1) THEN
      ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_POW; RING_1; ASSUME `(alpha:L) IN ring_carrier l`];
      ALL_TAC] THEN
    USE_THEN "l67" (MP_TAC o SPEC
                    `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
    X_GEN_TAC `(f:(R->bool)->(L->bool))` THEN
    STRIP_TAC THEN
    X_GEN_TAC `z:R->bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:R`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    USE_THEN "l67" (MP_TAC o SPEC
                    `(f:(R->bool)->(L->bool))`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The bound: the invariant at every level and the count of functionals      *)
(* killed by alpha^2 - 1 (LENGTH_COTANGENT_LE_ADD_OF_KILLED_FUNCTIONALS).    *)
(* ------------------------------------------------------------------------- *)

let LENGTH_COTANGENT_LE_ADD_ORDINARY_LINE_REP = prove
 (`!(G:H group) (k:K ring) (l:L ring) (pl:L->K) m (rr:R ring) (h:L->R)
   (t:T ring) (ht:L->T) (th:R->T) (x0:T->L) (rho:H->R^2^2) p (c:C ring)
   hp gv (dres:(C->C)->H) (P0:L^2^2) alpha (sg:C->C).
        residue_map (l,k) pl /\ FINITE(ring_carrier k) /\
        PID l /\ local_ring l /\ ~field l /\ maximal_ideal l m /\
        noetherian_ring rr /\ ring_homomorphism(l,rr) h /\
        ring_homomorphism(l,t) ht /\ ring_homomorphism(rr,t) th /\
        IMAGE th (ring_carrier rr) = ring_carrier t /\
        (!x. x IN ring_carrier l ==> th(h x) = ht x) /\
        ring_homomorphism(t,l) x0 /\
        (!x. x IN ring_carrier l ==> x0(ht x) = x) /\
        group_homomorphism (G,general_linear_group rr) rho /\
        (!n ps s e a.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p)) /\
            (!z. z IN ring_carrier c /\ ring_pow c z (p EXP e) = ring_1 c
                 ==> s z = ring_pow c z a)
            ==> ring_sub (dual_numbers_ring (quotient_ring l (ideal_pow l m
              (SUC n))))
                  (ring_matrix_det (dual_numbers_ring (quotient_ring l
                    (ideal_pow l m (SUC n))))
                     (ring_matrix_map ps (rho(dres s))))
                  (ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) a) IN
                ideal_generated (dual_numbers_ring (quotient_ring l (ideal_pow
                  l m (SUC n))))
                  {ring_of_num (dual_numbers_ring (quotient_ring l (ideal_pow l
                    m (SUC n)))) (p EXP e)}) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n))))
            ==> ?u. u IN group_carrier(FST(free_module (dual_numbers_ring
              (quotient_ring l (ideal_pow l m (SUC n)))) {i:num | i < 2})) /\
                    (ring_unit (dual_numbers_ring (quotient_ring l (ideal_pow l
                      m (SUC n)))) (u 0) \/
                     ring_unit (dual_numbers_ring (quotient_ring l (ideal_pow l
                       m (SUC n)))) (u 1)) /\
                    (!s. s IN group_carrier(galois_group(padic_integer_ring
                      p,c) (hp o padic_integer_inclusion p))
                         ==> ?z. z IN ring_carrier (dual_numbers_ring
                           (quotient_ring l (ideal_pow l m (SUC n)))) /\
                                 matrix_action (dual_numbers_ring
                                   (quotient_ring l (ideal_pow l m (SUC n))))
                                   (\gg. ring_matrix_map ps (rho gg)) (dres s)
                                     u =
                                 SND(free_module (dual_numbers_ring
                                   (quotient_ring l (ideal_pow l m (SUC n))))
                                   {i:num | i < 2}) z u) /\
                    (!s v. s IN group_carrier(galois_group(padic_integer_ring
                      p,c) (hp o padic_integer_inclusion p)) /\
                           (!y. y IN ring_carrier c /\ gv y <= &1
                                ==> gv(ring_sub c (s y) y) < &1) /\
                           v IN group_carrier(FST(free_module
                             (dual_numbers_ring (quotient_ring l (ideal_pow l m
                             (SUC n)))) {i:num | i < 2}))
                           ==> ?z. z IN ring_carrier (dual_numbers_ring
                             (quotient_ring l (ideal_pow l m (SUC n)))) /\
                                   matrix_action (dual_numbers_ring
                                     (quotient_ring l (ideal_pow l m (SUC n))))
                                     (\gg. ring_matrix_map ps (rho gg)) (dres
                                       s) v =
                                   group_mul (FST(free_module
                                     (dual_numbers_ring (quotient_ring l
                                     (ideal_pow l m (SUC n)))) {i:num | i <
                                     2})) v
                                     (SND(free_module (dual_numbers_ring
                                       (quotient_ring l (ideal_pow l m (SUC
                                       n)))) {i:num | i < 2}) z u))) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n)))) /\
            flat_galois_module (padic_integer_ring p,c)
              (hp o padic_integer_inclusion p)
              (FST(free_module (dual_numbers_ring (quotient_ring l (ideal_pow l
                m (SUC n)))) {j | j < dimindex(:2)}))
              (matrix_action (dual_numbers_ring (quotient_ring l (ideal_pow l m
                (SUC n))))
                 (\s. ring_matrix_map ps (rho(dres s))))
            ==> !y. y IN ring_carrier rr /\ th y = ring_0 t
                    ==> ps y = ring_0 (dual_numbers_ring (quotient_ring l
                      (ideal_pow l m (SUC n))))) /\
        (!n ps.
            ring_homomorphism (rr,(dual_numbers_ring (quotient_ring l
              (ideal_pow l m (SUC n))))) ps /\
            (!y. y IN ring_carrier rr
                 ==> FST(ps y) = ring_coset l (ideal_pow l m (SUC n)) (x0(th
                   y))) /\
            (!x. x IN ring_carrier l ==> SND(ps(h x)) = ring_0 (quotient_ring l
              (ideal_pow l m (SUC n))))
            ==> open_in (krull_topology(padic_integer_ring p,c) (hp o
              padic_integer_inclusion p))
                  (lift_kernel (galois_group(padic_integer_ring p,c) (hp o
                    padic_integer_inclusion p))
                     (dimindex(:2)) (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                     (\s. matrix_action (dual_numbers_ring (quotient_ring l
                       (ideal_pow l m (SUC n))))
                            (\gg. ring_matrix_map ps (rho gg)) (dres s)))) /\
        prime p /\ ~(p = 2) /\ ring_of_num l p IN m /\
        algebraically_closed_field c /\
        algebraic_extension(padic_number_field p,c) hp /\
        nonarchimedean_absolute_value c gv /\
        (!x. x IN ring_carrier c
             ==> (gv x <= &1 <=>
                  integral_element (padic_integer_ring p,c)
                   (hp o padic_integer_inclusion p) x)) /\
        group_homomorphism(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p),G) dres /\
        ring_matrix l P0 /\ ring_unit l (ring_matrix_det l P0) /\
        (!s. s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p))
             ==> ring_matrix_vector_mul l
                   (ring_matrix_map (x0 o th) (rho(dres s))) (lambda i. P0$i$1)
                     IN
                 ring_vector_line l (lambda i. P0$i$1)) /\
        (!s x. s IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p)) /\
               (!y. y IN ring_carrier c /\ gv y <= &1
                    ==> gv(ring_sub c (s y) y) < &1) /\
               ring_vector l x
               ==> ((lambda i. ring_sub l
                       (ring_matrix_vector_mul l
                          (ring_matrix_map (x0 o th) (rho(dres s))) x$i)
                       (x$i)):L^2) IN
                   ring_vector_line l (lambda i. P0$i$1)) /\
        sg IN group_carrier(galois_group(padic_integer_ring p,c) (hp o
          padic_integer_inclusion p)) /\
        alpha IN ring_carrier l /\
        (!x. ring_vector l x
             ==> ((lambda i. ring_sub l
                     (ring_matrix_vector_mul l
                        (ring_matrix_map (x0 o th) (rho(dres sg))) x$i)
                     (ring_mul l alpha (x$i))):L^2) IN
                 ring_vector_line l (lambda i. P0$i$1)) /\
        ~(ring_sub l (ring_pow l alpha 2) (ring_1 l) = ring_0 l) /\
        finite_length_module l (cotangent_module l (t,ht) x0)
        ==> finite_length_module l (cotangent_module l (rr,h) (x0 o th)) /\
            module_length l (cotangent_module l (rr,h) (x0 o th)) <=
            module_length l (cotangent_module l (t,ht) x0) +
            module_length l
              (quotient_module (ring_module l) (ideal_generated l {ring_sub l
                (ring_pow l alpha 2) (ring_1 l)}))`,
  let GVAR_TAC (f:(string->term)->tactic) : tactic =
    fun (asl,w as gl) ->
      let fv = itlist (union o frees o concl o snd) asl (frees w) in
      f (fun nm -> find (fun t -> fst(dest_var t) = nm) fv) gl in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC LENGTH_COTANGENT_LE_ADD_OF_KILLED_FUNCTIONALS THEN
  EXISTS_TAC `m:L->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUB; RING_POW; RING_1]; ALL_TAC] THEN
  X_GEN_TAC `n1:num` THEN
  GVAR_TAC(fun v -> MATCH_MP_TAC(SPECL
   (map v ["G"; "k"; "l"; "pl"; "m"; "rr"; "h"; "t"; "ht"; "th"; "x0";
           "rho"; "p"; "c"; "hp"; "gv"; "dres"; "P0"; "alpha"; "sg"] @
    [`n1:num`]) ORDINARY_LINE_LOCAL_INVARIANT_REP)) THEN
  ASM_REWRITE_TAC[]);;


the_interface := rungbound_ordline_saved_interface;;
type_invention_error := rungbound_ordline_saved_tie;;
