(* ========================================================================= *)
(* Strict ordinary I: strict ordinariness of a 2 x 2 representation over a   *)
(* local ring from that of its base changes along jointly injective          *)
(* homomorphisms to local Noetherian rings, when the determinant is          *)
(* cyclotomic, in galois_rep_strict_ordinary_at. Generic; the file needs     *)
(* FLT/ordinarypoints.ml, FLT/cyclochar.ml and                               *)
(* Algebra/completion.ml.                                                    *)
(*                                                                           *)
(*   RING_MATRIX_DET_2_EIGEN_QUOTIENT: if m fixes the line of the first      *)
(*   column of P (unit determinant) with scalar x and acts on the quotient   *)
(*   by z, then det m = x z.                                                 *)
(*                                                                           *)
(*   STRICT_ORDINARY_QUOTIENT_SQUARE_EQ_1: at a local Noetherian ring with   *)
(*   p in a proper ideal j and cyclotomic determinant, the quotient scalar   *)
(*   z of a strict ordinary line has z^2 = 1.                                *)
(*                                                                           *)
(*   GALOIS_REP_STRICT_ORDINARY_AT_JOINTLY_INJECTIVE and                     *)
(*   GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC: strict ordinary from   *)
(*   the points.                                                             *)
(* ========================================================================= *)

needs "FLT/ordinarypoints.ml";;
needs "FLT/cyclochar.ml";;
needs "Algebra/completion.ml";;

(* ------------------------------------------------------------------------- *)
(* The quotient scalar at a point. RING_MATRIX_DET_2_EIGEN_QUOTIENT: with    *)
(* P11, P21 the first column of P, D = det m - x z satisfies                 *)
(* P11 D = P21 D = 0 by the polynomial forms of the line conditions          *)
(* (RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR), so D det P = 0.                   *)
(* STRICT_ORDINARY_QUOTIENT_SQUARE_EQ_1: for g acting on the p^n-th roots of *)
(* unity by y |-> y^c (CYCLOTOMIC_CHARACTER gives such c for every n from    *)
(* roots of unity of order p^n), x z - c and x - c z lie in (p^n), so        *)
(* c (1 - z^2) does; c is a unit, since x z = det m is one and x z - c lies  *)
(* in j, inside the Jacobson radical; so 1 - z^2 lies in every (p^n), inside *)
(* j^n, and is 0 by Krull's intersection theorem                             *)
(* (KRULL_INTERSECTION_RING_LOCAL).                                          *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_DET_2_EIGEN_QUOTIENT = prove
 (`!(r:A ring) (P:A^2^2) (m:A^2^2) x z.
        ring_matrix r P /\ ring_unit r (ring_matrix_det r P) /\
        ring_matrix r m /\ x IN ring_carrier r /\ z IN ring_carrier r /\
        ring_matrix_vector_mul r m (lambda i. P$i$1) =
        (lambda i. ring_mul r x (P$i$1)) /\
        (!w:A^2. ring_vector r w
                 ==> ((lambda i. ring_sub r (ring_matrix_vector_mul r m w$i)
                                            (ring_mul r z (w$i))):A^2) IN
                     ring_vector_line r (lambda i. P$i$1))
        ==> ring_matrix_det r m = ring_mul r x z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:A^2^2)$1$1 IN ring_carrier r /\ P$1$2 IN ring_carrier r /\
    P$2$1 IN ring_carrier r /\ P$2$2 IN ring_carrier r /\
    (m:A^2^2)$1$1 IN ring_carrier r /\ m$1$2 IN ring_carrier r /\
    m$2$1 IN ring_carrier r /\ m$2$2 IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2; FORALL_1_2_2]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_matrix_vector_mul r (m:A^2^2) (lambda i. (P:A^2^2)$i$1) =
    (lambda i. ring_mul r (x:A) (P$i$1))` THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH;
           RING_MATRIX_VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[RING_SUM_1_2; RING_MUL; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `ring_unit r (ring_matrix_det r (P:A^2^2))` THEN
  ASM_SIMP_TAC[ring_matrix_det; DIMINDEX_2; RING_DET_NUMSEG_2] THEN
  REWRITE_TAC[ring_unit] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC o CONJUNCT2) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  RING_TAC);;

let STRICT_ORDINARY_QUOTIENT_SQUARE_EQ_1 = prove
 (`!(l:B ring) (a:R ring) j p (m:R^2^2) (P:R^2^2) (g:B->B) x z.
        local_ring a /\ noetherian_ring a /\ proper_ideal a j /\
        ring_of_num a p IN j /\ prime p /\ integral_domain l /\
        (!n. ?y. y IN ring_carrier l /\ ring_order l y = p EXP n) /\
        ring_automorphism l g /\
        ring_matrix a m /\ ring_unit a (ring_matrix_det a m) /\
        ring_matrix a P /\ ring_unit a (ring_matrix_det a P) /\
        x IN ring_carrier a /\ z IN ring_carrier a /\
        ring_matrix_vector_mul a m (lambda i. P$i$1) =
        (lambda i. ring_mul a x (P$i$1)) /\
        (!w:R^2. ring_vector a w
                 ==> ((lambda i. ring_sub a (ring_matrix_vector_mul a m w$i)
                                            (ring_mul a z (w$i))):R^2) IN
                     ring_vector_line a (lambda i. P$i$1)) /\
        (!n c. (!y. y IN ring_carrier l /\ ring_pow l y (p EXP n) = ring_1 l
                    ==> g y = ring_pow l y c)
               ==> ring_sub a x (ring_mul a (ring_of_num a c) z) IN
                   ideal_generated a {ring_of_num a (p EXP n)} /\
                   ring_sub a (ring_matrix_det a m) (ring_of_num a c) IN
                   ideal_generated a {ring_of_num a (p EXP n)})
        ==> ring_mul a z z = ring_1 a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:R ring`; `P:R^2^2`; `m:R^2^2`; `x:R`; `z:R`]
    RING_MATRIX_DET_2_EIGEN_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SUBST_ALL_TAC th) THEN
  SUBGOAL_THEN `ring_ideal (a:R ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[proper_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `j SUBSET jacobson_radical (a:R ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[JACOBSON_RADICAL_LOCAL_RING; PROPER_IDEAL_SUBSET_NONUNITS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ~(n = 0)
        ==> ring_sub a (ring_1 a) (ring_mul a z z) IN
            ideal_generated (a:R ring) {ring_of_num a (p EXP n)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC o SPEC `n:num` o
      check (fun th -> is_forall(concl th) &&
                       is_exists(snd(dest_forall(concl th))))) THEN
    MP_TAC(ISPECL [`l:B ring`; `p EXP n`; `y:B`; `g:B->B`]
      CYCLOTOMIC_CHARACTER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[EXP_EQ_0] THEN ASM_SMT_TAC[PRIME_0];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    SPEC_TAC(`num_of_int(cyclotomic_character l (p EXP n) (g:B->B))`,
             `c:num`) THEN
    X_GEN_TAC `c:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `c:num`] o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ideal_generated")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_ideal (a:R ring) (ideal_generated a {ring_of_num a (p EXP n)})`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (a:R ring) {ring_of_num a (p EXP n)} SUBSET j`
    ASSUME_TAC THENL
     [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
      ASM_REWRITE_TAC[SING_SUBSET; RING_OF_NUM_EXP] THEN
      UNDISCH_TAC `~(n = 0)` THEN SPEC_TAC(`n:num`,`n:num`) THEN
      INDUCT_TAC THEN REWRITE_TAC[NOT_SUC; ring_pow] THEN
      MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN
      ASM_SIMP_TAC[RING_POW; RING_OF_NUM];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_unit (a:R ring) (ring_of_num a c)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub a (ring_mul a x z) (ring_of_num (a:R ring) c) IN
        jacobson_radical a`
      MP_TAC THENL
       [MATCH_MP_TAC(SET_RULE
         `!s t u x:R. x IN s /\ s SUBSET t /\ t SUBSET u ==> x IN u`) THEN
        MAP_EVERY EXISTS_TAC
         [`ideal_generated (a:R ring) {ring_of_num a (p EXP n)}`;
          `j:R->bool`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[IN_JACOBSON_RADICAL] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_inv a (ring_mul a x (z:R))` o
        CONJUNCT2) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC RING_INV THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_of_num a c =
        ring_mul a (ring_mul a x z)
          (ring_sub a (ring_1 a)
             (ring_mul a (ring_sub a (ring_mul a x z) (ring_of_num a c))
                (ring_inv a (ring_mul a x (z:R)))))`
      SUBST1_TAC THENL
       [MP_TAC(ISPECL [`a:R ring`; `ring_mul a x (z:R)`] RING_MUL_RINV) THEN
        ASM_SIMP_TAC[] THEN
        MP_TAC(ISPECL [`a:R ring`; `ring_mul a x (z:R)`] RING_INV) THEN
        ASM_SIMP_TAC[RING_MUL; RING_OF_NUM] THEN
        SPEC_TAC(`ring_inv a (ring_mul a x (z:R))`,`e:R`) THEN
        REPEAT STRIP_TAC THEN UNDISCH_TAC
         `ring_mul a (ring_mul a x z) (e:R) = ring_1 a` THEN
        RING_TAC;
        MATCH_MP_TAC RING_UNIT_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul a (ring_of_num a c) (ring_sub a (ring_1 a) (ring_mul a z z))
      IN ideal_generated (a:R ring) {ring_of_num a (p EXP n)}`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_mul a (ring_of_num a c) (ring_sub a (ring_1 a) (ring_mul a z z)) =
        ring_sub a (ring_mul a z (ring_sub a x
          (ring_mul a (ring_of_num a c) z)))
                   (ring_sub a (ring_mul a x z) (ring_of_num (a:R ring) c))`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[RING_OF_NUM] THEN RING_TAC;
        MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub a (ring_1 a) (ring_mul a z z) =
      ring_mul a (ring_inv a (ring_of_num a c))
        (ring_mul a (ring_of_num a c)
           (ring_sub a (ring_1 a) (ring_mul a z (z:R))))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`a:R ring`; `ring_of_num a c:R`] RING_MUL_LINV) THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`a:R ring`; `ring_of_num a c:R`] RING_INV) THEN
      ASM_SIMP_TAC[RING_OF_NUM] THEN
      SPEC_TAC(`ring_inv a (ring_of_num a c:R)`,`e:R`) THEN
      REPEAT STRIP_TAC THEN UNDISCH_TAC
       `ring_mul a (e:R) (ring_of_num a c) = ring_1 a` THEN
      ASM_SIMP_TAC[RING_OF_NUM] THEN RING_TAC;
      MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RING_INV; RING_OF_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub a (ring_1 a) (ring_mul a z z) IN
    INTERS {ideal_pow (a:R ring) j n | n IN (:num)}`
  MP_TAC THENL
   [REWRITE_TAC[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
     [ASM_SIMP_TAC[IDEAL_POW_0; RING_SUB; RING_MUL; RING_1]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `!s t x:R. x IN s /\ s SUBSET t ==> x IN t`) THEN
    EXISTS_TAC `ideal_generated (a:R ring) {ring_of_num a (p EXP n)}` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN
    REWRITE_TAC[RING_IDEAL_IDEAL_POW; SING_SUBSET; RING_OF_NUM_EXP] THEN
    MATCH_MP_TAC RING_POW_IN_IDEAL_POW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[KRULL_INTERSECTION_RING_LOCAL; IN_SING] THEN
  ASM_SIMP_TAC[RING_SUB_EQ_0; RING_1; RING_MUL] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

(* ------------------------------------------------------------------------- *)
(* Strict ordinary from the points (the strict form of                       *)
(* FLT/ordinarypoints.ml).                                                   *)
(* GALOIS_REP_STRICT_ORDINARY_AT_JOINTLY_INJECTIVE: let T be local with      *)
(* maximal ideal mT, chi i : T -> R i jointly injective with R i local       *)
(* Noetherian and J i proper, rT into GL_2(T) with cyclotomic determinant,   *)
(* and every place over p with an inertia element g not 1 mod mT. If every   *)
(* base change chi i(rT) is strictly ordinary at p, so is rT. P is built as  *)
(* in FLT/ordinarypoints.ml from a column of rT(g) - 1, which lies on each   *)
(* point's                                                                   *)
(* strict line. For s in the decomposition group, x and z come from the      *)
(* stability of P's line and                                                 *)
(* RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_EXISTS; at each point chi i(z) is    *)
(* the point's quotient scalar (RING_VECTOR_LINE_COLUMN_2_TRANSFER and       *)
(* _SUB_SCALAR_UNIQUE), whose square is 1; so z^2 = 1 by joint injectivity,  *)
(* and x - c z = z (det rT(s) - c) lies in (p^n).                            *)
(* GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC: the same with the        *)
(* inertia elements in Qbar form, as in FLT/ordinarypoints.ml.               *)
(* ------------------------------------------------------------------------- *)

let GALOIS_REP_STRICT_ORDINARY_AT_JOINTLY_INJECTIVE = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (R:num->X ring)
    (J:num->X->bool) (chi:num->E->X) n (rT:(B->B)->E^2^2) p.
        local_ring Tr /\ maximal_ideal Tr mT /\ prime p /\
        (!i. i < n ==> ring_homomorphism(Tr,R i) (chi i) /\
                       local_ring (R i) /\ noetherian_ring (R i) /\
                       proper_ideal (R i) (J i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        galois_rep_det_cyclotomic (k,l) h Tr mT rT p /\
        integral_domain l /\
        (!e. ?y. y IN ring_carrier l /\ ring_order l y = p EXP e) /\
        (!v m. valuation_lies_over l (v,m) p
               ==> ?g. g IN group_carrier
                          (inertia_group(k,l) h (subring_generated l v) m) /\
                       ~(ring_matrix_map (ring_coset Tr mT) (rT g) =
                         ring_matrix_1 (quotient_ring Tr mT))) /\
        (!i. i < n
             ==> galois_rep_strict_ordinary_at (k,l) h (R i) (J i)
                   (\g. ring_matrix_map (chi i) (rT g)) p)
        ==> galois_rep_strict_ordinary_at (k,l) h Tr mT rT p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!x. x IN ring_carrier Tr /\
        (!i. i < n ==> (chi:num->E->X) i x = ring_0 (R i))
        ==> x = ring_0 Tr` (LABEL_TAC "inj" o EQT_INTRO) THEN
  REWRITE_TAC[galois_rep_strict_ordinary_at] THEN CONJ_TAC THENL
   [UNDISCH_TAC
     `galois_rep_det_cyclotomic (k,l) (h:A->B) (Tr:E ring) mT
        (rT:(B->B)->E^2^2) p` THEN
    SIMP_TAC[galois_rep_det_cyclotomic];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:B->B` STRIP_ASSUME_TAC o
    C MATCH_MP (ASSUME `valuation_lies_over l (v:B->bool,m) p`)) THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier(galois_group(k,l) (h:A->B))
        ==> ring_matrix Tr ((rT:(B->B)->E^2^2) s)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
    EXISTS_TAC `galois_group(k:A ring,l:B ring) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!s. s IN group_carrier
              (inertia_group(k,l) (h:A->B) (subring_generated l v) m)
         ==> s IN group_carrier(galois_group(k,l) h)) /\
    (!s. s IN group_carrier
              (decomposition_group(k,l) (h:A->B)
                 (m INTER ring_carrier(ring_of_integers l)))
         ==> s IN group_carrier(galois_group(k,l) h))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[inertia_group; DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal Tr (mT:E->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:E. x IN ring_carrier Tr ==> (x IN mT <=> ~ring_unit Tr x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) g)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?j. (j = 1 \/ j = 2) /\
        (ring_unit Tr (ring_sub Tr ((rT:(B->B)->E^2^2) g$1$j)
                        (if j = 1 then ring_1 Tr else ring_0 Tr)) \/
         ring_unit Tr (ring_sub Tr (rT g$2$j)
                        (if j = 2 then ring_1 Tr else ring_0 Tr)))`
  MP_TAC THENL
   [MP_TAC(ASSUME `ring_matrix Tr ((rT:(B->B)->E^2^2) g)`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_neg(concl th) && is_eq(rand(concl th)))) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RAND_CONV)
     [RING_MAT2_EXPAND] THEN
    REWRITE_TAC[RING_MATRIX_MAP_MAT2; RING_MATRIX_1_MAT2; RING_MAT2_EQ] THEN
    ASM_SIMP_TAC[QUOTIENT_RING_0; QUOTIENT_RING_1; RING_COSET_EQ; RING_0;
      RING_1; RING_SUB; RING_COSET_EQ_IDEAL] THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THENL
     [EXISTS_TAC `1`; EXISTS_TAC `2`; EXISTS_TAC `1`; EXISTS_TAC `2`] THEN
    ASM_SIMP_TAC[ARITH; RING_SUB_RZERO];
    DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC))] THEN
  ABBREV_TAC
   `x = (lambda k. ring_sub Tr ((rT:(B->B)->E^2^2) g$k$j)
                    (if j = k then ring_1 Tr else ring_0 Tr)):E^2` THEN
  SUBGOAL_THEN
   `(x:E^2)$1 = ring_sub Tr ((rT:(B->B)->E^2^2) g$1$j)
                  (if j = 1 then ring_1 Tr else ring_0 Tr) /\
    x$2 = ring_sub Tr (rT g$2$j) (if j = 2 then ring_1 Tr else ring_0 Tr)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:E^2)$1 IN ring_carrier Tr /\ x$2 IN ring_carrier Tr`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `ring_matrix Tr ((rT:(B->B)->E^2^2) g)`) THEN
    REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (fun th ->
        is_disj(concl th) && is_eq(lhand(concl th)))) THEN
    ASM_SIMP_TAC[ARITH; RING_SUB; RING_0; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `x:E^2`] RING_VECTOR_2_UNIMODULAR_COLUMN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:E^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(P:E^2^2)$1$1 = (x:E^2)$1 /\ P$2$1 = x$2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `((lambda i. (P:E^2^2)$i$1):E^2) = x` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_1_2] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `(lambda i. (P:E^2^2)$i$1):E^2`)) THEN
  SUBGOAL_THEN
   `!i. i < n ==> ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < n
        ==> galois_rep_ordinary_at (k,l) (h:A->B) ((R:num->X ring) i)
              (\g. ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) g))
              p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC GALOIS_REP_STRICT_ORDINARY_AT_IMP_ORDINARY_AT THEN
    EXISTS_TAC `(J:num->X->bool) i` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= j /\ j <= 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN group_carrier
          (decomposition_group(k,l) (h:A->B)
             (m INTER ring_carrier(ring_of_integers l)))
        ==> ring_matrix_vector_mul Tr ((rT:(B->B)->E^2^2) s)
              (lambda i. (P:E^2^2)$i$1) IN
            ring_vector_line Tr (lambda i. P$i$1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) s)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`; `chi:num->E->X`; `n:num`;
         `P:E^2^2`; `(rT:(B->B)->E^2^2) s`; `ring_1 Tr:E`]
      RING_VECTOR_LINE_COLUMN_2_POINTS) THEN
    ASM_REWRITE_TAC[RING_1] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(MATCH_MP (ASSUME
         `!i. i < n ==> ring_homomorphism(Tr,(R:num->X ring) i)
                                          ((chi:num->E->X) i)`)
      (ASSUME `i:num < n`)) THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "galois_rep_ordinary_at")) (concl th))) THEN
    REWRITE_TAC[galois_rep_ordinary_at] THEN
    DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:X^2^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
         `(rT:(B->B)->E^2^2) g`; `Q:X^2^2`; `j:num`]
      RING_MATRIX_SUB_1_COLUMN_IN_LINE_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL
       [`(R:num->X ring) i`; `Q:X^2^2`;
         `ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)`;
         `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
         `ring_1 ((R:num->X ring) i)`; `c:X`]
      RING_VECTOR_LINE_COLUMN_2_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[RING_1] THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP;
        RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
      ASM_MESON_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP];
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s y. s IN group_carrier
            (inertia_group(k,l) (h:A->B) (subring_generated l v) m) /\
          ring_vector Tr y
          ==> ((lambda i. ring_sub Tr
                 (ring_matrix_vector_mul Tr ((rT:(B->B)->E^2^2) s) y$i)
                 (y$i)):E^2) IN
              ring_vector_line Tr (lambda i. (P:E^2^2)$i$1)`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:B->B`; `y:E^2`] THEN STRIP_TAC THEN
   SUBGOAL_THEN `ring_matrix Tr ((rT:(B->B)->E^2^2) s)` ASSUME_TAC THENL
    [ASM_MESON_TAC[]; ALL_TAC] THEN
   MP_TAC(ISPECL [`Tr:E ring`; `R:num->X ring`; `chi:num->E->X`; `n:num`;
        `P:E^2^2`; `(rT:(B->B)->E^2^2) s`; `ring_1 Tr:E`]
     RING_VECTOR_LINE_COLUMN_2_POINTS) THEN
   ASM_REWRITE_TAC[RING_1] THEN
   DISCH_THEN(MP_TAC o CONJUNCT2) THEN ANTS_TAC THENL
    [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
     MP_TAC(MATCH_MP (ASSUME
          `!i. i < n ==> ring_homomorphism(Tr,(R:num->X ring) i)
                                           ((chi:num->E->X) i)`)
       (ASSUME `i:num < n`)) THEN
     DISCH_TAC THEN
     ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
          `ring_homomorphism(Tr,(R:num->X ring) i) ((chi:num->E->X) i)`)] THEN
     FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o check (fun th ->
         is_forall(concl th) &&
         can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "galois_rep_ordinary_at")) (concl th))) THEN
     REWRITE_TAC[galois_rep_ordinary_at] THEN
     DISCH_THEN(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`]) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `Q:X^2^2` STRIP_ASSUME_TAC) THEN
     MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
          `(rT:(B->B)->E^2^2) g`; `Q:X^2^2`; `j:num`]
       RING_MATRIX_SUB_1_COLUMN_IN_LINE_2) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN
       GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
       ASM_REWRITE_TAC[];
       DISCH_THEN(X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC)] THEN
     MP_TAC(ISPECL
        [`(R:num->X ring) i`; `Q:X^2^2`;
          `ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)`;
          `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
          `ring_1 ((R:num->X ring) i)`; `c:X`]
       RING_VECTOR_LINE_COLUMN_2_TRANSFER) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[RING_1] THEN
       ASM_SIMP_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP;
         RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH] THEN
       ASM_MESON_TAC[RING_MATRIX_MAP_UNIT_DET; RING_MATRIX_MAP];
       DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
       X_GEN_TAC `z:X^2` THEN DISCH_TAC THEN
       ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1]];
     DISCH_THEN(MP_TAC o SPEC `y:E^2`) THEN
     ASM_SIMP_TAC[RING_VECTOR_LAMBDA_SUB_MUL_1]];
    ALL_TAC] THEN
  EXISTS_TAC `P:E^2^2` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `s:B->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(s:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_matrix Tr ((rT:(B->B)->E^2^2) s) /\
    ring_unit Tr (ring_matrix_det Tr (rT s))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(rT:(B->B)->E^2^2) s IN group_carrier(general_linear_group Tr)`
    MP_TAC THENL
     [UNDISCH_TAC
       `group_homomorphism(galois_group(k:A ring,l:B ring) (h:A->B),
                           general_linear_group (Tr:E ring))
                          (rT:(B->B)->E^2^2)` THEN
      REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Tr:E ring`; `P:E^2^2`; `(rT:(B->B)->E^2^2) s`]
    RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_EXISTS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `zq:E` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?x0. x0 IN ring_carrier Tr /\
         ring_matrix_vector_mul Tr ((rT:(B->B)->E^2^2) s)
           (lambda i. (P:E^2^2)$i$1) =
         (lambda i. ring_mul Tr x0 (P$i$1))`
  (X_CHOOSE_THEN `x0:E` STRIP_ASSUME_TAC) THENL
   [FIRST_ASSUM(MP_TAC o SPEC `s:B->B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "decomposition_group")) (concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "ring_vector_line")) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_vector_line; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[CART_EQ; LAMBDA_BETA];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`x0:E`; `zq:E`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ring_mul Tr zq zq = ring_1 (Tr:E ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Tr:E ring`; `ring_mul Tr zq zq:E`; `ring_1 Tr:E`]
      RING_SUB_EQ_0) THEN
    ASM_SIMP_TAC[RING_MUL; RING_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "inj" (MATCH_MP_TAC o EQT_ELIM) THEN
    ASM_SIMP_TAC[RING_SUB; RING_MUL; RING_1] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "noetherian_ring")) (concl th))) THEN
    FIRST_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i:num < n`) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "galois_rep_strict_ordinary_at"))
                 (concl th))) THEN
    REWRITE_TAC[galois_rep_strict_ordinary_at] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o SPECL [`v:B->bool`; `m:B->bool`])) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Q:X^2^2` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:B->B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ideal_generated")) (concl th) &&
        can (find_term ((=) `Q:X^2^2`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `xq:X` (X_CHOOSE_THEN `zp:X`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
         `(rT:(B->B)->E^2^2) g`; `Q:X^2^2`; `j:num`]
      RING_MATRIX_SUB_1_COLUMN_IN_LINE_2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `c:X` STRIP_ASSUME_TAC)] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
                   `P:E^2^2`] RING_MATRIX_MAP_UNIT_DET) THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
                   `(rT:(B->B)->E^2^2) s`] RING_MATRIX_MAP_UNIT_DET) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
       [`(R:num->X ring) i`; `Q:X^2^2`;
        `ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)`;
        `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
        `zp:X`; `c:X`]
      RING_VECTOR_LINE_COLUMN_2_TRANSFER) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      ASM_SIMP_TAC[RING_MATRIX_MAP_COMPONENT; DIMINDEX_2; ARITH];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`Tr:E ring`; `(R:num->X ring) i`; `(chi:num->E->X) i`;
                   `P:E^2^2`; `(rT:(B->B)->E^2^2) s`; `zq:E`]
      RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_MAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(chi:num->E->X) i zq IN ring_carrier ((R:num->X ring) i)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
      EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
       [`(R:num->X ring) i`; `ring_matrix_map ((chi:num->E->X) i) (P:E^2^2)`;
        `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
        `(chi:num->E->X) i zq`; `zp:X`]
      RING_VECTOR_LINE_COLUMN_2_SUB_SCALAR_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_automorphism (l:B ring) (s:B->B)` ASSUME_TAC THENL
     [MATCH_MP_TAC GALOIS_GROUP_RING_AUTOMORPHISM THEN
      MAP_EVERY EXISTS_TAC [`h:A->B`; `k:A ring`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n c. (!y. y IN ring_carrier l /\ ring_pow l y (p EXP n) = ring_1 l
                 ==> (s:B->B) y = ring_pow l y c)
            ==> ring_sub ((R:num->X ring) i)
                  (ring_matrix_det (R i)
                     (ring_matrix_map ((chi:num->E->X) i)
                        ((rT:(B->B)->E^2^2) s)))
                  (ring_of_num (R i) c) IN
                ideal_generated (R i) {ring_of_num (R i) (p EXP n)}`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
        [`k:A ring`; `l:B ring`; `h:A->B`; `Tr:E ring`; `mT:E->bool`;
         `(R:num->X ring) i`; `ring_carrier((R:num->X ring) i)`;
         `(chi:num->E->X) i`; `rT:(B->B)->E^2^2`; `p:num`]
        GALOIS_REP_DET_CYCLOTOMIC_BASE_CHANGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        X_GEN_TAC `t:E` THEN DISCH_TAC THEN
        MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN
        EXISTS_TAC `Tr:E ring` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`Tr:E ring`; `mT:E->bool`] RING_IDEAL_IMP_SUBSET) THEN
        ASM_SIMP_TAC[SUBSET; MAXIMAL_IMP_RING_IDEAL];
        REWRITE_TAC[galois_rep_det_cyclotomic] THEN
        DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN
          MATCH_MP_TAC(CONJUNCT2 th)) THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
       [`l:B ring`; `(R:num->X ring) i`; `(J:num->X->bool) i`; `p:num`;
        `ring_matrix_map ((chi:num->E->X) i) ((rT:(B->B)->E^2^2) s)`;
        `Q:X^2^2`; `s:B->B`; `xq:X`; `zp:X`]
      STRICT_ORDINARY_QUOTIENT_SQUARE_EQ_1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUB (ASSUME
                  `ring_homomorphism(Tr,(R:num->X ring) i)
                    ((chi:num->E->X) i)`);
                 MATCH_MP RING_HOMOMORPHISM_MUL (ASSUME
                  `ring_homomorphism(Tr,(R:num->X ring) i)
                    ((chi:num->E->X) i)`);
                 MATCH_MP RING_HOMOMORPHISM_1 (ASSUME
                  `ring_homomorphism(Tr,(R:num->X ring) i)
                    ((chi:num->E->X) i)`);
                 RING_MUL; RING_1; RING_SUB_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`ne:num`; `cq:num`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Tr:E ring`; `P:E^2^2`; `(rT:(B->B)->E^2^2) s`;
    `x0:E`; `zq:E`]
    RING_MATRIX_DET_2_EIGEN_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_sub Tr (ring_matrix_det Tr ((rT:(B->B)->E^2^2) s))
      (ring_of_num Tr cq) IN
    ideal_generated Tr {ring_of_num Tr (p EXP ne)}`
  MP_TAC THENL
   [UNDISCH_TAC
     `galois_rep_det_cyclotomic (k,l) (h:A->B) (Tr:E ring) mT
        (rT:(B->B)->E^2^2) p` THEN
    REWRITE_TAC[galois_rep_det_cyclotomic] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASSUME_TAC(ISPECL [`Tr:E ring`; `cq:num`] RING_OF_NUM) THEN
  SUBGOAL_THEN
   `ring_sub (Tr:E ring) x0 (ring_mul Tr (ring_of_num Tr cq) (zq:E)) =
    ring_mul Tr zq (ring_sub Tr (ring_mul Tr x0 zq) (ring_of_num Tr cq))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul Tr zq zq = ring_1 (Tr:E ring)` THEN
    UNDISCH_TAC `ring_of_num Tr cq IN ring_carrier (Tr:E ring)` THEN
    SPEC_TAC(`ring_of_num Tr cq:E`,`c0:E`) THEN
    UNDISCH_TAC `(x0:E) IN ring_carrier Tr` THEN
    UNDISCH_TAC `(zq:E) IN ring_carrier Tr` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC;
    MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]]);;

let GALOIS_REP_STRICT_ORDINARY_AT_POINTS_CYCLOTOMIC = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (Tr:E ring) mT (R:num->X ring)
    (J:num->X->bool) (chi:num->E->X) n (rT:(B->B)->E^2^2) p.
        local_ring Tr /\ maximal_ideal Tr mT /\ prime p /\
        (!d. ring_of_num Tr d IN mT <=> p divides d) /\
        (!i. i < n ==> ring_homomorphism(Tr,R i) (chi i) /\
                       local_ring (R i) /\ noetherian_ring (R i) /\
                       proper_ideal (R i) (J i)) /\
        (!x. x IN ring_carrier Tr /\ (!i. i < n ==> chi i x = ring_0 (R i))
             ==> x = ring_0 Tr) /\
        group_homomorphism(galois_group(k,l) h,general_linear_group Tr) rT /\
        galois_rep_det_cyclotomic (k,l) h Tr mT rT p /\
        integral_domain l /\
        (!e. ?y. y IN ring_carrier l /\ ring_order l y = p EXP e) /\
        (!v m. valuation_lies_over l (v,m) p
               ==> ?g a. g IN group_carrier
                            (inertia_group(k,l) h (subring_generated l v) m) /\
                         (!x. x IN ring_carrier l /\
                              ring_pow l x p = ring_1 l
                              ==> g x = ring_pow l x a) /\
                         ~((a == 1) (mod p))) /\
        (!i. i < n
             ==> galois_rep_strict_ordinary_at (k,l) h (R i) (J i)
                   (\g. ring_matrix_map (chi i) (rT g)) p)
        ==> galois_rep_strict_ordinary_at (k,l) h Tr mT rT p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `Tr:E ring`; `mT:E->bool`;
    `R:num->X ring`; `J:num->X->bool`; `chi:num->E->X`; `n:num`;
    `rT:(B->B)->E^2^2`; `p:num`]
   GALOIS_REP_STRICT_ORDINARY_AT_JOINTLY_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`v:B->bool`; `m:B->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`v:B->bool`; `m:B->bool`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "inertia_group")) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:B->B` THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `Tr:E ring`; `mT:E->bool`;
    `rT:(B->B)->E^2^2`; `p:num`; `g:B->B`; `a:num`]
   GALOIS_REP_DET_CYCLOTOMIC_INERTIA_RESIDUAL_NE_1) THEN
  ASM_SIMP_TAC[MAXIMAL_IMP_RING_IDEAL] THEN
  UNDISCH_TAC
   `(g:B->B) IN group_carrier
      (inertia_group(k:A ring,l:B ring) h (subring_generated l v) m)` THEN
  REWRITE_TAC[inertia_group] THEN
  SMT_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET]);;
