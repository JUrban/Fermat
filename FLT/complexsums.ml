(* ========================================================================= *)
(* Finite sums of complex numbers: additive functions on group sums,         *)
(* coordinates in an independent family of functions, and families of        *)
(* matrices indexed by a polynomial ring over the integers.                  *)
(*                                                                           *)
(*   GROUP_SUM_ZPOW_ADDITIVE_COMPLEX: an additive complex function on an     *)
(*     abelian group, on a finite sum of integer multiples (the complex form *)
(*     of GROUP_SUM_ZPOW_ADDITIVE_REAL).                                     *)
(*   VSUM_COMPLEX_COORDINATES_EIGENVECTOR: if a combination of independent   *)
(*     functions is mapped to a multiple of itself by an operator that acts  *)
(*     on the functions by a matrix, its coefficients are an eigenvector of  *)
(*     the matrix.                                                           *)
(*   COMPLEX_MATRICES_POLY_EIGENVECTOR: if matrices are assigned to the      *)
(*     integer polynomials compatibly with constants, sums and products, a   *)
(*     common eigenvector of the matrices of some variables is an            *)
(*     eigenvector of the matrix of every polynomial in these variables,     *)
(*     with the value of the polynomial at the eigenvalues as eigenvalue.    *)
(*                                                                           *)
(* Vectors and matrices are functions on the numbers below n; only the       *)
(* entries below n matter. Library material. No new definitions.             *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

let complexsums_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Library/grouptheory.ml";;
type_invention_error := false;;
needs "Multivariate/complex_ring.ml";;

let complexsums_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Let the functions fj j (j < n) be independent on a set s. If the          *)
(* combination with the coefficients v of the functions whose coordinates    *)
(* are the columns of a matrix A is c times the combination of the fj with   *)
(* the coefficients v, then v is an eigenvector of A with the eigenvalue c.  *)
(* ------------------------------------------------------------------------- *)

let VSUM_COMPLEX_COORDINATES_EIGENVECTOR = prove
 (`!(n:num) (s:complex->bool) (fj:num->complex->complex)
    (A:num->num->complex) (v:num->complex) (c:complex).
        (!w. (!z. z IN s ==> vsum {j | j < n} (\j. w j * fj j z) = Cx(&0))
             ==> !j. j < n ==> w j = Cx(&0)) /\
        (!z. z IN s
             ==> vsum {j | j < n}
                      (\j. v j * vsum {i | i < n} (\i. A i j * fj i z)) =
                 c * vsum {j | j < n} (\j. v j * fj j z))
        ==> !i. i < n ==> vsum {j | j < n} (\j. A i j * v j) = c * v i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ind") (LABEL_TAC "eq")) THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  USE_THEN "ind" (MP_TAC o SPEC
   `\i:num. vsum {j | j < n} (\j. (A:num->num->complex) i j * v j) -
            c * v i`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
  SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[COMPLEX_SUB_0; GSYM COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  REMOVE_THEN "eq" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL;
           FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Let Sm assign n by n complex matrices to the integer polynomials in the   *)
(* variables of u, compatibly with constants, sums and products. If v is an  *)
(* eigenvector of the matrices of the variables in a subset s, with the      *)
(* eigenvalues ev x, then for every polynomial t in the variables of s it is *)
(* an eigenvector of Sm t, with the value of t at the ev x as eigenvalue.    *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_MATRICES_POLY_EIGENVECTOR = prove
 (`!(n:num) (u:V->bool) (Sm:((V->num)->int)->num->num->complex)
    (s:V->bool) (ev:V->complex) (v:num->complex).
        s SUBSET u /\
        (!a i j. i < n /\ j < n
                 ==> Sm (poly_const integer_ring a) i j =
                     if i = j then Cx(real_of_int a) else Cx(&0)) /\
        (!t t' i j.
            t IN ring_carrier (poly_ring integer_ring u) /\
            t' IN ring_carrier (poly_ring integer_ring u) /\ i < n /\ j < n
            ==> Sm (ring_add (poly_ring integer_ring u) t t') i j =
                Sm t i j + Sm t' i j) /\
        (!t t' i j.
            t IN ring_carrier (poly_ring integer_ring u) /\
            t' IN ring_carrier (poly_ring integer_ring u) /\ i < n /\ j < n
            ==> Sm (ring_mul (poly_ring integer_ring u) t t') i j =
                vsum {a | a < n} (\a. Sm t i a * Sm t' a j)) /\
        (!x i. x IN s /\ i < n
               ==> vsum {j | j < n}
                        (\j. Sm (poly_var integer_ring x) i j * v j) =
                   ev x * v i)
        ==> !t. t IN ring_carrier (poly_ring integer_ring s)
                ==> !i. i < n
                        ==> vsum {j | j < n} (\j. Sm t i j * v j) =
                            poly_extend (integer_ring,complex_ring)
                              (ring_of_int complex_ring) ev t * v i`,
  let hom = prove
   (`!(s:V->bool) (ev:V->complex).
        ring_homomorphism (poly_ring integer_ring s,complex_ring)
         (poly_extend (integer_ring,complex_ring)
            (ring_of_int complex_ring) ev)`,
    REPEAT GEN_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                COMPLEX_RING_CLAUSES; IN_UNIV]) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "sc")
   (CONJUNCTS_THEN2 (LABEL_TAC "sa") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
     (LABEL_TAC "se"))))) THEN
  SUBGOAL_THEN
   `!p:(V->num)->int.
        p IN ring_carrier (poly_ring integer_ring s)
        ==> p IN ring_carrier (poly_ring integer_ring u)`
  (LABEL_TAC "mono") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC POLY_RING_MONO THEN
    EXISTS_TAC `s:V->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring integer_ring (s:V->bool)) =
    ring_add (poly_ring integer_ring (u:V->bool)) /\
    ring_mul (poly_ring integer_ring (s:V->bool)) =
    ring_mul (poly_ring integer_ring (u:V->bool))`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[POLY_RING]; ALL_TAC] THEN
  MATCH_MP_TAC POLY_RING_INDUCT_STRONG THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:int` THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SIMP_TAC[POLY_EXTEND_CONST; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
             INTEGER_RING; IN_UNIV] THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT] THEN
    TRANS_TAC EQ_TRANS
     `vsum {j | j < n}
           (\j. if j = i then Cx(real_of_int c) * (v:num->complex) i
                else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      USE_THEN "sc" (fun th -> ASM_SIMP_TAC[th]) THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EQ_SYM_EQ] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM]];
    X_GEN_TAC `x:V` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN
    DISCH_TAC THEN
    SIMP_TAC[POLY_EXTEND_VAR; RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
             COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    USE_THEN "se" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:(V->num)->int`; `y:(V->num)->int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "px") (LABEL_TAC "py")))) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`x:(V->num)->int`; `y:(V->num)->int`]
     (MATCH_MP RING_HOMOMORPHISM_ADD (ISPECL [`s:V->bool`; `ev:V->complex`]
        hom))) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB] THEN
    REMOVE_THEN "px" (MP_TAC o SPEC `i:num`) THEN
    REMOVE_THEN "py" (MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(Sm:((V->num)->int)->num->num->complex)
        (ring_add (poly_ring integer_ring (u:V->bool)) x y) i j =
      Sm x i j + Sm y i j`
    SUBST1_TAC THENL
     [USE_THEN "sa" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MP_TAC(SPECL [`x:(V->num)->int`; `y:(V->num)->int`]
   (MATCH_MP RING_HOMOMORPHISM_MUL (ISPECL [`s:V->bool`; `ev:V->complex`]
      hom))) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC
   `pe = poly_extend (integer_ring,complex_ring) (ring_of_int complex_ring)
           (ev:V->complex)` THEN
  TRANS_TAC EQ_TRANS
   `vsum {j | j < n}
      (\j. vsum {a | a < n}
             (\a. (Sm:((V->num)->int)->num->num->complex) x i a *
                  Sm y a j) * (v:num->complex) j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    USE_THEN "sm" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  TRANS_TAC EQ_TRANS
   `vsum {a | a < n}
      (\a. (Sm:((V->num)->int)->num->num->complex) x i a *
           (pe:((V->num)->int)->complex) y * (v:num->complex) a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `a:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
    USE_THEN "py" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[COMPLEX_RING `a * b * c:complex = b * a * c`] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN AP_TERM_TAC THEN
  USE_THEN "px" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := complexsums_saved_interface;;
type_invention_error := complexsums_saved_tie;;
