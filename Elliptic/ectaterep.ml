(* ========================================================================= *)
(* The l-adic representation of an elliptic curve: rho_{E,p^infinity} in     *)
(* GL_2(Z_p), with Z_p = padic_integer_ring p (localfield.ml).               *)
(*                                                                           *)
(* ec_tate_bases E p (P,Q): for every m, (P m,Q m) is a basis of E[p^m]      *)
(* (ec_torsion_basis) with p P(SUC m) = P m and p Q(SUC m) = Q m; they       *)
(* exist when char f <> p (EC_TATE_BASES_EXISTS, from EC_TATE_BASIS).        *)
(* ec_tate_rep E p (P,Q) g: the matrix over Z_p whose (i,j) entry is the     *)
(* sequence of cosets mod p^m of the (i,j) entries of the mod-p^m            *)
(* representations ec_galois_rep E (p EXP m) (P m,Q m) g, which are          *)
(* compatible (EC_GALOIS_REP_COMPATIBLE).                                    *)
(*                                                                           *)
(*   ec_tate_rep is a homomorphism into GL_2(Z_p)                            *)
(*   (EC_TATE_REP_HOMOMORPHISM) and a galois_rep_adic for the maximal ideal  *)
(*   of Z_p (EC_TATE_REP_ADIC, adic continuity)                              *)
(*   det = ladic_cyclotomic_character (EC_TATE_REP_DET)                      *)
(*   over Q-bar, for an integral model (k,ring_of_int k A1,...) and a good  *)
(*   prime q <> p (2 included): unramified at q (EC_TATE_REP_UNRAMIFIED),    *)
(*   and at a Frobenius element trace = padic_integer_map p (q + 1 -         *)
(*   #E~(F_q)) and det = padic_integer_map p q (EC_TATE_REP_FROBENIUS)       *)
(*                                                                           *)
(* Matrices over Z_p are handled componentwise: the projections \x. x m and  *)
(* the coset maps are ring homomorphisms, and the matrix _MAP lemmas of the  *)
(* library carry products, determinants and traces.                          *)
(* ========================================================================= *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecgalfrob.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ectaterep_iface = !the_interface;;
let ellport_ectaterep_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions, compatible bases, and the componentwise calculus             *)
(* over Z_p.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ec_tate_bases = define
 `ec_tate_bases (f:A ring,a1,a2,a3,a4,a6) l (P:num->(A#A)option,Q) <=>
        (!m. ec_torsion_basis (f,a1,a2,a3,a4,a6) (l EXP m) (P m,Q m)) /\
        (!m. group_pow (ec_group(f,a1,a2,a3,a4,a6)) (P(SUC m)) l = P m /\
             group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q(SUC m)) l = Q m)`;;

let ec_tate_rep = define
 `ec_tate_rep (f:A ring,a1,a2,a3,a4,a6) l (P,Q) (g:A->A) =
        (lambda i j.
           \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&l}) m)
                 ((ec_galois_rep (f,a1,a2,a3,a4,a6) (l EXP m) (P m,Q m) g)
                  $i$j)):(num->int->bool)^2^2`;;

(* ------------------------------------------------------------------------- *)
(* The componentwise calculus of Z_p = padic_integer_ring p: elements given  *)
(* as sequences of cosets of integers mod p^m.                               *)
(* ------------------------------------------------------------------------- *)

let TRA_ZP_COSET_EQ = prove
 (`!p m x y.
        ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m) x =
        ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m) y <=>
        (x == y) (mod &(p EXP m))`,
  REWRITE_TAC[INTEGER_RING_IDEAL_POW; INTEGER_RING_COSET_EQ;
              INT_OF_NUM_POW]);;

let TRA_ZP_COSET_REM = prove
 (`!p m x.
        ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
         (x rem &(p EXP m)) =
        ring_coset integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m) x`,
  REWRITE_TAC[TRA_ZP_COSET_EQ; INT_REM_MOD_SELF]);;

let TRA_PADIC_INTEGER_MAP = prove
 (`!p x. padic_integer_map p x =
         \m. ring_coset integer_ring
               (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
               x`,
  REWRITE_TAC[padic_integer_map; adic_completion_ring_map]);;

let TRA_ZP_IN_CARRIER = prove
 (`!p (a:num->int).
        (\m. ring_coset integer_ring
               (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
               (a m)) IN ring_carrier(padic_integer_ring p) <=>
        !m. (a(SUC m) == a m) (mod &(p EXP m))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[padic_integer_ring; INTEGER_ADIC_COMPLETION_RING_EXPLICIT;
              INTEGER_RING_IDEAL_POW; IN_ELIM_THM] THEN
  SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[INTEGER_RING_COSET_IDEAL_GENERATED_SING; SUBSET; IN] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_POW; INT_POW] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(a:num->int)(SUC n)` o CONJUNCT2 o
      SPEC `n:num`) THEN
    REWRITE_TAC[int_mod; INT_SUB_REFL; INT_DIVIDES_0] THEN
    CONV_TAC INTEGER_RULE;
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[int_mod] THEN SPEC_TAC(`(&p pow n):int`,`q:int`) THEN
    CONV_TAC INTEGER_RULE]);;

let TRA_COSET_SETOPS = prove
 (`!r j a b:A.
        ring_ideal r j /\ a IN ring_carrier r /\ b IN ring_carrier r
        ==> ring_setneg r (ring_coset r j a) = ring_coset r j (ring_neg r a) /\
            ring_setadd r (ring_coset r j a) (ring_coset r j b) =
            ring_coset r j (ring_add r a b) /\
            ring_setadd r (ring_setmul r (ring_coset r j a)
                                         (ring_coset r j b)) j =
            ring_coset r j (ring_mul r a b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `a:A`] QUOTIENT_RING_NEG) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `a:A`; `b:A`] QUOTIENT_RING_ADD) THEN
  MP_TAC(ISPECL [`r:A ring`; `j:A->bool`; `a:A`; `b:A`] QUOTIENT_RING_MUL) THEN
  ASM_SIMP_TAC[QUOTIENT_RING]);;

let TRA_ZP_ARITH = prove
 (`!p (a:num->int) b.
     ring_0 (padic_integer_ring p) =
     (\m. ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
           (&0)) /\
     ring_1 (padic_integer_ring p) =
     (\m. ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
           (&1)) /\
     ring_neg (padic_integer_ring p)
      (\m. ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
            (a m)) =
     (\m. ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
           (--(a m))) /\
     ring_add (padic_integer_ring p)
      (\m. ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
            (a m))
      (\m. ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
            (b m)) =
     (\m. ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
           (a m + b m)) /\
     ring_sub (padic_integer_ring p)
      (\m. ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
            (a m))
      (\m. ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
            (b m)) =
     (\m. ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
           (a m - b m)) /\
     ring_mul (padic_integer_ring p)
      (\m. ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
            (a m))
      (\m. ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
            (b m)) =
     (\m. ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
           (a m * b m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[padic_integer_ring; ring_sub] THEN
  SIMP_TAC[ADIC_COMPLETION_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  REWRITE_TAC[INTEGER_RING] THEN
  SUBGOAL_THEN
   `!n. ring_ideal integer_ring
         (ideal_pow integer_ring (ideal_generated integer_ring {&p}) n)`
  ASSUME_TAC THENL
   [SIMP_TAC[RING_IDEAL_IDEAL_POW; RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  MP_TAC(ISPEC `integer_ring` TRA_COSET_SETOPS) THEN
  REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM INT_SUB]);;

(* ------------------------------------------------------------------------- *)
(* Products, determinants and traces of 2x2 matrices over any ring.          *)
(* ------------------------------------------------------------------------- *)

let TRA_RING_MATRIX_2 = prove
 (`!r (X:A^2^2).
        ring_matrix r X <=>
        X$1$1 IN ring_carrier r /\ X$1$2 IN ring_carrier r /\
        X$2$1 IN ring_carrier r /\ X$2$2 IN ring_carrier r`,
  REWRITE_TAC[ring_matrix; DIMINDEX_2; FORALL_1_2_2]);;

let TRA_RING_MATRIX_MUL_2 = prove
 (`!r (X:A^2^2) (Y:A^2^2) i j.
        ring_matrix r X /\ ring_matrix r Y /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> (ring_matrix_mul r X Y)$i$j =
            ring_add r (ring_mul r (X$i$1) (Y$1$j))
                       (ring_mul r (X$i$2) (Y$2$j))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_MUL_COMPONENT; DIMINDEX_2] THEN
  MATCH_MP_TAC RING_SUM_1_2 THEN REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC RING_MUL THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_matrix; DIMINDEX_2]) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let TRA_RING_MATRIX_DET_2 = prove
 (`!r (X:A^2^2).
        ring_matrix r X
        ==> ring_matrix_det r X =
            ring_sub r (ring_mul r (X$1$1) (X$2$2))
                       (ring_mul r (X$1$2) (X$2$1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TRA_RING_MATRIX_2] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_matrix_det; DIMINDEX_2] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_NUMSEG_2 o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

let TRA_RING_MATRIX_TRACE_2 = prove
 (`!r (X:A^2^2).
        ring_matrix r X
        ==> ring_matrix_trace r X = ring_add r (X$1$1) (X$2$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TRA_RING_MATRIX_2] THEN STRIP_TAC THEN
  REWRITE_TAC[ring_matrix_trace; DIMINDEX_2] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_1_2 o lhand o snd) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Matrices over Z_p from compatible families of integer matrices.           *)
(* ------------------------------------------------------------------------- *)

let TRA_COMPAT_IMP = prove
 (`!p (A:num->int^2^2).
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j)
        ==> (!m. ring_matrix (integer_mod_ring (p EXP m)) (A m)) /\
            (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> !m. ((A(SUC m))$i$j == (A m)$i$j) (mod &(p EXP m)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ring_matrix; DIMINDEX_2] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INTEGER_MOD_RING_CARRIER_REM];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_CONG_RREM; INT_CONG_REFL]]);;

let TRA_ZP_MATRIX = prove
 (`!p (A:num->int^2^2).
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j)
        ==> ring_matrix (padic_integer_ring p)
             ((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((A m)$i$j)):(num->int->bool)^2^2)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP TRA_COMPAT_IMP) THEN
  DISCH_TAC THEN SIMP_TAC[ring_matrix; LAMBDA_BETA; DIMINDEX_2] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[TRA_ZP_IN_CARRIER] THEN
  ASM_SIMP_TAC[]);;

let TRA_ZP_EQ = prove
 (`!p (a:num->int) b.
        (\m. ring_coset integer_ring
               (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
               (a m)) =
        (\m. ring_coset integer_ring
               (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
               (b m)) <=>
        !m. (a m == b m) (mod &(p EXP m))`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [FUN_EQ_THM] THEN
  REWRITE_TAC[TRA_ZP_COSET_EQ]);;

let TRA_ZP_MATRIX_MUL = prove
 (`!p (A:num->int^2^2) (B:num->int^2^2).
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j) /\
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (B(SUC m))$i$j rem &(p EXP m) = (B m)$i$j)
        ==> ring_matrix_mul (padic_integer_ring p)
             ((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((A m)$i$j)):(num->int->bool)^2^2)
             ((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((B m)$i$j)):(num->int->bool)^2^2) =
            (lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((ring_matrix_mul (integer_mod_ring (p EXP m)) (A m) (B m))
                   $i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `A:num->int^2^2`] TRA_ZP_MATRIX) THEN
  MP_TAC(SPECL [`p:num`; `B:num->int^2^2`] TRA_ZP_MATRIX) THEN
  MP_TAC(SPECL [`p:num`; `A:num->int^2^2`] TRA_COMPAT_IMP) THEN
  MP_TAC(SPECL [`p:num`; `B:num->int^2^2`] TRA_COMPAT_IMP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TRA_RING_MATRIX_MUL_2] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; ARITH_RULE `1 <= 2`] THEN
  ASM_SIMP_TAC[TRA_ZP_ARITH; TRA_RING_MATRIX_MUL_2] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_ADD_REM; TRA_ZP_COSET_REM]);;

let TRA_ZP_MATRIX_1 = prove
 (`!p. ring_matrix_1 (padic_integer_ring p):(num->int->bool)^2^2 =
       (lambda i j. \m.
          ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
           ((ring_matrix_1 (integer_mod_ring (p EXP m)):int^2^2)$i$j))`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; RING_MATRIX_1_COMPONENT] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[TRA_ZP_ARITH; INTEGER_MOD_RING_CLAUSES; TRA_ZP_COSET_REM]);;

let TRA_ZP_MATRIX_DET = prove
 (`!p (A:num->int^2^2).
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j)
        ==> ring_matrix_det (padic_integer_ring p)
             ((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((A m)$i$j)):(num->int->bool)^2^2) =
            \m. ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  (ring_matrix_det (integer_mod_ring (p EXP m)) (A m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRA_ZP_MATRIX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP TRA_COMPAT_IMP) THEN
  ASM_SIMP_TAC[TRA_RING_MATRIX_DET_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; ARITH_RULE `1 <= 2`] THEN
  REWRITE_TAC[TRA_ZP_ARITH; INTEGER_MOD_RING_CLAUSES; INT_SUB_REM;
              TRA_ZP_COSET_REM]);;

let TRA_ZP_MATRIX_TRACE = prove
 (`!p (A:num->int^2^2).
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j)
        ==> ring_matrix_trace (padic_integer_ring p)
             ((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((A m)$i$j)):(num->int->bool)^2^2) =
            \m. ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  (ring_matrix_trace (integer_mod_ring (p EXP m)) (A m))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TRA_ZP_MATRIX) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP TRA_COMPAT_IMP) THEN
  ASM_SIMP_TAC[TRA_RING_MATRIX_TRACE_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; ARITH_RULE `1 <= 2`] THEN
  REWRITE_TAC[TRA_ZP_ARITH; INTEGER_MOD_RING_CLAUSES; INT_ADD_REM;
              TRA_ZP_COSET_REM]);;

let TRA_ZP_MATRIX_EQ = prove
 (`!p (A:num->int^2^2) (B:num->int^2^2).
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j) /\
        (!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                 ==> (B(SUC m))$i$j rem &(p EXP m) = (B m)$i$j)
        ==> (((lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((A m)$i$j)):(num->int->bool)^2^2) =
             (lambda i j. \m.
                 ring_coset integer_ring
                  (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                             m)
                  ((B m)$i$j)) <=>
             !m. A m = B m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b")) THEN
  SUBGOAL_THEN
   `!m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
            ==> ((((A:num->int^2^2) m)$i$j == ((B:num->int^2^2) m)$i$j)
                 (mod &(p EXP m)) <=>
                 (A m)$i$j = (B m)$i$j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REMOVE_THEN "a" (MP_TAC o SPECL [`m:num`; `i:num`; `j:num`]) THEN
    REMOVE_THEN "b" (MP_TAC o SPECL [`m:num`; `i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_RREM; INT_REM_EQ];
    ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; TRA_ZP_EQ] THEN
  ASM_MESON_TAC[]);;

let TRA_ZP_MATRIX_1_COMPAT = prove
 (`!p m i j.
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> ((ring_matrix_1 (integer_mod_ring (p EXP SUC m)):int^2^2)$i$j)
            rem &(p EXP m) =
            (ring_matrix_1 (integer_mod_ring (p EXP m)):int^2^2)$i$j`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_1_COMPONENT; DIMINDEX_2] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INT_REM_ZERO] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_POW; INT_REM_REM_POW_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Compatible bases of the E[l^m].                                           *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_BASES_EXISTS = prove
 (`!f a1 a2 a3 a4 a6 l.
        algebraically_closed_field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        prime l /\ ~(ring_char f = l)
        ==> ?P Q:num->(A#A)option.
                ec_tate_bases (f,a1,a2,a3,a4,a6) l (P,Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `!m. 1 < l EXP SUC m` (LABEL_TAC "gt") THENL
   [GEN_TAC THEN MP_TAC(SPECL [`l:num`; `0`; `SUC m`] LT_EXP) THEN
    ASM_SIMP_TAC[CONJUNCT1 EXP; PRIME_GE_2; LT_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP_CURVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "grp")] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `l:num`] EC_TATE_BASIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->(A#A)option`
   (X_CHOOSE_THEN `Q:num->(A#A)option`
    (CONJUNCTS_THEN2 (LABEL_TAC "cur") (CONJUNCTS_THEN2 (LABEL_TAC "pow")
      (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "inj")))))) THEN
  MAP_EVERY EXISTS_TAC [`P:num->(A#A)option`; `Q:num->(A#A)option`] THEN
  REWRITE_TAC[ec_tate_bases; ec_torsion_basis] THEN
  USE_THEN "pow" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN
   `!m. (P:num->(A#A)option) (SUC m) IN
        ec_tors(f,a1,a2,a3,a4,a6) (l EXP SUC m) /\
        (Q:num->(A#A)option) (SUC m) IN
        ec_tors(f,a1,a2,a3,a4,a6) (l EXP SUC m)`
  (LABEL_TAC "suc") THENL
   [X_GEN_TAC `m:num` THEN
    USE_THEN "span" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "gt" (ASSUME_TAC o SPEC `m:num`) THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`1`; `0`]; MAP_EVERY EXISTS_TAC [`0`; `1`]] THEN
    (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    (CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    USE_THEN "cur" (MP_TAC o SPEC `SUC m`) THEN
    USE_THEN "grp" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    SIMP_TAC[GROUP_POW_0; GROUP_POW_1; GROUP_MUL_LID; GROUP_MUL_RID; IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (P:num->(A#A)option) m IN ec_tors(f,a1,a2,a3,a4,a6) (l EXP m) /\
        (Q:num->(A#A)option) m IN ec_tors(f,a1,a2,a3,a4,a6) (l EXP m)`
  (LABEL_TAC "tors") THENL
   [X_GEN_TAC `m:num` THEN
    USE_THEN "suc" (MP_TAC o SPEC `m:num`) THEN
    USE_THEN "cur" (MP_TAC o SPEC `m:num`) THEN
    USE_THEN "cur" (MP_TAC o SPEC `SUC m`) THEN
    USE_THEN "pow" (MP_TAC o SPEC `m:num`) THEN
    REWRITE_TAC[ec_tors; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[EXP] THEN
    USE_THEN "grp" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    SIMP_TAC[GROUP_POW_POW; IN];
    ALL_TAC] THEN
  USE_THEN "tors" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `m:num` THEN X_GEN_TAC `R:(A#A)option` THEN
  USE_THEN "span" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM; EXISTS_PAIR_THM; FORALL_PAIR_THM] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `i':num`; `j':num`] THEN
  STRIP_TAC THEN REMOVE_THEN "inj" MATCH_MP_TAC THEN
  EXISTS_TAC `m:num` THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Compatibility of the coordinates under multiplication by p.               *)
(* ------------------------------------------------------------------------- *)

let TRA_POW_COMB = prove
 (`!G (P:A) Q a c p.
        abelian_group G /\ P IN group_carrier G /\ Q IN group_carrier G
        ==> group_pow G (group_mul G (group_pow G P a) (group_pow G Q c)) p =
            group_mul G (group_pow G (group_pow G P p) a)
                        (group_pow G (group_pow G Q p) c)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_POW; GROUP_POW; GROUP_POW_POW] THEN
  REWRITE_TAC[MULT_SYM]);;

let TRA_MAT2_REM = prove
 (`!(a:int) b c d n i j.
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> (ring_mat2 a b c d)$i$j rem n =
            (ring_mat2 (a rem n) (b rem n) (c rem n) (d rem n))$i$j`,
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`; `n:int`] THEN
  REWRITE_TAC[FORALL_1_2_2; RING_MAT2_COMPONENT]);;

let TRA_COORDS_POW = prove
 (`!f a1 a2 a3 a4 a6 (P:num->(A#A)option) Q p m fr R.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\ prime p /\
        ec_tate_bases (f,a1,a2,a3,a4,a6) p (P,Q) /\
        group_homomorphism(ec_group(f,a1,a2,a3,a4,a6),
                           ec_group(f,a1,a2,a3,a4,a6)) fr /\
        R IN ec_tors(f,a1,a2,a3,a4,a6) (p EXP SUC m)
        ==> ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP m) (P m,Q m)
              (fr (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R p)) =
            (FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
                   (P(SUC m),Q(SUC m)) (fr R)) MOD (p EXP m),
             SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
                   (P(SUC m),Q(SUC m)) (fr R)) MOD (p EXP m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bas") (LABEL_TAC "pw")) THEN
  SUBGOAL_THEN `~(p EXP m = 0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. x IN ec_tors(f,a1,a2,a3,a4,a6) n <=>
          x IN group_carrier(ec_group(f:A ring,a1,a2,a3,a4,a6)) /\
          group_pow (ec_group(f,a1,a2,a3,a4,a6)) x n =
          group_id(ec_group(f,a1,a2,a3,a4,a6))`
  (LABEL_TAC "tors") THENL
   [ASM_SIMP_TAC[EC_TORS_GROUP_POW; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ((P:num->(A#A)option) k IN
         group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) (P k) (p EXP k) =
         group_id(ec_group(f,a1,a2,a3,a4,a6))) /\
        ((Q:num->(A#A)option) k IN
         group_carrier(ec_group(f,a1,a2,a3,a4,a6)) /\
         group_pow (ec_group(f,a1,a2,a3,a4,a6)) (Q k) (p EXP k) =
         group_id(ec_group(f,a1,a2,a3,a4,a6)))`
  (LABEL_TAC "pq") THENL
   [GEN_TAC THEN USE_THEN "bas" (MP_TAC o SPEC `k:num`) THEN
    REWRITE_TAC[ec_torsion_basis] THEN
    USE_THEN "tors" (fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(fr:(A#A)option->(A#A)option) R IN
    ec_tors(f,a1,a2,a3,a4,a6) (p EXP SUC m)`
  ASSUME_TAC THENL
   [USE_THEN "tors" (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC GRA_HOM_TORSION THEN
    EXISTS_TAC `ec_group(f:A ring,a1,a2,a3,a4,a6)` THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "tors" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `p EXP SUC m`; `(P:num->(A#A)option) (SUC m)`;
                 `(Q:num->(A#A)option) (SUC m)`;
                 `(fr:(A#A)option->(A#A)option) R`] EC_TORSION_COORDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "bas" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  ABBREV_TAC
   `a = FST(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
             ((P:num->(A#A)option)(SUC m),Q(SUC m))
             ((fr:(A#A)option->(A#A)option) R))` THEN
  ABBREV_TAC
   `c = SND(ec_torsion_coords (f,a1,a2,a3,a4,a6) (p EXP SUC m)
             ((P:num->(A#A)option)(SUC m),Q(SUC m))
             ((fr:(A#A)option->(A#A)option) R))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(fr:(A#A)option->(A#A)option)
      (group_pow (ec_group(f,a1,a2,a3,a4,a6)) R p) =
    group_mul (ec_group(f,a1,a2,a3,a4,a6))
     (group_pow (ec_group(f,a1,a2,a3,a4,a6)) ((P:num->(A#A)option) m)
                (a MOD p EXP m))
     (group_pow (ec_group(f,a1,a2,a3,a4,a6)) ((Q:num->(A#A)option) m)
                (c MOD p EXP m))`
  SUBST1_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EC_TORSION_COORDS_UNIQUE THEN
    ASM_REWRITE_TAC[MOD_LT_EQ] THEN
    USE_THEN "bas" (fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN `(R:(A#A)option) IN group_carrier(ec_group(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(R:(A#A)option) IN ec_tors(f,a1,a2,a3,a4,a6) (p EXP SUC m)` THEN
    USE_THEN "tors" (fun th -> SIMP_TAC[th]);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
  DISCH_THEN(MP_TAC o SPECL [`R:(A#A)option`; `p:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ec_group(f:A ring,a1,a2,a3,a4,a6)`;
                 `(P:num->(A#A)option) (SUC m)`;
                 `(Q:num->(A#A)option) (SUC m)`;
                 `a:num`; `c:num`; `p:num`] TRA_POW_COMB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_EC_GROUP] THEN
    USE_THEN "pq" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pw" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "pq" (MP_TAC o SPEC `m:num`) THEN
  SIMP_TAC[FRC_POW_MOD]);;

let EC_GALOIS_REP_COMPATIBLE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g m i j.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
        ==> (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP SUC m)
               (P(SUC m),Q(SUC m)) g)$i$j rem &(p EXP m) =
            (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
               (P m,Q m) g)$i$j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`] GRA_CURVE_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `g:B->B`] EC_GALOIS_GROUP_EC_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[group_endomorphism] o
    MATCH_MP GROUP_AUTOMORPHISM_IMP_ENDOMORPHISM o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `SUC m`)
    (MP_TAC o SPEC `m:num`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p") (LABEL_TAC "q")) THEN
  REWRITE_TAC[ec_torsion_basis] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `p:num`; `m:num`; `ec_map (g:B->B)`;
                 `(P:num->(B#B)option) (SUC m)`] TRA_COORDS_POW) THEN
  MP_TAC(ISPECL [`l:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `p:num`; `m:num`; `ec_map (g:B->B)`;
                 `(Q:num->(B#B)option) (SUC m)`] TRA_COORDS_POW) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "p" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "q" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ec_galois_rep] THEN ASM_SIMP_TAC[TRA_MAT2_REM] THEN
  ASM_REWRITE_TAC[INT_OF_NUM_REM]);;

(* ------------------------------------------------------------------------- *)
(* The calculus for the l-adic representation itself.                        *)
(* ------------------------------------------------------------------------- *)

let TRA_EC_TATE_REP_COMPAT = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> !m i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                    ==> (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6)
                          (p EXP SUC m) (P(SUC m),Q(SUC m)) g)$i$j
                        rem &(p EXP m) =
                        (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6)
                          (p EXP m) (P m,Q m) g)$i$j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`; `m:num`; `i:num`; `j:num`]
    EC_GALOIS_REP_COMPATIBLE) THEN
  ASM_REWRITE_TAC[]);;

let TRA_EC_TATE_REP_MATRIX = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TRA_EC_TATE_REP_COMPAT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (BETA_RULE(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g:B->B)`] TRA_ZP_MATRIX))) THEN
  REWRITE_TAC[ec_tate_rep]);;

let TRA_EC_TATE_REP_MUL = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g g'.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        g' IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_mul (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g') =
            (lambda i j. \m.
               ring_coset integer_ring
                (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
                ((ring_matrix_mul (integer_mod_ring (p EXP m))
                   (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                      (P m,Q m) g)
                   (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                      (P m,Q m) g'))$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g':B->B`]
    TRA_EC_TATE_REP_COMPAT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`]
    TRA_EC_TATE_REP_COMPAT) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (BETA_RULE(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g:B->B)`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g':B->B)`] TRA_ZP_MATRIX_MUL))) THEN
  REWRITE_TAC[ec_tate_rep]);;

let TRA_EC_TATE_REP_DET = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_det (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g) =
            \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                            m)
                 (ring_matrix_det (integer_mod_ring (p EXP m))
                   (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                      (P m,Q m) g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TRA_EC_TATE_REP_COMPAT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (BETA_RULE(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g:B->B)`] TRA_ZP_MATRIX_DET))) THEN
  REWRITE_TAC[ec_tate_rep]);;

let TRA_EC_TATE_REP_TRACE = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_trace (padic_integer_ring p)
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g) =
            \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                            m)
                 (ring_matrix_trace (integer_mod_ring (p EXP m))
                   (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                      (P m,Q m) g))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TRA_EC_TATE_REP_COMPAT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (BETA_RULE(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g:B->B)`] TRA_ZP_MATRIX_TRACE))) THEN
  REWRITE_TAC[ec_tate_rep]);;

let TRA_EC_TATE_REP_EQ = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g g'.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h) /\
        g' IN group_carrier(galois_group(k,l) h)
        ==> (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g =
             ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g' <=>
             !m. ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P m,Q m) g =
                 ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P m,Q m) g')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g':B->B`]
    TRA_EC_TATE_REP_COMPAT) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                 `Q:num->(B#B)option`; `g:B->B`]
    TRA_EC_TATE_REP_COMPAT) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (BETA_RULE(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g:B->B)`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g':B->B)`] TRA_ZP_MATRIX_EQ))) THEN
  REWRITE_TAC[ec_tate_rep]);;

let TRA_EC_TATE_REP_EQ_1 = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g =
             ring_matrix_1 (padic_integer_ring p) <=>
             !m. ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                   (P m,Q m) g =
                 ring_matrix_1 (integer_mod_ring (p EXP m)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TRA_EC_TATE_REP_COMPAT) THEN
  MP_TAC(SPEC `p:num` TRA_ZP_MATRIX_1_COMPAT) THEN
  REWRITE_TAC[GSYM IMP_CONJ_ALT] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (BETA_RULE(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)
           (p EXP m) ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)
           (g:B->B)`;
    `\m. ring_matrix_1 (integer_mod_ring (p EXP m)):int^2^2`]
    TRA_ZP_MATRIX_EQ))) THEN
  REWRITE_TAC[ec_tate_rep; TRA_ZP_MATRIX_1]);;

(* ------------------------------------------------------------------------- *)
(* The homomorphism into GL_2(Z_p) and adic continuity.                      *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Componentwise calculus for matrices over Z_p (ADB's own versions).        *)
(* ------------------------------------------------------------------------- *)

let TRB_COMPONENT_HOMOMORPHISM = prove
 (`!p m. ring_homomorphism
          (padic_integer_ring p,
           quotient_ring integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m))
          (\x. x m)`,
  REWRITE_TAC[padic_integer_ring;
              RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT]);;

let TRB_COSET_HOMOMORPHISM = prove
 (`!p m. ring_homomorphism
          (integer_mod_ring (p EXP m),
           quotient_ring integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m))
          (ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_RING_IDEAL_POW; INT_OF_NUM_POW] THEN
  SPEC_TAC(`p EXP m`,`n:num`) THEN GEN_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&n:int}`]
    RING_HOMOMORPHISM_RING_COSET) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  SUBGOAL_THEN
   `!x. ring_coset integer_ring (ideal_generated integer_ring {&n})
          (x rem &n) =
        ring_coset integer_ring (ideal_generated integer_ring {&n}) x`
  ASSUME_TAC THENL
   [REWRITE_TAC[INTEGER_RING_COSET_EQ; INT_REM_MOD_SELF]; ALL_TAC] THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; INTEGER_RING; IN_UNIV] THEN
  SIMP_TAC[]);;

let TRB_COSET_IN_PADIC = prove
 (`!p (a:num->int).
        (!m. a (SUC m) rem &(p EXP m) = a m)
        ==> (\n. ring_coset integer_ring
                   (ideal_pow integer_ring (ideal_generated integer_ring {&p})
                              n)
                   (a n)) IN ring_carrier(padic_integer_ring p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[padic_integer_ring; INTEGER_ADIC_COMPLETION_RING_EXPLICIT;
              INTEGER_RING_IDEAL_POW; IN_ELIM_THM] THEN
  X_GEN_TAC `n:num` THEN CONJ_TAC THENL
   [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ring_coset; INTEGER_RING_IDEAL_GENERATED_SING; SUBSET;
              FORALL_IN_GSPEC; IN_ELIM_THM; INTEGER_RING] THEN
  X_GEN_TAC `x:int` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(a:num->int) (SUC n) - a n + y` THEN
  MP_TAC(SPECL [`(a:num->int) (SUC n)`; `&(p EXP n):int`]
    INT_REM_MOD_SELF) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&p pow SUC n divides (y:int)` THEN
  REWRITE_TAC[INT_OF_NUM_POW] THEN
  REWRITE_TAC[EXP; GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

let TRB_MATRIX_EQ_COMPONENTS = prove
 (`!(x:(num->B)^N^M) y.
        x = y <=>
        !m. ring_matrix_map (\z. z m) x = ring_matrix_map (\z. z m) y`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[]);;

let TRB_PADIC_COSET_EQ = prove
 (`!p n x y.
        prime p /\
        x IN ring_carrier(padic_integer_ring p) /\
        y IN ring_carrier(padic_integer_ring p)
        ==> (ring_coset (padic_integer_ring p)
              (ideal_pow (padic_integer_ring p)
                (ideal_generated (padic_integer_ring p)
                  {padic_integer_map p (&p)}) n) x =
             ring_coset (padic_integer_ring p)
              (ideal_pow (padic_integer_ring p)
                (ideal_generated (padic_integer_ring p)
                  {padic_integer_map p (&p)}) n) y <=>
             x n = y n)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_COSET_EQ; RING_IDEAL_IDEAL_POW] THEN
  MP_TAC(SPEC `p:num` INTEGER_ADIC_COMPLETION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o el 2 o CONJUNCTS) THEN
  REWRITE_TAC[padic_integer_map] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[padic_integer_ring]) THEN
  REWRITE_TAC[padic_integer_ring] THEN
  ASM_SIMP_TAC[IDEAL_POW_ADIC_COMPLETION_RING; PID_IMP_NOETHERIAN_RING;
               PID_INTEGER_RING; RING_IDEAL_IDEAL_GENERATED] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; RING_SUB] THEN
  MP_TAC(ISPECL [`integer_ring`; `ideal_generated integer_ring {&p:int}`;
                 `n:num`] RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[BETA_RULE(MATCH_MP RING_HOMOMORPHISM_SUB th)]) THEN
  MP_TAC(ISPECL [`integer_ring`;
     `ideal_pow integer_ring (ideal_generated integer_ring {&p:int}) n`]
     QUOTIENT_RING_0) THEN
  REWRITE_TAC[RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  MATCH_MP_TAC RING_SUB_EQ_0 THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN BETA_TAC THEN ASM_SIMP_TAC[]);;

let TRB_PADIC_MATRIX_COSET_EQ = prove
 (`!p n (x:(num->int->bool)^N^M) y.
        prime p /\
        ring_matrix (padic_integer_ring p) x /\
        ring_matrix (padic_integer_ring p) y
        ==> (ring_matrix_map
              (ring_coset (padic_integer_ring p)
                (ideal_pow (padic_integer_ring p)
                  (ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)}) n)) x =
             ring_matrix_map
              (ring_coset (padic_integer_ring p)
                (ideal_pow (padic_integer_ring p)
                  (ideal_generated (padic_integer_ring p)
                    {padic_integer_map p (&p)}) n)) y <=>
             ring_matrix_map (\z. z n) x = ring_matrix_map (\z. z n) y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ring_matrix] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT] THEN
  ASM_SIMP_TAC[TRB_PADIC_COSET_EQ]);;

let TRB_MATRIX_1_COMPONENT = prove
 (`!p m. ring_matrix_map (\x. x m)
          (ring_matrix_1 (padic_integer_ring p):(num->int->bool)^N^N) =
         ring_matrix_map
          (ring_coset integer_ring
            (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m))
          (ring_matrix_1 (integer_mod_ring (p EXP m)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring (p EXP m)`;
    `quotient_ring integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)`;
    `ring_coset integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)`]
   RING_MATRIX_MAP_1) THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `quotient_ring integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)`;
    `\x:num->int->bool. x m`] RING_MATRIX_MAP_1) THEN
  REWRITE_TAC[TRB_COMPONENT_HOMOMORPHISM; TRB_COSET_HOMOMORPHISM] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Compatible families of representations into GL_N(Z/p^m) give a           *)
(* homomorphism into GL_N(Z_p), and an adic representation when every level *)
(* is finite.                                                                *)
(* ------------------------------------------------------------------------- *)

let TRB_ADIC_HOMOMORPHISM_GEN = prove
 (`!G p (r:num->A->int^N^N).
        (!m. group_homomorphism
               (G,general_linear_group(integer_mod_ring (p EXP m))) (r m)) /\
        (!m g i j. g IN group_carrier G /\
                   1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                   ==> (r (SUC m) g)$i$j rem &(p EXP m) = (r m g)$i$j)
        ==> group_homomorphism (G,general_linear_group(padic_integer_ring p))
             (\g. (lambda i j. \n. ring_coset integer_ring
                     (ideal_pow integer_ring
                       (ideal_generated integer_ring {&p}) n)
                     ((r n g)$i$j)):(num->int->bool)^N^N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "cmp")) THEN
  ABBREV_TAC
   `rho = \g:A. (lambda i j. \n. ring_coset integer_ring
                     (ideal_pow integer_ring
                       (ideal_generated integer_ring {&p}) n)
                     (((r:num->A->int^N^N) n g)$i$j))
               :(num->int->bool)^N^N` THEN
  SUBGOAL_THEN
   `!m g. ring_matrix_map (\x. x m) ((rho:A->(num->int->bool)^N^N) g) =
          ring_matrix_map (ring_coset integer_ring
                     (ideal_pow integer_ring
                       (ideal_generated integer_ring {&p}) m))
                    ((r:num->A->int^N^N) m g)`
  (LABEL_TAC "comp") THENL
   [EXPAND_TAC "rho" THEN
    SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> ring_matrix (padic_integer_ring p)
             ((rho:A->(num->int->bool)^N^N) g)`
  (LABEL_TAC "mat") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "rho" THEN
    REWRITE_TAC[ring_matrix] THEN SIMP_TAC[LAMBDA_BETA] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`p:num`; `\n. ((r:num->A->int^N^N) n g)$i$j`]
      TRB_COSET_IN_PADIC)) THEN
    DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN
    REMOVE_THEN "cmp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g g'. g IN group_carrier G /\ g' IN group_carrier G
           ==> (rho:A->(num->int->bool)^N^N) (group_mul G g g') =
               ring_matrix_mul (padic_integer_ring p) (rho g) (rho g')`
  (LABEL_TAC "mul") THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [TRB_MATRIX_EQ_COMPONENTS] THEN
    X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL
     [`padic_integer_ring p`;
      `quotient_ring integer_ring
        (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)`;
      `\x:num->int->bool. x m`; `(rho:A->(num->int->bool)^N^N) g`;
      `(rho:A->(num->int->bool)^N^N) g'`] RING_MATRIX_MAP_MUL) THEN
    ASM_SIMP_TAC[TRB_COMPONENT_HOMOMORPHISM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "hom" (MP_TAC o SPEC `m:num`) THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> ASM_SIMP_TAC[th])) THEN
    MATCH_MP_TAC RING_MATRIX_MAP_MUL THEN
    ASM_SIMP_TAC[TRB_COSET_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(rho:A->(num->int->bool)^N^N) (group_id G) =
    ring_matrix_1 (padic_integer_ring p)`
  (LABEL_TAC "id") THENL
   [GEN_REWRITE_TAC I [TRB_MATRIX_EQ_COMPONENTS] THEN
    X_GEN_TAC `m:num` THEN ASM_REWRITE_TAC[TRB_MATRIX_1_COMPONENT] THEN
    AP_TERM_TAC THEN
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism] o SPEC `m:num`) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier G
        ==> (rho:A->(num->int->bool)^N^N) g IN
            group_carrier(general_linear_group(padic_integer_ring p))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GRC_GL_RINV THEN
    EXISTS_TAC `(rho:A->(num->int->bool)^N^N) (group_inv G g)` THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    TRANS_TAC EQ_TRANS
     `(rho:A->(num->int->bool)^N^N) (group_mul G g (group_inv G g))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN REMOVE_THEN "mul" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[GROUP_INV];
      REMOVE_THEN "mul" (K ALL_TAC) THEN ASM_SIMP_TAC[GROUP_MUL_RINV]];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_SIMP_TAC[GENERAL_LINEAR_GROUP]]);;

let TRB_GALOIS_REP_ADIC_GEN = prove
 (`!(k:A ring) (l:B ring) h p (r:num->(B->B)->int^N^N).
        prime p /\
        (!m. group_homomorphism
               (galois_group(k,l) h,
                general_linear_group(integer_mod_ring (p EXP m))) (r m)) /\
        (!m. galois_rep_finite_level (k,l) h
               (general_linear_group(integer_mod_ring (p EXP m))) (r m)) /\
        (!m g i j. g IN group_carrier(galois_group(k,l) h) /\
                   1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                   ==> (r (SUC m) g)$i$j rem &(p EXP m) = (r m g)$i$j)
        ==> galois_rep_adic (k,l) h (padic_integer_ring p)
             (ideal_generated (padic_integer_ring p)
               {padic_integer_map p (&p)})
             (\g. (lambda i j. \n. ring_coset integer_ring
                     (ideal_pow integer_ring
                       (ideal_generated integer_ring {&p}) n)
                     ((r n g)$i$j)):(num->int->bool)^N^N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hom")
    (CONJUNCTS_THEN2 (LABEL_TAC "fin") (LABEL_TAC "cmp")))) THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `p:num`;
                 `r:num->(B->B)->int^N^N`] TRB_ADIC_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `rho = \g:B->B. (lambda i j. \n. ring_coset integer_ring
                     (ideal_pow integer_ring
                       (ideal_generated integer_ring {&p}) n)
                     (((r:num->(B->B)->int^N^N) n g)$i$j))
                   :(num->int->bool)^N^N` THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[galois_rep_adic; galois_rep_adic_continuous] THEN
  X_GEN_TAC `n:num` THEN
  USE_THEN "fin" (MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[galois_rep_finite_level] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:B->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `g:B->B` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:B->B`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `quotient_ring (padic_integer_ring p)
      (ideal_pow (padic_integer_ring p)
        (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
        n)`;
    `ring_coset (padic_integer_ring p)
      (ideal_pow (padic_integer_ring p)
        (ideal_generated (padic_integer_ring p) {padic_integer_map p (&p)})
        n)`] RING_MATRIX_MAP_1) THEN
  SIMP_TAC[RING_HOMOMORPHISM_RING_COSET; RING_IDEAL_IDEAL_POW] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`p:num`; `n:num`; `(rho:(B->B)->(num->int->bool)^N^N) g`;
                 `ring_matrix_1 (padic_integer_ring p):(num->int->bool)^N^N`]
    TRB_PADIC_MATRIX_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_MATRIX_1] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GENERAL_LINEAR_GROUP;
                IN_ELIM_THM] THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TRB_MATRIX_1_COMPONENT] THEN
  UNDISCH_TAC
   `(r:num->(B->B)->int^N^N) n g =
    ring_matrix_1 (integer_mod_ring (p EXP n))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN EXPAND_TAC "rho" THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA]);;

(* ------------------------------------------------------------------------- *)
(* The levels of the representation of an elliptic curve, and the targets.   *)
(* ------------------------------------------------------------------------- *)

let TRB_EC_LEVELS = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> (!m. group_homomorphism
                  (galois_group(k,l) h,
                   general_linear_group(integer_mod_ring (p EXP m)))
                  (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                     (P m,Q m))) /\
            (!m. galois_rep_finite_level (k,l) h
                  (general_linear_group(integer_mod_ring (p EXP m)))
                  (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                     (P m,Q m))) /\
            (!m g i j.
                g IN group_carrier(galois_group(k,l) h) /\
                1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
                ==> (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6)
                       (p EXP SUC m) (P(SUC m),Q(SUC m)) g)$i$j
                    rem &(p EXP m) =
                    (ec_galois_rep (l,h a1,h a2,h a3,h a4,h a6) (p EXP m)
                       (P m,Q m) g)$i$j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. ~(p EXP m = 0) /\
        ec_torsion_basis (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
          ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `m:num` THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p EXP m`; `(P:num->(B#B)option) m`;
                   `(Q:num->(B#B)option) m`] EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p EXP m`; `(P:num->(B#B)option) m`;
                   `(Q:num->(B#B)option) m`] EC_GALOIS_REP_FINITE_LEVEL) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`g:B->B`; `i:num`; `j:num`] THEN
    REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`; `a3:A`;
                   `a4:A`; `a6:A`; `p:num`; `P:num->(B#B)option`;
                   `Q:num->(B#B)option`; `g:B->B`; `m:num`; `i:num`; `j:num`]
      EC_GALOIS_REP_COMPATIBLE) THEN
    ASM_REWRITE_TAC[]]);;

let TRB_EC_TATE_REP_EXPLICIT = prove
 (`!(f:A ring) a1 a2 a3 a4 a6 p P Q.
        ec_tate_rep (f,a1,a2,a3,a4,a6) p (P,Q) =
        (\g. (lambda i j. \n. ring_coset integer_ring
                 (ideal_pow integer_ring
                   (ideal_generated integer_ring {&p}) n)
                 ((ec_galois_rep (f,a1,a2,a3,a4,a6) (p EXP n)
                     (P n,Q n) g)$i$j)):(num->int->bool)^2^2)`,
  REWRITE_TAC[FUN_EQ_THM; ec_tate_rep]);;

let EC_TATE_REP_HOMOMORPHISM = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> group_homomorphism
             (galois_group(k,l) h,general_linear_group(padic_integer_ring p))
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TRB_EC_LEVELS) THEN STRIP_TAC THEN
  REWRITE_TAC[TRB_EC_TATE_REP_EXPLICIT] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`galois_group(k:A ring,l:B ring) h`; `p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
           ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)`]
   TRB_ADIC_HOMOMORPHISM_GEN)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let EC_TATE_REP_ADIC = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q.
        field k /\ field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q)
        ==> galois_rep_adic (k,l) h (padic_integer_ring p)
             (ideal_generated (padic_integer_ring p)
                {padic_integer_map p (&p)})
             (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TRB_EC_LEVELS) THEN STRIP_TAC THEN
  REWRITE_TAC[TRB_EC_TATE_REP_EXPLICIT] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
           ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)`]
   TRB_GALOIS_REP_ADIC_GEN)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The determinant is the l-adic cyclotomic character.                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Componentwise calculus for matrices over Z_p (ADC's own versions, to be   *)
(* replaced by ADA's lemmas): compatible sequences of integers give          *)
(* elements of Z_p, and determinants are computed level by level.           *)
(* ------------------------------------------------------------------------- *)

let TRC_COSET_HOMOMORPHISM = prove
 (`!n. ring_homomorphism
        (integer_mod_ring n,
         quotient_ring integer_ring (ideal_generated integer_ring {&n}))
        (ring_coset integer_ring (ideal_generated integer_ring {&n}))`,
  GEN_TAC THEN REWRITE_TAC[RING_HOMOMORPHISM] THEN
  SIMP_TAC[QUOTIENT_RING_ADD; QUOTIENT_RING_MUL; QUOTIENT_RING_1;
           QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED;
           INTEGER_RING; IN_UNIV] THEN
  REWRITE_TAC[INTEGER_RING_COSET_EQ; INTEGER_MOD_RING; INTEGER_RING] THEN
  REWRITE_TAC[INT_CONG_LREM; INTEGER_RULE `(x:int == x) (mod n)`] THEN
  SET_TAC[]);;

let TRC_PADIC_COSETS = prove
 (`!p (a:num->int).
        (!m. (a(SUC m) == a m) (mod (&p pow m)))
        ==> (\m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
                 (a m)) IN ring_carrier(padic_integer_ring p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[padic_integer_ring; INTEGER_ADIC_COMPLETION_RING_EXPLICIT;
              IN_ELIM_THM; INTEGER_RING_IDEAL_POW] THEN
  X_GEN_TAC `n:num` THEN CONJ_TAC THENL
   [SIMP_TAC[QUOTIENT_RING_CARRIER; RING_IDEAL_IDEAL_GENERATED] THEN
    REWRITE_TAC[IN_ELIM_THM; INTEGER_RING; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGER_RING_COSET_IDEAL_GENERATED_SING; SUBSET; IN] THEN
  REWRITE_TAC[int_mod] THEN X_GEN_TAC `x:int` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[INT_POW] THEN
  CONV_TAC INTEGER_RULE);;

let TRC_PADIC_MATRIX = prove
 (`!p (A:num->int^N^M).
        (!m i j. 1 <= i /\ i <= dimindex(:M) /\ 1 <= j /\ j <= dimindex(:N)
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j)
        ==> ring_matrix (padic_integer_ring p)
             ((lambda i j. \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
                 ((A m)$i$j)):(num->int->bool)^N^M)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[ring_matrix; LAMBDA_BETA] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `\m. ((A:num->int^N^M) m)$i$j`]
    TRC_PADIC_COSETS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_CONG_RREM] THEN
  CONV_TAC INTEGER_RULE);;

let TRC_PADIC_MATRIX_DET = prove
 (`!p (A:num->int^N^N).
        (!m. ring_matrix (integer_mod_ring (p EXP m)) (A m)) /\
        (!m i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                 ==> (A(SUC m))$i$j rem &(p EXP m) = (A m)$i$j)
        ==> ring_matrix_det (padic_integer_ring p)
             ((lambda i j. \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
                 ((A m)$i$j)):(num->int->bool)^N^N) =
            \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
                 (ring_matrix_det (integer_mod_ring (p EXP m)) (A m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `M = (lambda i j. \m. ring_coset integer_ring
          (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
          (((A:num->int^N^N) m)$i$j)):(num->int->bool)^N^N` THEN
  SUBGOAL_THEN `ring_matrix (padic_integer_ring p)
                  (M:(num->int->bool)^N^N)` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC TRC_PADIC_MATRIX THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `quotient_ring integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)`;
    `\x:num->int->bool. x m`; `M:(num->int->bool)^N^N`]
   RING_MATRIX_DET_MAP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[padic_integer_ring;
                  RING_HOMOMORPHISM_ADIC_COMPLETION_COMPONENT];
      ASM_REWRITE_TAC[]];
    DISCH_THEN(SUBST1_TAC o SYM o BETA_RULE)] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring (p EXP m)`;
    `quotient_ring integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)`;
    `ring_coset integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)`;
    `(A:num->int^N^N) m`]
   RING_MATRIX_DET_MAP) THEN
  ASM_REWRITE_TAC[TRB_COSET_HOMOMORPHISM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  EXPAND_TAC "M" THEN
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA]);;

(* ------------------------------------------------------------------------- *)
(* The determinant of the l-adic representation is the l-adic cyclotomic    *)
(* character: componentwise, EC_GALOIS_REP_DET at n = p^m.                   *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_DET = prove
 (`!(k:A ring) (l:B ring) h a1 a2 a3 a4 a6 p P Q g.
        field k /\ algebraically_closed_field l /\ ring_monomorphism (k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\ prime p /\
        ec_tate_bases (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) /\
        g IN group_carrier(galois_group(k,l) h)
        ==> ring_matrix_det (padic_integer_ring p)
              (ec_tate_rep (l,h a1,h a2,h a3,h a4,h a6) p (P,Q) g) =
            ladic_cyclotomic_character l p g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `!m. ~(p EXP m = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ec_torsion_basis (l,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
          ((P:num->(B#B)option) m,(Q:num->(B#B)option) m)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ec_tate_rep; ladic_cyclotomic_character] THEN
  MP_TAC(ISPECL
   [`p:num`;
    `\m. ec_galois_rep (l:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) (p EXP m)
           ((P:num->(B#B)option) m,(Q:num->(B#B)option) m) g`]
   TRC_PADIC_MATRIX_DET) THEN
  REWRITE_TAC[DIMINDEX_2] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `m:num` THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `p EXP m`;
                     `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`]
        EC_GALOIS_REP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `g:B->B` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`m:num`; `i:num`; `j:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                     `a3:A`; `a4:A`; `a6:A`; `p:num`;
                     `P:num->(B#B)option`; `Q:num->(B#B)option`; `g:B->B`;
                     `m:num`; `i:num`; `j:num`]
        EC_GALOIS_REP_COMPATIBLE) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ABS_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `a1:A`; `a2:A`;
                 `a3:A`; `a4:A`; `a6:A`; `p EXP m`;
                 `(P:num->(B#B)option) m`; `(Q:num->(B#B)option) m`;
                 `g:B->B`] EC_GALOIS_REP_DET) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Unramified at good primes, and the trace and determinant of               *)
(* Frobenius.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Componentwise facts over Z_p = padic_integer_ring p.                      *)
(* ------------------------------------------------------------------------- *)

let TRD_PADIC_MAP_REM = prove
 (`!p x:int.
        (\m. ring_coset integer_ring
              (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
              (x rem &(p EXP m))) =
        padic_integer_map p x`,
  REWRITE_TAC[TRA_PADIC_INTEGER_MAP; TRA_ZP_COSET_REM]);;

let TRD_ADIC_MATRIX_PROJ = prove
 (`!p (R:num->int^N^M) n.
        ring_matrix_map (\x:num->int->bool. x n)
         ((lambda i j.
            \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
                 ((R m)$i$j)):(num->int->bool)^N^M) =
        ring_matrix_map
         (ring_coset integer_ring
           (ideal_pow integer_ring (ideal_generated integer_ring {&p}) n))
         (R n)`,
  SIMP_TAC[CART_EQ; RING_MATRIX_MAP_COMPONENT; LAMBDA_BETA]);;

let TRD_TRACE_COMPONENT = prove
 (`!p (M:(num->int->bool)^N^N) n.
        ring_matrix (padic_integer_ring p) M
        ==> ring_matrix_trace (padic_integer_ring p) M n =
            ring_matrix_trace
             (quotient_ring integer_ring
               (ideal_pow integer_ring (ideal_generated integer_ring {&p}) n))
             (ring_matrix_map (\x. x n) M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`padic_integer_ring p`;
    `quotient_ring integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p:int}) n)`;
    `\x:num->int->bool. x n`; `M:(num->int->bool)^N^N`]
   RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[TRB_COMPONENT_HOMOMORPHISM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[]);;

let TRD_ADIC_TRACE = prove
 (`!p (R:num->int^N^N).
        (!n. ring_matrix (integer_mod_ring (p EXP n)) (R n)) /\
        (!n i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:N)
                 ==> (R(SUC n))$i$j rem &(p EXP n) = (R n)$i$j)
        ==> ring_matrix_trace (padic_integer_ring p)
             ((lambda i j.
                \m. ring_coset integer_ring
                     (ideal_pow integer_ring
                       (ideal_generated integer_ring {&p}) m)
                     ((R m)$i$j)):(num->int->bool)^N^N) =
            \m. ring_coset integer_ring
                 (ideal_pow integer_ring (ideal_generated integer_ring {&p}) m)
                 (ring_matrix_trace (integer_mod_ring (p EXP m)) (R m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP TRC_PADIC_MATRIX) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[TRD_TRACE_COMPONENT; TRD_ADIC_MATRIX_PROJ] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring (p EXP n)`;
    `quotient_ring integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p:int}) n)`;
    `ring_coset integer_ring
      (ideal_pow integer_ring (ideal_generated integer_ring {&p:int}) n)`;
    `(R:num->int^N^N) n`]
   RING_MATRIX_TRACE_MAP) THEN
  ASM_REWRITE_TAC[TRB_COSET_HOMOMORPHISM]);;

let TRD_ADIC_MATRIX_1 = prove
 (`!p (R:num->int^N^N).
        (!n. R n = ring_matrix_1 (integer_mod_ring (p EXP n)))
        ==> ((lambda i j.
               \m. ring_coset integer_ring
                    (ideal_pow integer_ring
                      (ideal_generated integer_ring {&p}) m)
                    ((R m)$i$j)):(num->int->bool)^N^N) =
            ring_matrix_1 (padic_integer_ring p)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[TRB_MATRIX_EQ_COMPONENTS] THEN
  X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[TRD_ADIC_MATRIX_PROJ] THEN
  REWRITE_TAC[MATCH_MP RING_MATRIX_MAP_1 (SPECL [`p:num`; `n:num`]
                TRB_COSET_HOMOMORPHISM);
              MATCH_MP RING_MATRIX_MAP_1 (SPECL [`p:num`; `n:num`]
                TRB_COMPONENT_HOMOMORPHISM)]);;

(* ------------------------------------------------------------------------- *)
(* The representation at good primes q <> p.                                 *)
(* ------------------------------------------------------------------------- *)

let TRD_PRIME_POW = prove
 (`!p q n. prime p /\ prime q /\ ~(q = p)
           ==> ~(p EXP n = 0) /\ ~(q divides p EXP n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(q:num) divides p` MP_TAC THENL
   [MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME]]);;

(* ------------------------------------------------------------------------- *)
(* The l-adic representation at good primes q <> p.                          *)
(* ------------------------------------------------------------------------- *)

let EC_TATE_REP_UNRAMIFIED = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p q P Q.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ prime q /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(q = p) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p (P,Q)
        ==> galois_rep_unramified_at (subfield_generated k {},k) I
             (general_linear_group(padic_integer_ring p))
             (ec_tate_rep
              (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
               ring_of_int k A4,ring_of_int k A6) p (P,Q)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  MAP_EVERY X_GEN_TAC [`v:A->bool`; `m:A->bool`; `g:A->A`] THEN
  STRIP_TAC THEN REWRITE_TAC[ec_tate_rep] THEN
  MP_TAC(ISPECL
   [`p:num`;
    `\n. ec_galois_rep
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int k A6) (p EXP n)
          ((P:num->(A#A)option) n,(Q:num->(A#A)option) n) (g:A->A)`]
   TRD_ADIC_MATRIX_1) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `n:num` THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o CONJUNCT1 o
    GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`p:num`; `q:num`; `n:num`] TRD_PRIME_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`; `q:num`; `p EXP n`;
                 `(P:num->(A#A)option) n`; `(Q:num->(A#A)option) n`]
    EC_GALOIS_REP_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[galois_rep_unramified_at; GENERAL_LINEAR_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[]);;

let EC_TATE_REP_FROBENIUS = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 p q P Q v m f.
        algebraically_closed_field k /\ ring_char k = 0 /\
        galois_extension(subfield_generated k {},k) I /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        prime p /\ prime q /\
        ~(&q divides ec_disc(integer_ring,A1,A2,A3,A4,A6)) /\
        ~(q = p) /\
        ec_tate_bases (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                      ring_of_int k A4,ring_of_int k A6) p (P,Q) /\
        valuation_lies_over k (v,m) q /\
        is_frobenius_at (subfield_generated k {},k) I (v,m) q f
        ==> ring_matrix_trace (padic_integer_ring p)
              (ec_tate_rep
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p (P,Q) f) =
            padic_integer_map p
              (&q + &1 -
               &(CARD(ec_curve
                        (integer_mod_ring q,A1 rem &q,A2 rem &q,A3 rem &q,
                         A4 rem &q,A6 rem &q)))) /\
            ring_matrix_det (padic_integer_ring p)
              (ec_tate_rep
               (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                ring_of_int k A4,ring_of_int k A6) p (P,Q) f) =
            padic_integer_map p (&q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`;
                 `A6:int`] GXB_QBAR_CURVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f:A->A) IN group_carrier(galois_group(subfield_generated k {},k)
                                          I)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `is_frobenius_at (subfield_generated k {},k) I (v,m) q
                      (f:A->A)` THEN
    SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_tate_bases]) THEN
  MP_TAC(GEN `n:num` (ISPECL [`p:num`; `q:num`; `n:num`] TRD_PRIME_POW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(GEN `n:num`
   (ISPECL [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
            `q:num`; `p EXP n`;
            `(P:num->(A#A)option) n`; `(Q:num->(A#A)option) n`;
            `v:A->bool`; `m:A->bool`; `f:A->A`]
     EC_GALOIS_REP_FROBENIUS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!n. ring_matrix (integer_mod_ring (p EXP n))
         (ec_galois_rep
           (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
            ring_of_int k A4,ring_of_int k A6) (p EXP n)
            ((P:num->(A#A)option) n,(Q:num->(A#A)option) n) (f:A->A))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`;
                   `p EXP n`; `(P:num->(A#A)option) n`;
                   `(Q:num->(A#A)option) n`]
      EC_GALOIS_REP_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[I_THM] THEN
    REWRITE_TAC[GROUP_HOMOMORPHISM; GENERAL_LINEAR_GROUP; SUBSET;
                FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `f:A->A` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n i j. 1 <= i /\ i <= dimindex(:2) /\ 1 <= j /\ j <= dimindex(:2)
            ==> (ec_galois_rep
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6)
                   (p EXP SUC n)
                   ((P:num->(A#A)option) (SUC n),
                    (Q:num->(A#A)option) (SUC n)) (f:A->A))$i$j
                rem &(p EXP n) =
                (ec_galois_rep
                  (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                   ring_of_int k A4,ring_of_int k A6) (p EXP n)
                   (P n,Q n) f)$i$j`
  ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
                   `I:A->A`; `ring_of_int k A1:A`; `ring_of_int k A2:A`;
                   `ring_of_int k A3:A`; `ring_of_int k A4:A`;
                   `ring_of_int k A6:A`;
                   `p:num`; `P:num->(A#A)option`; `Q:num->(A#A)option`;
                   `f:A->A`; `n:num`; `i:num`; `j:num`]
      EC_GALOIS_REP_COMPATIBLE) THEN
    ASM_REWRITE_TAC[I_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ec_tate_rep] THEN
  MP_TAC(ISPECL
   [`p:num`;
    `\n. ec_galois_rep
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int k A6) (p EXP n)
          ((P:num->(A#A)option) n,(Q:num->(A#A)option) n) (f:A->A)`]
   TRD_ADIC_TRACE) THEN
  MP_TAC(ISPECL
   [`p:num`;
    `\n. ec_galois_rep
          (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
           ring_of_int k A4,ring_of_int k A6) (p EXP n)
          ((P:num->(A#A)option) n,(Q:num->(A#A)option) n) (f:A->A)`]
   TRC_PADIC_MATRIX_DET) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[TRD_PADIC_MAP_REM]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ectaterep_iface;;
type_invention_error := ellport_ectaterep_tie;;
