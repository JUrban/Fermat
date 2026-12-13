(* ========================================================================= *)
(* The central character of a continuous cusp realization is a Hecke         *)
(* character; over the rationals it is a Dirichlet character times the idele *)
(* norm; the scalar law at a real place (Langlands-Tunnell at 3: the input   *)
(* (P3) of FLT/ltcentralchar.ml and the scalar law that the weight one       *)
(* descent of FLT/cuspdescent.ml proves with holomorphy).                    *)
(*                                                                           *)
(* Setting. k is a number field, G = GL2 of the adeles of k, sc x the scalar *)
(* matrix of an adele x, tI the real scalar matrix ring_mat2 (Cx t) (Cx(&0)) *)
(* (Cx(&0)) (Cx t). (f,xi,s) is a smooth cusp realization                    *)
(* (smooth_cusp_realization_at, FLT/cusprealization.ml) of the raw central   *)
(* normalization to_raw_central k (N,a,b) of an eigensystem, at a pins       *)
(* (m,d,z,u,gen,n) with z = all ideles, and f is continuous on G             *)
(* (is_genuine_cusp_realization_at, FLT/archoccurs.ml). The proofs use six   *)
(* clauses only (LTHC_GENUINE_REALIZATION_CLAUSES):                          *)
(*   NZ    f is not 0 at some g in G;                                        *)
(*   INV   f(c ** g) = f g for c in GL2(k);                                  *)
(*   CEN   f(sc x ** g) = xi x * f g for every idele x;                      *)
(*   CONT  f is continuous for general_linear_topology;                      *)
(*   FIN   s is finite;                                                      *)
(*   EIG   f(sc(det(gen P)) ** g) = (b P / N(P)) * f g for the nonzero       *)
(*         primes P outside s.                                               *)
(*                                                                           *)
(* Results.                                                                  *)
(* T1  A Hecke character chi of a number field with                          *)
(*     chi(uniformizer_idele k P) pow n = 1 at all nonzero primes P outside  *)
(*     a finite set has chi x pow n = 1 at every idele x                     *)
(*     (HECKE_CHARACTER_UNIFORMIZER_POW_EQ_1), so it has finite order when   *)
(*     n is not 0 (FINITE_ORDER_HECKE_CHARACTER_UNIFORMIZER_POW; for         *)
(*     rational_field and the primes (p):                                    *)
(*     FINITE_ORDER_HECKE_CHARACTER_RAT_UNIFORMIZER_POW).                    *)
(* T2  Under NZ, INV, CEN and CONT the central character xi is a Hecke       *)
(*     character of k (LTHC_CENTRAL_CHARACTER_HECKE_CHARACTER; for a         *)
(*     realization LTHC_GENUINE_REALIZATION_HECKE_CHARACTER).                *)
(*     Multiplicativity and nonvanishing of xi are not assumed: they follow  *)
(*     from CEN and NZ (LTHC_XI_CENTRAL_MUL).                                *)
(* H2  eta = \x. xi x * inv(Cx(idele_norm k x)) is a Hecke character with    *)
(*     eta(uniformizer_idele k P) = b P off s, and                           *)
(*     det(hecke_generator k P) = uniformizer_idele k P                      *)
(*     (LTHC_HECKE_CHARACTER_OF_REALIZATION, LTHC_HECKE_GENERATOR_DET). If   *)
(*     b P pow n = 1 at almost all P for some n > 0, eta has finite order    *)
(*     (LTHC_FINITE_ORDER_CHARACTER_OF_REALIZATION,                          *)
(*     LTHC_GENUINE_REALIZATION_FINITE_ORDER_CHARACTER,                      *)
(*     LTHC_ARITH_GENUINE_REALIZABLE_FINITE_ORDER_CHARACTER).                *)
(* T3  Over rational_field, if b (p) pow n = 1 at almost all primes p for    *)
(*     some n > 0, there are D > 0 and a Dirichlet character omega modulo D  *)
(*     (dirichlet_character, 100/dirichlet.ml) with b (p) = omega p at       *)
(*     almost all primes p, and, for the same D and omega (T3x),             *)
(*     xi x = dirichlet_idele_char D omega x * Cx(idele_norm rational_field  *)
(*     x) at EVERY idele x (LTHC_DIRICHLET_CHARACTER_OF_REALIZATION,         *)
(*     LTHC_GENUINE_REALIZATION_DIRICHLET_CHARACTER; with the prime subfield *)
(*     of real_ring and lt_rat_prime real_ring p:                            *)
(*     LTHC_GENUINE_REALIZATION_DIRICHLET_CHARACTER_PRIME_SUBFIELD).         *)
(* T4  The scalar law: under the hypothesis of H2 on b, at a real place w,   *)
(*     f(g ** incl(tI)) = Cx t * f g for t > 0 and g in G, incl =            *)
(*     arch_gl_incl_at k w (LTHC_SCALAR_LAW,                                 *)
(*     LTHC_GENUINE_REALIZATION_SCALAR_LAW; for rational_field with the      *)
(*     hypothesis of T3: LTHC_RAT_GENUINE_REALIZATION_SCALAR_LAW, and        *)
(*     LTHC_RAT_GENUINE_REALIZATION_SCALAR_LAW_PRIME_SUBFIELD over the prime *)
(*     subfield of real_ring; with incl(tI) on the left:                     *)
(*     LTHC_SCALAR_LAW_LEFT).                                                *)
(* T5  The hypothesis (P3) of LT_CENTRAL_CHARACTER_OF_RANKIN                 *)
(*     (FLT/ltcentralchar.ml): under its hypotheses on L, e and (N,a,b)      *)
(*     that give the relations at almost all primes, b(lt_rat_prime L p)     *)
(*     pow 6 = 1 at almost all p (LTHC_CENTRAL_VALUE_POW_6); so if a         *)
(*     continuous realization over the prime subfield of real_ring realizes  *)
(*     an eigensystem (Nr,ar,br) with br(lt_rat_prime real_ring p) =         *)
(*     b(lt_rat_prime L p) at almost all p, then b is at almost all primes   *)
(*     the value of a Dirichlet character (LTHC_P3_OF_REALIZATION; for       *)
(*     (Nr,ar,br) realizable at the general production pins:                 *)
(*     LTHC_P3_OF_ARITH_GENUINE_REALIZABLE).                                 *)
(*                                                                           *)
(* The route.                                                                *)
(* T2: xi is multiplicative and nonvanishing by CEN and NZ; it is 1 on a     *)
(* principal idele because the scalar matrix of an element of k is in        *)
(* GL2(k) (INV); it is continuous because xi x = f(sc x ** g0) / f g0 with   *)
(* f g0 not 0, and x |-> sc x is continuous from the ideles to GL_N of the   *)
(* adeles (CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR: the entries of sc x and  *)
(* of its inverse sc(inv x) are continuous, the inverse by the topological   *)
(* group of the ideles), as is right multiplication by g0.                   *)
(* T1: chi is unramified outside a finite set; at an unramified P the local  *)
(* character of chi at t is chi(uniformizer_idele k P) to the power the      *)
(* valuation of t (HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS of              *)
(* FLT/heckechar.ml at the local idele of t), so the local characters of     *)
(* \x. chi x pow n are trivial outside a finite set, and such a Hecke        *)
(* character is 1 (HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1, by weak       *)
(* approximation). No modulus is needed, and the statement holds for every   *)
(* number field.                                                             *)
(* T3: eta has finite order by T1, so it is dirichlet_idele_char D omega     *)
(* (FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR of FLT/dirichletidele.ml),       *)
(* which is T3x; at det(hecke_generator (p)) the value of that character     *)
(* times the norm is omega p / p                                             *)
(* (DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR) and xi is b (p) / p.  *)
(* T4: f(g ** incl(tI)) = xi(y) * f g for the idele y with t at w and 1      *)
(* elsewhere (ARCH_SCALAR_XI_LAW of FLT/cuspdescent.ml); eta y is the        *)
(* archimedean local character of eta at t, which is 1 because eta has       *)
(* finite order n and t is an n-th power                                     *)
(* (FINITE_ORDER_HECKE_ARCH_CHARACTER_POS), and the norm of y is t           *)
(* (IDELE_NORM_REAL_ARCH_IDELE).                                             *)
(* T5: LTCC_RELATIONS and LTCC_PRIME_FACTS of FLT/ltcentralchar.ml at a      *)
(* prime of L over p give b pow 2 = 1 or b pow 3 = 1; then T3.               *)
(*                                                                           *)
(* The first four sections have the general lemmas (scalar matrices, Hecke   *)
(* characters, the ideles at an infinite place, the primes of                *)
(* rational_field); they do not mention realizations. Four local lemmas are  *)
(* proved again, since local lemmas cannot be used by name:                  *)
(* RING_MATRIX_SCALAR_INV, LTHC_XI_CENTRAL_MUL and LTHC_XI_UNIFORMIZER_IDELE *)
(* (RING_MATRIX_INV_SCALAR, XI_CENTRAL_MUL and XI_SCALAR_EIGEN, local in     *)
(* FLT/cuspdescent.ml) and LTHC_HECKE_GENERATOR_DET                          *)
(* (HECKE_GENERATOR_DET_UNIFORMIZER, local there and in                      *)
(* FLT/cuspheckedescent.ml; lemma_hdet in FLT/dirichletidele.ml).            *)
(*                                                                           *)
(* No new definitions. The file sets its own numeral priorities after the    *)
(* needs lines and restores the interface at the end.                        *)
(* ========================================================================= *)
(* Pruned for this repository: 28 of the 37 theorems of this file are kept.  *)

needs "FLT/ltcentralchar.ml";;
needs "FLT/archoccurs.ml";;

let ltheckechar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* General lemmas: scalar matrices.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inverse of a scalar matrix (a copy of the local lemma                 *)
(* RING_MATRIX_INV_SCALAR of FLT/cuspdescent.ml).                            *)
(* ------------------------------------------------------------------------- *)

let RING_MATRIX_SCALAR_INV = prove
 (`!(r:A ring) c.
        ring_unit r c
        ==> ring_matrix_inv r (ring_matrix_scalar r c:A^N^N) =
            ring_matrix_scalar r (ring_inv r c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`general_linear_group r:(A^N^N)group`;
                 `ring_matrix_scalar r c:A^N^N`;
                 `ring_matrix_scalar r (ring_inv r c):A^N^N`]
    GROUP_RINV_EQ) THEN
  ASM_SIMP_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR; RING_UNIT_INV] THEN
  REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MATRIX_SCALAR_MUL; RING_UNIT_IN_CARRIER; RING_UNIT_INV;
               RING_MUL_LINV; RING_MATRIX_SCALAR_1]);;

(* ------------------------------------------------------------------------- *)
(* Scalar matrices depend continuously on the scalar, for the topology of    *)
(* GL_N(r) of FLT/gltopology.ml: if h and \x. ring_inv r (h x) are           *)
(* continuous into r, then \x. ring_matrix_scalar r (h x) is continuous into *)
(* GL_N(r).                                                                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_RING_MATRIX_SCALAR = prove
 (`!(r:A ring) (top:A topology) (top':B topology) (h:B->A).
        topspace top = ring_carrier r /\
        (!x. x IN topspace top' ==> ring_unit r (h x)) /\
        continuous_map (top',top) h /\
        continuous_map (top',top) (\x. ring_inv r (h x))
        ==> continuous_map (top',general_linear_topology r top)
              (\x. ring_matrix_scalar r (h x):A^N^N)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_GENERAL_LINEAR_TOPOLOGY;
               IN_GENERAL_LINEAR_GROUP_SCALAR] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MATRIX_SCALAR_COMPONENT] THEN
    ASM_CASES_TAC `i:num = j` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0; ETA_AX];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC
     `\x:B. if (i:num) = j then ring_inv r ((h:B->A) x) else ring_0 r` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[RING_MATRIX_SCALAR_INV; RING_MATRIX_SCALAR_COMPONENT];
      ASM_CASES_TAC `i:num = j` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; RING_0]]]);;

(* ------------------------------------------------------------------------- *)
(* x |-> ring_matrix_scalar (adele_ring k) x is continuous from the ideles   *)
(* of a number field to GL_N of its adeles.                                  *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR = prove
 (`!k:A ring.
        number_field k
        ==> continuous_map
             (idele_topology k,
              general_linear_topology (adele_ring k) (adele_topology k))
             (ring_matrix_scalar (adele_ring k):
              ((A->complex)->complex)#
              ((A->bool)->(num->A->bool)#(num->A->bool)->bool)
              ->(((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^N^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`;
    `idele_topology (k:A ring)`;
    `\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool). x`]
   CONTINUOUS_MAP_RING_MATRIX_SCALAR) THEN
  ASM_SIMP_TAC[TOPSPACE_ADELE_TOPOLOGY; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               CONTINUOUS_MAP_IDELE_INCLUSION; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN
   `ring_inv (adele_ring (k:A ring)) =
    (\x. x) o group_inv (unit_group(adele_ring k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `idele_topology (k:A ring)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_INCLUSION] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_GROUP_IDELES) THEN
  SIMP_TAC[topological_group]);;

(* ========================================================================= *)
(* General lemmas: Hecke characters. The idele norm, powers, and T1: a Hecke *)
(* character whose values at almost all uniformizer ideles are n-th roots of *)
(* unity has n-th power 1.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The idele norm is a Hecke character.                                      *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_IDELE_NORM = prove
 (`!k:A ring.
        number_field k ==> hecke_character k (\x. Cx(idele_norm k x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM; principal_ideles;
              FORALL_IN_IMAGE; GSYM CX_MUL; CX_INJ] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`]
     IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[IDELE_NORM_MUL];
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC IDELE_NORM_ADELE_MAP THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* Powers of a Hecke character are Hecke characters.                         *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_POW = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) n.
        hecke_character k chi ==> hecke_character k (\x. chi x pow n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HECKE_CHARACTER] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_POW_EQ_0; COMPLEX_POW_MUL; COMPLEX_POW_ONE;
               CONTINUOUS_MAP_COMPLEX_POW]);;

(* ------------------------------------------------------------------------- *)
(* At a prime P where the Hecke character chi is unramified, the local       *)
(* character at t is chi(uniformizer_idele k P) to the power the valuation   *)
(* of t (HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS at the idele with t at P  *)
(* and 1 elsewhere); so its n-th power is 1 when that of                     *)
(* chi(uniformizer_idele k P) is. (FLT/semilocal_ideles.ml, outside the      *)
(* needs of this file, has the formula as                                    *)
(* HECKE_LOCAL_CHARACTER_UNIFORMIZER_ZPOW.)                                  *)
(* ------------------------------------------------------------------------- *)

let HECKE_LOCAL_CHARACTER_UNRAMIFIED_POW = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    P t n.
        number_field k /\ hecke_character k chi /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        hecke_unramified_at k chi P /\
        ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                  t /\
        chi(uniformizer_idele k P) pow n = Cx(&1)
        ==> hecke_local_character k chi P t pow n = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  ABBREV_TAC
   `s1 = {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
              ~(Q = {ring_0 k}) /\ ~hecke_unramified_at k chi Q}` THEN
  SUBGOAL_THEN `FINITE(s1:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN MATCH_MP_TAC HECKE_CHARACTER_FINITELY_RAMIFIED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((P:A->bool) IN s1)` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[hecke_local_character] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `s1:(A->bool)->bool`; `{P:A->bool}`;
    `(ring_1(infinite_adele_ring (k:A ring)),
      RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                       ~(Q = {ring_0 k})}
       (\Q. if Q = P then t:(num->A->bool)#(num->A->bool)->bool
            else ring_1(fraction_ring(adic_completion_ring
                                      (ring_of_integers k) Q))))`]
   HECKE_CHARACTER_FACTOR_UNIFORMIZER_POWERS) THEN
  ASM_REWRITE_TAC[FINITE_SING; CPRODUCT_SING] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `~((P:A->bool) IN s1)` THEN SET_TAC[];
      EXPAND_TAC "s1" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`; `{P:A->bool}`; `ring_1(infinite_adele_ring (k:A ring))`;
        `\Q:A->bool. (t:(num->A->bool)#(num->A->bool)->bool)`]
       UNIT_IDELES_OUTSIDE_PRESCRIBED) THEN
      ASM_REWRITE_TAC[FINITE_SING; IN_SING; RING_UNIT_1] THEN
      ANTS_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(SET_RULE
       `(s:Z->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
      MATCH_MP_TAC UNIT_IDELES_OUTSIDE_MONO THEN SET_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(ring_1(infinite_adele_ring (k:A ring)),
     RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                      ~(Q = {ring_0 k})}
      (\Q. if Q IN s1
           then RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                 ~(Q = {ring_0 k})}
                 (\Q. if Q = P then t:(num->A->bool)#(num->A->bool)->bool
                      else ring_1(fraction_ring(adic_completion_ring
                                                (ring_of_integers k) Q))) Q
           else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))) =
    ring_1(adele_ring k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[adele_ring; PROD_RING; FINITE_ADELE_RING; PAIR_EQ;
                CONJUNCT1 RING_OF_INTEGERS; RESTRICTION_EXTENSION;
                IN_ELIM_THM] THEN
    X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[UNIT_GROUP; UNIT_GROUP_COMPLEX_RING] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID] THEN
  REWRITE_TAC[group_zpow; UNIT_GROUP_POW; COMPLEX_RING_POW;
              UNIT_GROUP_COMPLEX_RING] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_POW_INV; COMPLEX_POW_POW] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
  ASM_REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_INV_1]);;

(* ------------------------------------------------------------------------- *)
(* T1. If chi(uniformizer_idele k P) pow n = 1 at the nonzero primes P       *)
(* outside a finite set, then chi x pow n = 1 at every idele x: the local    *)
(* characters of \x. chi x pow n are trivial outside a finite set            *)
(* (HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1). Any number field, any n.    *)
(* ------------------------------------------------------------------------- *)

let HECKE_CHARACTER_UNIFORMIZER_POW_EQ_1 = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) n s.
        number_field k /\ hecke_character k chi /\ FINITE s /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> chi(uniformizer_idele k P) pow n = Cx(&1))
        ==> !x. ring_unit (adele_ring k) x ==> chi x pow n = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [hecke_character]) THEN
  ABBREV_TAC
   `s1 = {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
              ~(Q = {ring_0 k}) /\ ~hecke_unramified_at k chi Q}` THEN
  SUBGOAL_THEN `FINITE(s1:(A->bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s1" THEN MATCH_MP_TAC HECKE_CHARACTER_FINITELY_RAMIFIED THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
       (chi x:complex) pow n`;
    `s UNION s1:(A->bool)->bool`]
   HECKE_CHARACTER_LOCAL_TRIVIAL_OUTSIDE_EQ_1) THEN
  ASM_SIMP_TAC[HECKE_CHARACTER_POW; FINITE_UNION] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`P:A->bool`; `t:(num->A->bool)#(num->A->bool)->bool`] THEN
  REWRITE_TAC[IN_UNION; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `hecke_local_character (k:A ring) (\x. chi x pow n) P t =
    hecke_local_character k chi P t pow n`
  SUBST1_TAC THENL [REWRITE_TAC[hecke_local_character]; ALL_TAC] THEN
  MATCH_MP_TAC HECKE_LOCAL_CHARACTER_UNRAMIFIED_POW THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~((P:A->bool) IN s1)` THEN EXPAND_TAC "s1" THEN
  ASM_REWRITE_TAC[IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* T1 with finite_order_hecke_character (n not 0).                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_ORDER_HECKE_CHARACTER_UNIFORMIZER_POW = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) n s.
        number_field k /\ hecke_character k chi /\ ~(n = 0) /\ FINITE s /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             ~(P IN s)
             ==> chi(uniformizer_idele k P) pow n = Cx(&1))
        ==> finite_order_hecke_character k chi`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[finite_order_hecke_character] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC HECKE_CHARACTER_UNIFORMIZER_POW_EQ_1 THEN
  EXISTS_TAC `s:(A->bool)->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* General lemmas: the ideles with a real number t at one infinite place     *)
(* (the place of the embedding e, with its conjugate) and 1 elsewhere, the   *)
(* arguments of hecke_arch_character k chi e (Cx t).                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* They are ideles for t not 0, and multiplicative in t.                     *)
(* ------------------------------------------------------------------------- *)

let LTHC_ARCH_IDELE = prove
 (`!(k:A ring) (e:A->complex).
        number_field k /\ e IN complex_embeddings k
        ==> (!t. ~(t = &0)
                 ==> ring_unit (adele_ring k)
                      (RESTRICTION (complex_embeddings k)
                        (\e'. if e' = e then Cx t
                              else if e' = RESTRICTION (ring_carrier k)
                                                       (cnj o e)
                              then cnj(Cx t) else Cx(&1)),
                       ring_1(finite_adele_ring(ring_of_integers k)))) /\
            (!s t. ring_mul (adele_ring k)
                    (RESTRICTION (complex_embeddings k)
                      (\e'. if e' = e then Cx s
                            else if e' = RESTRICTION (ring_carrier k)
                                                     (cnj o e)
                            then cnj(Cx s) else Cx(&1)),
                     ring_1(finite_adele_ring(ring_of_integers k)))
                    (RESTRICTION (complex_embeddings k)
                      (\e'. if e' = e then Cx t
                            else if e' = RESTRICTION (ring_carrier k)
                                                     (cnj o e)
                            then cnj(Cx t) else Cx(&1)),
                     ring_1(finite_adele_ring(ring_of_integers k))) =
                   (RESTRICTION (complex_embeddings k)
                      (\e'. if e' = e then Cx(s * t)
                            else if e' = RESTRICTION (ring_carrier k)
                                                     (cnj o e)
                            then cnj(Cx(s * t)) else Cx(&1)),
                    ring_1(finite_adele_ring(ring_of_integers k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    REWRITE_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
                RING_UNIT_INFINITE_ADELE_RING; INFINITE_ADELE_RING;
                IN_ELIM_THM; RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV;
                CNJ_CX] THEN
    CONJ_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[RESTRICTION; COMPLEX_EMBEDDINGS_CNJ] THEN
      SUBGOAL_THEN
       `(RESTRICTION (ring_carrier (k:A ring)) (cnj o g) = e <=>
         g = RESTRICTION (ring_carrier k) (cnj o e)) /\
        (RESTRICTION (ring_carrier k) (cnj o g) =
         RESTRICTION (ring_carrier k) (cnj o e) <=> g = e)`
       (fun th -> REWRITE_TAC[th])
      THENL [ASM_MESON_TAC[COMPLEX_EMBEDDINGS_CNJ_CNJ]; ALL_TAC] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CNJ_CX]);
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[CX_INJ]) THEN
      REAL_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`s:real`; `t:real`] THEN
    REWRITE_TAC[adele_ring; PROD_RING; INFINITE_ADELE_RING; PAIR_EQ;
                RESTRICTION_EXTENSION] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[RESTRICTION] THEN
      REPEAT(COND_CASES_TAC THEN
             ASM_REWRITE_TAC[CX_MUL; CNJ_CX; COMPLEX_MUL_LID]);
      SIMP_TAC[RING_MUL_LID; RING_1]]]);;

(* ------------------------------------------------------------------------- *)
(* A Hecke character of finite order is 1 on them for t > 0 (t is an n-th    *)
(* power): its archimedean local characters are trivial on the positive      *)
(* reals.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ORDER_HECKE_ARCH_CHARACTER_POS = prove
 (`!(k:A ring)
    (chi:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    e t.
        number_field k /\ finite_order_hecke_character k chi /\
        e IN complex_embeddings k /\ &0 < t
        ==> hecke_arch_character k chi e (Cx t) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[finite_order_hecke_character; HECKE_CHARACTER; UNIT_GROUP;
              IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "mul")
        ASSUME_TAC))
     (X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ord"))))
   STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`] LTHC_ARCH_IDELE) THEN
  ASM_REWRITE_TAC[hecke_arch_character] THEN
  SUBGOAL_THEN
   `?y. !t. y t =
            (RESTRICTION (complex_embeddings (k:A ring))
              (\e'. if e' = e then Cx t
                    else if e' = RESTRICTION (ring_carrier k) (cnj o e)
                    then cnj(Cx t) else Cx(&1)),
             ring_1(finite_adele_ring(ring_of_integers k)))`
  (X_CHOOSE_THEN
    `y:real->((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`
    (fun th -> REWRITE_TAC[GSYM th]))
  THENL
   [EXISTS_TAC
     `\t. (RESTRICTION (complex_embeddings (k:A ring))
            (\e'. if e' = e then Cx t
                  else if e' = RESTRICTION (ring_carrier k) (cnj o e)
                  then cnj(Cx t) else Cx(&1)),
           ring_1(finite_adele_ring(ring_of_integers k)))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "unit") (LABEL_TAC "ymul")) THEN
  SUBGOAL_THEN
   `!m (r:real).
          ~(r = &0)
          ==> (chi:((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              (y(r pow m)) = chi(y r) pow m`
  (LABEL_TAC "pow") THENL
   [INDUCT_TAC THEN REWRITE_TAC[real_pow; complex_pow] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THENL
     [SUBGOAL_THEN
       `ring_unit (adele_ring (k:A ring))
         ((y:real->((A->complex)->complex)#
                   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (&1))`
      ASSUME_TAC THENL
       [USE_THEN "unit" MATCH_MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "mul" (MP_TAC o SPECL
       [`(y:real->((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (&1)`;
        `(y:real->((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (&1)`])
      THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "ymul" (fun th -> REWRITE_TAC[th; REAL_MUL_LID]) THEN
      USE_THEN "nz" (MP_TAC o SPEC
       `(y:real->((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (&1)`)
      THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC COMPLEX_FIELD];
      USE_THEN "ymul" (fun th -> REWRITE_TAC[GSYM th]) THEN
      USE_THEN "mul" (MP_TAC o SPECL
       [`(y:real->((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) r`;
        `(y:real->((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
         (r pow m)`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN USE_THEN "unit" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[REAL_POW_EQ_0];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `r = exp(log t / &n)` THEN
  SUBGOAL_THEN `(r:real) pow n = t /\ ~(r = &0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_NZ] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ; EXP_LOG];
    ALL_TAC] THEN
  USE_THEN "pow" (MP_TAC o SPECL [`n:num`; `r:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "ord" MATCH_MP_TAC THEN USE_THEN "unit" MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* At a real embedding the idele norm of that idele is abs t.                *)
(* ------------------------------------------------------------------------- *)

let IDELE_NORM_REAL_ARCH_IDELE = prove
 (`!(k:A ring) (e:A->complex) t.
        number_field k /\ e IN real_embeddings k
        ==> idele_norm k
             (RESTRICTION (complex_embeddings k)
               (\e'. if e' = e then Cx t
                     else if e' = RESTRICTION (ring_carrier k) (cnj o e)
                     then cnj(Cx t) else Cx(&1)),
              ring_1(finite_adele_ring(ring_of_integers k))) = abs t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[idele_norm; infinite_idele_norm] THEN
  SUBGOAL_THEN
   `finite_idele_norm (ring_of_integers k)
      (ring_1(finite_adele_ring(ring_of_integers (k:A ring)))) = &1`
  SUBST1_TAC THENL
   [MATCH_MP_TAC FINITE_IDELE_NORM_INTEGRAL_UNITS THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
    MP_TAC(ISPEC
     `subring_generated (finite_adele_ring(ring_of_integers (k:A ring)))
                        (integral_finite_adeles(ring_of_integers k))`
     RING_UNIT_1) THEN
    REWRITE_TAC[SUBRING_GENERATED];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_RID] THEN
  TRANS_TAC EQ_TRANS
   `product (complex_embeddings (k:A ring))
            (\g. if g = e then abs t else &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM];
    ASM_REWRITE_TAC[PRODUCT_DELTA]]);;

(* ========================================================================= *)
(* General lemmas: the primes of rational_field. The norm of the ideal (n),  *)
(* the prime ideals (p), "almost all primes p" and "almost all prime         *)
(* ideals", and T1 for rational_field with the primes (p).                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The ideal (n) of the integers of rational_field has norm n.               *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_RATIONAL_FIELD_IDEAL_NORM = prove
 (`!n. ~(n = 0)
       ==> ideal_norm (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&n}) = n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`real_ring`; `&n:int`] PRIME_SUBFIELD_IDEAL_NORM_INTEGER) THEN
  ASM_REWRITE_TAC[FIELD_REAL_RING; REAL_RING_CHAR; INT_OF_NUM_EQ;
                  GSYM RATIONAL_FIELD_PRIME_SUBFIELD_EQ; REAL_RING_OF_INT;
                  int_of_num_th; INT_ABS_NUM; NUM_OF_INT_OF_NUM]);;

(* ------------------------------------------------------------------------- *)
(* (p) is a nonzero prime ideal of norm p.                                   *)
(* ------------------------------------------------------------------------- *)

let LTHC_RAT_PRIME_IDEAL = prove
 (`!p. prime p
       ==> prime_ideal (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) /\
           ~(ideal_generated (ring_of_integers rational_field) {&p} =
             {ring_0 rational_field}) /\
           ideal_norm (ring_of_integers rational_field)
             (ideal_generated (ring_of_integers rational_field) {&p}) = p`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [MP_TAC(SPEC `ideal_generated (ring_of_integers rational_field) {&p:real}`
      RAT_IDELE_PRIME_IDEALS) THEN
    REWRITE_TAC[RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RING_OF_INTEGERS_RATIONAL_FIELD_IDEAL_NORM THEN
    ASM_MESON_TAC[PRIME_0]]);;

(* ------------------------------------------------------------------------- *)
(* A property of (p) for almost all primes p holds for almost all nonzero    *)
(* prime ideals (RAT_IDELE_PRIME_IDEALS of FLT/ratidele.ml).                 *)
(* ------------------------------------------------------------------------- *)

let LTHC_RAT_PRIMES_COFINITE = prove
 (`!(R:(real->bool)->bool) t.
        FINITE t /\
        (!p. prime p /\ ~(p IN t)
             ==> R(ideal_generated (ring_of_integers rational_field) {&p}))
        ==> ?t'. FINITE t' /\
                 !P. prime_ideal (ring_of_integers rational_field) P /\
                     ~(P = {ring_0 rational_field}) /\ ~(P IN t')
                     ==> R P`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `IMAGE (\p. ideal_generated (ring_of_integers rational_field) {&p})
          (t:num->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN
  X_GEN_TAC `P:real->bool` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(SPEC `P:real->bool` RAT_IDELE_PRIME_IDEALS) THEN
  ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* T2 (H1). The central character of a continuous automorphic function that  *)
(* is not 0 is a Hecke character.                                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* xi is multiplicative and does not vanish, from NZ and CEN (after the      *)
(* local lemma XI_CENTRAL_MUL of FLT/cuspdescent.ml).                        *)
(* ------------------------------------------------------------------------- *)

let LTHC_XI_CENTRAL_MUL = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))) /\
        (!x g. ring_unit (adele_ring k) x /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) x) g) =
                   xi x * f g)
        ==> xi(ring_1(adele_ring k)) = Cx(&1) /\
            (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                   ==> xi(ring_mul (adele_ring k) x y) = xi x * xi y) /\
            (!x. ring_unit (adele_ring k) x ==> ~(xi x = Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN
     `g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
     STRIP_ASSUME_TAC)
   (fun law ->
  SUBGOAL_THEN
   `ring_matrix (adele_ring (k:A ring))
     (g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `(g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring (k:A ring)))` THEN
    SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (ring_1(adele_ring (k:A ring))) = Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL
     [`ring_1(adele_ring (k:A ring))`;
      `g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] law) THEN
    ASM_SIMP_TAC[RING_UNIT_1; RING_MATRIX_SCALAR_1; RING_MATRIX_MUL_LID] THEN
    UNDISCH_TAC
     `~((f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
        g = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. ring_unit (adele_ring (k:A ring)) x /\ ring_unit (adele_ring k) y
          ==> (xi:((A->complex)->complex)#
                  ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
              (ring_mul (adele_ring k) x y) = xi x * xi y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC
     [`x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_scalar (adele_ring k) y)
        (g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2) IN
      group_carrier(general_linear_group(adele_ring k))`
    ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2
        GENERAL_LINEAR_GROUP)))] THEN
      MATCH_MP_TAC GROUP_MUL THEN
      ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      ALL_TAC] THEN
    MP_TAC(SPECL
     [`ring_mul (adele_ring (k:A ring)) x y`;
      `g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] law) THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; GSYM RING_MATRIX_SCALAR_MUL;
                 RING_UNIT_IN_CARRIER] THEN
    ASM_SIMP_TAC[GSYM RING_MATRIX_MUL_ASSOC; RING_MATRIX_SCALAR;
                 RING_UNIT_IN_CARRIER] THEN
    MP_TAC(SPECL
     [`x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_scalar (adele_ring k) y)
        (g:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)`] law) THEN
    MP_TAC(SPECL
     [`y:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] law) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `~((f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
        g = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC
   `x:((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
    `ring_inv (adele_ring (k:A ring)) x`]) THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_MUL_RINV; RING_UNIT_IN_CARRIER] THEN
  CONV_TAC COMPLEX_RING)));;

(* ------------------------------------------------------------------------- *)
(* T2 from the clauses NZ, INV, CEN and CONT.                                *)
(* ------------------------------------------------------------------------- *)

let LTHC_CENTRAL_CHARACTER_HECKE_CHARACTER = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex).
        number_field k /\
        (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))) /\
        (!c g. c IN group_carrier(general_linear_group k:(A^2^2)group) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) c) g) = f g) /\
        (!x g. ring_unit (adele_ring k) x /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) x) g) =
                   xi x * f g) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f
        ==> hecke_character k xi`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (LABEL_TAC "cen")
     ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`]
   LTHC_XI_CENTRAL_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "cen" ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN
   `g0:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
   STRIP_ASSUME_TAC o check (is_exists o concl)) THEN
  REWRITE_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[principal_ideles; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    USE_THEN "cen" (MP_TAC o SPECL
     [`adele_map (k:A ring) c`;
      `g0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_UNIT_ADELE_MAP]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `adele_ring (k:A ring)`; `adele_map (k:A ring)`; `c:A`]
     (INST_TYPE [`:2`,`:N`] RING_MATRIX_MAP_SCALAR)) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN
      ASM_SIMP_TAC[RING_MONOMORPHISM_ADELE_MAP];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    USE_THEN "inv" (MP_TAC o SPECL
     [`ring_matrix_scalar (k:A ring) c:A^2^2`;
      `g0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_GENERAL_LINEAR_GROUP_SCALAR];
      DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC
     `~((f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
        g0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `\x:((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
      (f:(((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
      (ring_matrix_mul (adele_ring (k:A ring))
        (ring_matrix_scalar (adele_ring k) x) g0) * inv(f g0)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM] THEN
    X_GEN_TAC
     `x:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)` THEN
    DISCH_TAC THEN
    USE_THEN "cen" (MP_TAC o SPECL
     [`x:((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool)`;
      `g0:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    UNDISCH_TAC
     `~((f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
        g0 = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_RMUL THEN
  SUBGOAL_THEN
   `(\x. (f:(((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
         (ring_matrix_mul (adele_ring (k:A ring))
           (ring_matrix_scalar (adele_ring k) x) g0)) =
    f o (\g. group_mul (general_linear_group(adele_ring k)) g g0) o
    ring_matrix_scalar (adele_ring k)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; GENERAL_LINEAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
    ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC
   `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
    ((((A->complex)->complex)#
      ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_RING_MATRIX_SCALAR] THEN
  MP_TAC(ISPECL
   [`general_linear_group(adele_ring (k:A ring)):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)group`;
    `general_linear_topology (adele_ring (k:A ring)) (adele_topology k):
     ((((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2)topology`;
    `g0:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC TOPOLOGICAL_GROUP_GENERAL_LINEAR THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TOPOLOGICAL_RING_ADELE_RING) THEN
    SIMP_TAC[topological_ring];
    SIMP_TAC[HOMEOMORPHIC_IMP_CONTINUOUS_MAP]]);;

(* ------------------------------------------------------------------------- *)
(* The six clauses of a genuine realization of to_raw_central k (N,a,b) at a *)
(* pins with z = all ideles that the proofs use.                             *)
(* ------------------------------------------------------------------------- *)

let LTHC_GENUINE_REALIZATION_CLAUSES = prove
 (`!(k:A ring) m dd u gen nn N a b f xi s.
        is_genuine_cusp_realization_at k
          (m,dd,{x | ring_unit (adele_ring k) x},u,gen,nn)
          (to_raw_central k (N,a,b)) (f,xi,s)
        ==> (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
                 ~(f g = Cx(&0))) /\
            (!c g. c IN group_carrier(general_linear_group k:(A^2^2)group) /\
                   g IN group_carrier(general_linear_group(adele_ring k))
                   ==> f(ring_matrix_mul (adele_ring k)
                          (ring_matrix_map (adele_map k) c) g) = f g) /\
            (!x g. ring_unit (adele_ring k) x /\
                   g IN group_carrier(general_linear_group(adele_ring k))
                   ==> f(ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k) x) g) =
                       xi x * f g) /\
            continuous_map
              (general_linear_topology (adele_ring k) (adele_topology k),
               euclidean) f /\
            FINITE s /\
            (!P g. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN s) /\
                   g IN group_carrier(general_linear_group(adele_ring k))
                   ==> f(ring_matrix_mul (adele_ring k)
                          (ring_matrix_scalar (adele_ring k)
                             (ring_matrix_det (adele_ring k) (gen P))) g) =
                       (inv(Cx(&(ideal_norm (ring_of_integers k) P))) *
                        b P) * f g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[is_genuine_cusp_realization_at; to_raw_central;
              smooth_cusp_realization_at; adelic_cusp_form;
              automorphic_function; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC
   `g:(((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2` THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* H2: eta = xi divided by the idele norm is a Hecke character with          *)
(* eta(det(hecke_generator k P)) = b P off s, of finite order if b P pow n = *)
(* 1 at almost all P.                                                        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* det(hecke_generator k P) = uniformizer_idele k P (a copy of the local     *)
(* lemma HECKE_GENERATOR_DET_UNIFORMIZER of FLT/cuspdescent.ml).             *)
(* ------------------------------------------------------------------------- *)

let LTHC_HECKE_GENERATOR_DET = prove
 (`!(k:A ring) (P:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_matrix_det (adele_ring k) (hecke_generator k P) =
            uniformizer_idele k P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[uniformizer_idele] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM; ring_matrix] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT1) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$1 IN ring_carrier(adele_ring k)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(hecke_generator (k:A ring) P)$1$2 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$1 = ring_0(adele_ring k) /\
    (hecke_generator k P)$2$2 = ring_1(adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
             LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
    REWRITE_TAC[adele_ring; PROD_RING; PAIR_EQ; FINITE_ADELE_RING;
                finite_adele_splice; RESTRICTION_EXTENSION] THEN
    SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [RING_MAT2_EXPAND] THEN
  ASM_SIMP_TAC[RING_MATRIX_DET_MAT2; RING_0; RING_1; RING_MUL_RID;
               RING_MUL_LZERO; RING_SUB_RZERO] THEN
  SIMP_TAC[hecke_generator; finite_gl_embedding; local_gl_embedding;
           LAMBDA_BETA; DIMINDEX_2; ARITH; ring_mat2] THEN
  REWRITE_TAC[PAIR_EQ; finite_adele_splice;
              FINITE_ADELE_RING; RESTRICTION_EXTENSION;
              CONJUNCT1 RING_OF_INTEGERS] THEN
  SIMP_TAC[IN_ELIM_THM; RESTRICTION] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* So uniformizer_idele k P is an idele.                                     *)
(* ------------------------------------------------------------------------- *)

let LTHC_UNIFORMIZER_IDELE_UNIT = prove
 (`!(k:A ring) (P:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ring_unit (adele_ring k) (uniformizer_idele k P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] HECKE_GENERATOR) THEN
  ASM_SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM;
               LTHC_HECKE_GENERATOR_DET]);;

(* ------------------------------------------------------------------------- *)
(* xi(uniformizer_idele k P) = b P / N(P) off s, from NZ, CEN and EIG (after *)
(* the local lemma XI_SCALAR_EIGEN of FLT/cuspdescent.ml).                   *)
(* ------------------------------------------------------------------------- *)

let LTHC_XI_UNIFORMIZER_IDELE = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (b:(A->bool)->complex) (s:(A->bool)->bool) P.
        number_field k /\
        (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))) /\
        (!x g. ring_unit (adele_ring k) x /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) x) g) =
                   xi x * f g) /\
        (!P g. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k)
                         (ring_matrix_det (adele_ring k)
                            (hecke_generator k P))) g) =
                   (inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P) *
                   f g) /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        ~(P IN s)
        ==> xi(uniformizer_idele k P) =
            inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (X_CHOOSE_THEN
     `g:(((A->complex)->complex)#
         ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`
     STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "cen") (CONJUNCTS_THEN2 (LABEL_TAC "eig")
     STRIP_ASSUME_TAC)))) THEN
  REMOVE_THEN "eig" (MP_TAC o SPECL
   [`P:A->bool`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
  REMOVE_THEN "cen" (MP_TAC o SPECL
   [`uniformizer_idele (k:A ring) P`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]) THEN
  ASM_SIMP_TAC[LTHC_UNIFORMIZER_IDELE_UNIT; LTHC_HECKE_GENERATOR_DET] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_EQ_MUL_RCANCEL] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* H2.                                                                       *)
(* ------------------------------------------------------------------------- *)

let LTHC_HECKE_CHARACTER_OF_REALIZATION = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (b:(A->bool)->complex) (s:(A->bool)->bool).
        number_field k /\
        (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))) /\
        (!c g. c IN group_carrier(general_linear_group k:(A^2^2)group) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) c) g) = f g) /\
        (!x g. ring_unit (adele_ring k) x /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) x) g) =
                   xi x * f g) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f /\
        (!P g. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k)
                         (ring_matrix_det (adele_ring k)
                            (hecke_generator k P))) g) =
                   (inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P) *
                   f g)
        ==> hecke_character k (\x. xi x * inv(Cx(idele_norm k x))) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~(P IN s)
                ==> xi(uniformizer_idele k P) *
                    inv(Cx(idele_norm k (uniformizer_idele k P))) = b P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`;
      `xi:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
      `\x:((A->complex)->complex)#
          ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
         inv(Cx(idele_norm (k:A ring) x))`]
     HECKE_CHARACTER_MUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTHC_CENTRAL_CHARACTER_HECKE_CHARACTER THEN
      EXISTS_TAC
       `f:(((A->complex)->complex)#
           ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex` THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`k:A ring`;
        `\x:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool).
           Cx(idele_norm (k:A ring) x)`]
       HECKE_CHARACTER_INV) THEN
      ASM_SIMP_TAC[HECKE_CHARACTER_IDELE_NORM]];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `b:(A->bool)->complex`; `s:(A->bool)->bool`; `P:A->bool`]
   LTHC_XI_UNIFORMIZER_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `uniformizer_idele (k:A ring) P`]
    IDELE_NORM_POS) THEN
  ASM_SIMP_TAC[LTHC_UNIFORMIZER_IDELE_UNIT; IDELE_NORM_UNIFORMIZER_IDELE] THEN
  REWRITE_TAC[REAL_LT_INV_EQ; CX_INV; COMPLEX_INV_INV] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `~(Cx(&(ideal_norm (ring_of_integers (k:A ring)) P)) = Cx(&0))`
  MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* H2 with T1: eta has finite order.                                         *)
(* ------------------------------------------------------------------------- *)

let LTHC_FINITE_ORDER_CHARACTER_OF_REALIZATION = prove
 (`!(k:A ring)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (b:(A->bool)->complex) (s:(A->bool)->bool).
        number_field k /\
        (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))) /\
        (!c g. c IN group_carrier(general_linear_group k:(A^2^2)group) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) c) g) = f g) /\
        (!x g. ring_unit (adele_ring k) x /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) x) g) =
                   xi x * f g) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f /\
        FINITE s /\
        (!P g. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k)
                         (ring_matrix_det (adele_ring k)
                            (hecke_generator k P))) g) =
                   (inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P) *
                   f g) /\
        (?n t. ~(n = 0) /\ FINITE t /\
               !P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN t)
                   ==> b P pow n = Cx(&1))
        ==> finite_order_hecke_character k
              (\x. xi x * inv(Cx(idele_norm k x))) /\
            !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                ~(P IN s)
                ==> xi(uniformizer_idele k P) *
                    inv(Cx(idele_norm k (uniformizer_idele k P))) = b P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "inv") (CONJUNCTS_THEN2 (LABEL_TAC "cen")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "eig")
         (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `t:(A->bool)->bool`
           (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
             (LABEL_TAC "pow")))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `b:(A->bool)->complex`; `s:(A->bool)->bool`]
   LTHC_HECKE_CHARACTER_OF_REALIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "etab"))] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "etab" ACCEPT_TAC] THEN
  MATCH_MP_TAC FINITE_ORDER_HECKE_CHARACTER_UNIFORMIZER_POW THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `s UNION t:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
  X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  USE_THEN "etab" (MP_TAC o SPEC `P:A->bool`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pow" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* T3 with T3x. Over rational_field xi is a Dirichlet character times the    *)
(* idele norm, and b (p) is the value of that character at almost all p.     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* T3 and T3x from the clauses.                                              *)
(* ------------------------------------------------------------------------- *)

let LTHC_DIRICHLET_CHARACTER_OF_REALIZATION = prove
 (`!(f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex)
    (xi:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex)
    (b:(real->bool)->complex) (s:(real->bool)->bool).
        (?g. g IN group_carrier
                   (general_linear_group(adele_ring rational_field)) /\
             ~(f g = Cx(&0))) /\
        (!c g. c IN group_carrier
                     (general_linear_group rational_field:(real^2^2)group) /\
               g IN group_carrier
                     (general_linear_group(adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field)
                      (ring_matrix_map (adele_map rational_field) c) g) =
                   f g) /\
        (!x g. ring_unit (adele_ring rational_field) x /\
               g IN group_carrier
                     (general_linear_group(adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field)
                      (ring_matrix_scalar (adele_ring rational_field) x) g) =
                   xi x * f g) /\
        continuous_map
          (general_linear_topology (adele_ring rational_field)
             (adele_topology rational_field),
           euclidean) f /\
        FINITE s /\
        (!P g. prime_ideal (ring_of_integers rational_field) P /\
               ~(P = {ring_0 rational_field}) /\ ~(P IN s) /\
               g IN group_carrier
                     (general_linear_group(adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field)
                      (ring_matrix_scalar (adele_ring rational_field)
                         (ring_matrix_det (adele_ring rational_field)
                            (hecke_generator rational_field P))) g) =
                   (inv(Cx(&(ideal_norm (ring_of_integers rational_field)
                                        P))) * b P) * f g) /\
        (?n t. ~(n = 0) /\ FINITE t /\
               !p. prime p /\ ~(p IN t)
                   ==> b(ideal_generated (ring_of_integers rational_field)
                                         {&p}) pow n = Cx(&1))
        ==> ?D omega t.
              ~(D = 0) /\ dirichlet_character D omega /\ FINITE t /\
              (!p. prime p /\ ~(p IN t)
                   ==> b(ideal_generated (ring_of_integers rational_field)
                                         {&p}) = omega p) /\
              (!x. ring_unit (adele_ring rational_field) x
                   ==> xi x =
                       dirichlet_idele_char D omega x *
                       Cx(idele_norm rational_field x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
   (CONJUNCTS_THEN2 (LABEL_TAC "cen") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eig")
       (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `t:num->bool`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "pow"))))))))))) THEN
  ASSUME_TAC NUMBER_FIELD_RATIONAL_FIELD_COMPAT THEN
  MP_TAC(ISPECL
   [`\P. (b:(real->bool)->complex) P pow n = Cx(&1)`; `t:num->bool`]
   LTHC_RAT_PRIMES_COFINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':(real->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`rational_field`;
    `f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex`;
    `xi:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
    `b:(real->bool)->complex`; `s:(real->bool)->bool`]
   LTHC_FINITE_ORDER_CHARACTER_OF_REALIZATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `t':(real->bool)->bool`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP FINITE_ORDER_HECKE_DIRICHLET_IDELE_CHAR) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num` (X_CHOOSE_THEN `c:num->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dic"))))) THEN
  SUBGOAL_THEN
   `!x. ring_unit (adele_ring rational_field) x
        ==> (xi:((real->complex)->complex)#
                ((real->bool)->(num->real->bool)#(num->real->bool)->bool)
                ->complex) x =
            dirichlet_idele_char D c x * Cx(idele_norm rational_field x)`
  (LABEL_TAC "t3x") THENL
   [X_GEN_TAC
     `x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)` THEN
    DISCH_TAC THEN
    USE_THEN "dic" (MP_TAC o SPEC
     `x:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`rational_field`;
      `x:((real->complex)->complex)#
         ((real->bool)->(num->real->bool)#(num->real->bool)->bool)`]
     IDELE_NORM_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(Cx(idele_norm rational_field x) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD];
    REMOVE_THEN "dic" (K ALL_TAC)] THEN
  MAP_EVERY EXISTS_TAC
   [`D:num`; `c:num->complex`;
    `{p | p divides D} UNION
     IMAGE (ideal_norm (ring_of_integers rational_field))
           (s:(real->bool)->bool)`] THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_DIVISORS] THEN
  X_GEN_TAC `p:num` THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LTHC_RAT_PRIME_IDEAL) THEN
  ABBREV_TAC
   `P = ideal_generated (ring_of_integers rational_field) {&p:real}` THEN
  SUBGOAL_THEN `~((P:real->bool) IN s)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `P:real->bool` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`rational_field`;
    `f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex`;
    `xi:((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool)->complex`;
    `b:(real->bool)->complex`; `s:(real->bool)->bool`; `P:real->bool`]
   LTHC_XI_UNIFORMIZER_IDELE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]] THEN
  USE_THEN "t3x" (MP_TAC o SPEC `uniformizer_idele rational_field P`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LTHC_UNIFORMIZER_IDELE_UNIT]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`D:num`; `c:num->complex`; `p:num`]
    DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR) THEN
  ASM_SIMP_TAC[LTHC_HECKE_GENERATOR_DET] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_SMT_TAC[PRIME_0];
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* T3 and T3x for a genuine realization over rational_field.                 *)
(* ------------------------------------------------------------------------- *)

let LTHC_GENUINE_REALIZATION_DIRICHLET_CHARACTER = prove
 (`!m dd u nn N a b f xi s.
        is_genuine_cusp_realization_at rational_field
          (m,dd,{x | ring_unit (adele_ring rational_field) x},u,
           hecke_generator rational_field,nn)
          (to_raw_central rational_field (N,a,b)) (f,xi,s) /\
        (?n t. ~(n = 0) /\ FINITE t /\
               !p. prime p /\ ~(p IN t)
                   ==> b(ideal_generated (ring_of_integers rational_field)
                                         {&p}) pow n = Cx(&1))
        ==> ?D omega t.
              ~(D = 0) /\ dirichlet_character D omega /\ FINITE t /\
              (!p. prime p /\ ~(p IN t)
                   ==> b(ideal_generated (ring_of_integers rational_field)
                                         {&p}) = omega p) /\
              (!x. ring_unit (adele_ring rational_field) x
                   ==> xi x =
                       dirichlet_idele_char D omega x *
                       Cx(idele_norm rational_field x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MAP_EVERY ASSUME_TAC o CONJUNCTS o
    MATCH_MP LTHC_GENUINE_REALIZATION_CLAUSES) ASSUME_TAC) THEN
  MATCH_MP_TAC LTHC_DIRICHLET_CHARACTER_OF_REALIZATION THEN
  MAP_EVERY EXISTS_TAC
   [`f:(((real->complex)->complex)#
        ((real->bool)->(num->real->bool)#(num->real->bool)->bool))^2^2
       ->complex`;
    `s:(real->bool)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* T4. The scalar law at a real place w: for t > 0 and g in G, f(g **        *)
(* incl(tI)) = Cx t * f g, with incl = arch_gl_incl_at k w and tI =          *)
(* ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t).                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* T4 from the clauses, for a number field with a real place w.              *)
(* ------------------------------------------------------------------------- *)

let LTHC_SCALAR_LAW = prove
 (`!(k:A ring) (w:A->real)
    (f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex)
    (xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex)
    (b:(A->bool)->complex) (s:(A->bool)->bool).
        number_field k /\ w IN real_infinite_places k /\
        (?g. g IN group_carrier(general_linear_group(adele_ring k)) /\
             ~(f g = Cx(&0))) /\
        (!c g. c IN group_carrier(general_linear_group k:(A^2^2)group) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_map (adele_map k) c) g) = f g) /\
        (!x g. ring_unit (adele_ring k) x /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k) x) g) =
                   xi x * f g) /\
        continuous_map
          (general_linear_topology (adele_ring k) (adele_topology k),
           euclidean) f /\
        FINITE s /\
        (!P g. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN s) /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k)
                      (ring_matrix_scalar (adele_ring k)
                         (ring_matrix_det (adele_ring k)
                            (hecke_generator k P))) g) =
                   (inv(Cx(&(ideal_norm (ring_of_integers k) P))) * b P) *
                   f g) /\
        (?n t. ~(n = 0) /\ FINITE t /\
               !P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN t)
                   ==> b P pow n = Cx(&1))
        ==> !t g. &0 < t /\
                  g IN group_carrier(general_linear_group(adele_ring k))
                  ==> f(ring_matrix_mul (adele_ring k) g
                         (arch_gl_incl_at k w
                           (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                      Cx t * f g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> MP_TAC th THEN MP_TAC th))) THEN
  DISCH_THEN(LABEL_TAC "cen" o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `b:(A->bool)->complex`; `s:(A->bool)->bool`]
   LTHC_FINITE_ORDER_CHARACTER_OF_REALIZATION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MAP_EVERY X_GEN_TAC
   [`t:real`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:A->real`;
    `f:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2->complex`;
    `xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `t:real`;
    `g:(((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2`]
   ARCH_SCALAR_XI_LAW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "cen" ACCEPT_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  ABBREV_TAC `e = infinite_place_embedding (k:A ring) w` THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\x. (xi:((A->complex)->complex)#
             ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex) x *
         inv(Cx(idele_norm (k:A ring) x))`;
    `e:A->complex`; `t:real`]
   FINITE_ORDER_HECKE_ARCH_CHARACTER_POS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(e:A->complex) IN real_embeddings k` THEN
    SIMP_TAC[REAL_EMBEDDINGS_CNJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `e:A->complex`; `t:real`]
    IDELE_NORM_REAL_ARCH_IDELE) THEN
  ASM_REWRITE_TAC[hecke_arch_character] THEN
  SIMP_TAC[arch_gl_incl_at; LAMBDA_BETA; DIMINDEX_2; ARITH;
           RING_MAT2_COMPONENT] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < (t:real) ==> abs t = t`] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!z c. ~(c = Cx(&0)) /\ z * inv c = Cx(&1) ==> z = c`) THEN
  ASM_REWRITE_TAC[CX_INJ] THEN
  UNDISCH_TAC `&0 < (t:real)` THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* T4 for a genuine realization.                                             *)
(* ------------------------------------------------------------------------- *)

let LTHC_GENUINE_REALIZATION_SCALAR_LAW = prove
 (`!(k:A ring) (w:A->real) m dd u nn N a b f xi s.
        number_field k /\ w IN real_infinite_places k /\
        is_genuine_cusp_realization_at k
          (m,dd,{x | ring_unit (adele_ring k) x},u,hecke_generator k,nn)
          (to_raw_central k (N,a,b)) (f,xi,s) /\
        (?n t. ~(n = 0) /\ FINITE t /\
               !P. prime_ideal (ring_of_integers k) P /\
                   ~(P = {ring_0 k}) /\ ~(P IN t)
                   ==> b P pow n = Cx(&1))
        ==> !t g. &0 < t /\
                  g IN group_carrier(general_linear_group(adele_ring k))
                  ==> f(ring_matrix_mul (adele_ring k) g
                         (arch_gl_incl_at k w
                           (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                      Cx t * f g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (MAP_EVERY ASSUME_TAC o CONJUNCTS o
      MATCH_MP LTHC_GENUINE_REALIZATION_CLAUSES) ASSUME_TAC))) THEN
  MATCH_MP_TAC LTHC_SCALAR_LAW THEN
  MAP_EVERY EXISTS_TAC
   [`xi:((A->complex)->complex)#
        ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->complex`;
    `b:(A->bool)->complex`; `s:(A->bool)->bool`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* T4 over rational_field under the hypothesis of T3.                        *)
(* ------------------------------------------------------------------------- *)

let LTHC_RAT_GENUINE_REALIZATION_SCALAR_LAW = prove
 (`!(w:real->real) m dd u nn N a b f xi s.
        w IN real_infinite_places rational_field /\
        is_genuine_cusp_realization_at rational_field
          (m,dd,{x | ring_unit (adele_ring rational_field) x},u,
           hecke_generator rational_field,nn)
          (to_raw_central rational_field (N,a,b)) (f,xi,s) /\
        (?n t. ~(n = 0) /\ FINITE t /\
               !p. prime p /\ ~(p IN t)
                   ==> b(ideal_generated (ring_of_integers rational_field)
                                         {&p}) pow n = Cx(&1))
        ==> !t g. &0 < t /\
                  g IN group_carrier
                        (general_linear_group(adele_ring rational_field))
                  ==> f(ring_matrix_mul (adele_ring rational_field) g
                         (arch_gl_incl_at rational_field w
                           (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                      Cx t * f g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `t:num->bool`
     STRIP_ASSUME_TAC)))) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> c ==> a /\ b /\ d ==> e`]
   LTHC_GENUINE_REALIZATION_SCALAR_LAW)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LTHC_RAT_PRIMES_COFINITE THEN
  EXISTS_TAC `t:num->bool` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* T5. The hypothesis (P3) of LT_CENTRAL_CHARACTER_OF_RANKIN                 *)
(* (FLT/ltcentralchar.ml).                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Agreement over the field of the quaternion group and the determinant      *)
(* dictionary give b(lt_rat_prime L p) pow 6 = 1 at almost all primes p      *)
(* (LTCC_RELATIONS and LTCC_PRIME_FACTS at a prime of L over p: b pow 2 = 1  *)
(* for p = 2 mod 3 and b pow 3 = 1 for p = 1 mod 3).                         *)
(* ------------------------------------------------------------------------- *)

let LTHC_CENTRAL_VALUE_POW_6 = prove
 (`!(L:B ring) (e:(B->B)->int^2^2) (N:B->bool) a b.
     number_field L /\
     galois_extension(subfield_generated L {},L) I /\
     group_homomorphism
       (galois_group(subfield_generated L {},L) I,
        general_linear_group(integer_mod_ring 3)) e /\
     lt_det_dictionary_row L e /\
     agrees_away_from_finite
       (subfield_generated L (fixed_field L (lt_quat_h L e)))
       (formal_base_change
         (subfield_generated L {},
          subfield_generated L (fixed_field L (lt_quat_h L e)))
         I complex_ring (N,a,b))
       (eigensystem_map lt_iota (lt_lift_trace_seed L e (lt_quat_h L e)))
     ==> ?t. FINITE t /\
             !p. prime p /\ ~(p IN t)
                 ==> b(lt_rat_prime L p) pow 6 = Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`L:B ring`; `e:(B->B)->int^2^2`; `N:B->bool`;
    `a:(B->bool)->complex`; `b:(B->bool)->complex`] LTCC_RELATIONS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel"))) THEN
  EXISTS_TAC `3 INSERT t` THEN
  ASM_REWRITE_TAC[FINITE_INSERT; IN_INSERT; DE_MORGAN_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B ring`; `p:num`] NUMBER_FIELD_PRIME_IDEALS_ABOVE_Q) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:B->bool` STRIP_ASSUME_TAC o CONJUNCT1 o
    CONJUNCT2) THEN
  USE_THEN "rel" (MP_TAC o SPECL [`p:num`; `Q:B->bool`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  MP_TAC(ISPECL
   [`L:B ring`; `e:(B->B)->int^2^2`;
    `(a:(B->bool)->complex)(lt_rat_prime L p)`;
    `(b:(B->bool)->complex)(lt_rat_prime L p)`;
    `frobenius_element(subfield_generated (L:B ring) {},L) I
       (ring_of_integers L) Q`;
    `p:num`] LTCC_PRIME_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1 th) THEN
                       MP_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  SUBGOAL_THEN `p MOD 3 = 1 \/ p MOD 3 = 2` MP_TAC THENL
   [SUBGOAL_THEN `~(p MOD 3 = 0)` MP_TAC THENL
     [REWRITE_TAC[GSYM DIVIDES_MOD] THEN
      MP_TAC(SPECL [`3`; `p:num`] DIVIDES_PRIME_PRIME) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV PRIME_CONV) THEN
      ASM_MESON_TAC[];
      MP_TAC(SPECL [`p:num`; `3`] MOD_LT_EQ) THEN ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The same for an eigensystem (Nr,ar,br) that is realizable at the general  *)
(* production pins (arith_genuine_cusp_realizable of                         *)
(* FLT/cusprealization.ml), given that such a pins exists (it does:          *)
(* LTWA_PRODUCTION_PINS_GENERAL_EXIST of FLT/ltwt1assembly.ml, a file that   *)
(* this one does not load).                                                  *)
(* ------------------------------------------------------------------------- *)

the_interface := ltheckechar_saved_interface;;
