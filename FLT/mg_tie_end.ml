(* ========================================================================= *)
(* The value at T_q of a point of the rational Hecke algebra of J_1(M2)      *)
(* with the eigenvalues of a primitive form of level M | M2 ramified at q:   *)
(* lam(T_q) * psi(a_q) = q.                                                  *)
(*                                                                           *)
(* The Hecke algebra acts on the cusp forms of weight 2 and level M2 by      *)
(* complex matrices sm t that preserve a lattice, where they are integer     *)
(* matrices nn t, and a t with nn t = 0 kills J_1(M2). A point lam with      *)
(* values in a field of characteristic 0 gives a ring homomorphism mh of     *)
(* the Hecke algebra; its values are algebraic, an embedding of the field    *)
(* they generate into the complex numbers makes it a complex character muc,  *)
(* and muc or its complex conjugate has a common eigenvector of the sm t,    *)
(* that is, a cusp form. Strong multiplicity one identifies it and gives     *)
(* muc(T_q) = cnj(a_q); the absolute value of a_q is sqrt(q).                *)
(*                                                                           *)
(*   G6_TIE: the statement.                                                  *)
(*   HECKE_MATRICES_CHARACTER_RAMIFIED_EIGENVALUE: muc(T_q) * a_q = q from   *)
(*     a common eigenvector for muc or for its conjugate.                    *)
(*   HECKE_MATRICES_EIGENVECTOR_NEWFORM_EIGENVALUE: the eigenvalue of T_q    *)
(*     for a common eigenvector with the eigenvalues of a newform.           *)
(*   RING_HOMOMORPHISM_INTEGER_COMBINATION, INTEGER_MATRICES_RING_SUM,       *)
(*     LATTICE_INTEGER_MATRICES_LINEAR, PRIMES_OUTSIDE_FINITE_SET_DIVISOR:   *)
(*     general lemmas.                                                       *)
(* ========================================================================= *)

let mg_tie_end_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_tie_matrices.ml";;
type_invention_error := false;;
needs "FLT/mg_tie_newform.ml";;
type_invention_error := false;;
needs "FLT/mg_top_point.ml";;
prioritize_real();;
prioritize_num();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_linormsq.ml";;
type_invention_error := false;;
needs "FLT/mg_tie_eigenchar.ml";;
type_invention_error := false;;
needs "FLT/mg_tie_embed.ml";;

let mg_tie_end_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := true;;

(* ========================================================================= *)
(* 1. The operators of the Hecke algebra in the rational Hecke algebra.      *)
(* ========================================================================= *)

let HECKE_ALG_ONE_OF_INT = prove
 (`!a. ring_of_int hecke_alg_one a = poly_const integer_ring a`,
  REWRITE_TAC[REWRITE_RULE[INTEGER_RING_OF_INT; I_THM; GSYM hecke_alg_one]
   (MATCH_MP RING_HOMOMORPHISM_RING_OF_INT
     (ISPECL [`integer_ring`; `{INL l | prime l} UNION IMAGE INR (:num)`]
             RING_HOMOMORPHISM_POLY_CONST))]);;

(* ------------------------------------------------------------------------- *)
(* The operators t |-> (y |-> e t o y) on the rational Tate module are a     *)
(* ring homomorphism of the Hecke algebra into the rational Hecke algebra.   *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_REP_ONE_RING_HOMOMORPHISM = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A).
        prime p /\ module hecke_alg_one (G,e)
        ==> ring_homomorphism
             (hecke_alg_one,rational_hecke_algebra_one G p e)
             (\t. RESTRICTION (group_carrier(FST(rational_tate_module G p)))
                              (rational_hecke_rep_one e t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RATIONAL_HECKE_REP_ONE_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    RATIONAL_HECKE_ALGEBRA_ONE_STRUCTURE) THEN
  REWRITE_TAC[RING_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_REWRITE_TAC[RESTRICTION_EXTENSION] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ring_1 hecke_alg_one = poly_const integer_ring (&1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM HECKE_ALG_ONE_OF_INT; RING_OF_INT_1];
      ASM_SIMP_TAC[GROUP_ZPOW_1]];
    ASM_SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[RESTRICTION]]);;

(* ------------------------------------------------------------------------- *)
(* An element of the Hecke algebra that kills the group has the operator 0.  *)
(* ------------------------------------------------------------------------- *)

let RATIONAL_HECKE_REP_ONE_EQ_0 = prove
 (`!(G:A group) p (e:(((num+num)->num)->int)->A->A) t.
        prime p /\ module hecke_alg_one (G,e) /\
        t IN ring_carrier hecke_alg_one /\
        (!x. x IN group_carrier G ==> e t x = group_id G)
        ==> RESTRICTION (group_carrier(FST(rational_tate_module G p)))
                        (rational_hecke_rep_one e t) =
            ring_0(rational_hecke_algebra_one G p e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `e:(((num+num)->num)->int)->A->A`]
    RATIONAL_HECKE_REP_ONE_RING_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[RESTRICTION_EXTENSION; rational_hecke_rep_one] THEN
  X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `i:num` THEN
  MP_TAC(ISPECL [`G:A group`; `p:num`; `e:(((num+num)->num)->int)->A->A`]
    RATIONAL_HECKE_REP_ONE_CLAUSES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`y:num->A`; `i:num`] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP MODULE_0_SMUL th]));;

(* ========================================================================= *)
(* 2. Integer matrices of a lattice: linearity. (General; no modular forms.) *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A map into the integer matrices that is 0 at 0, additive and compatible   *)
(* with integer multiples takes an integer combination to the combination.   *)
(* ------------------------------------------------------------------------- *)

let INTEGER_MATRICES_RING_SUM = prove
 (`!(r:A ring) m (nn:A->num->num->int).
        (!x y. x < m /\ y < m ==> nn (ring_0 r) x y = &0) /\
        (!t u x y. t IN ring_carrier r /\ u IN ring_carrier r /\
                   x < m /\ y < m
                   ==> nn (ring_add r t u) x y = nn t x y + nn u x y) /\
        (!z t x y. t IN ring_carrier r /\ x < m /\ y < m
                   ==> nn (ring_mul r (ring_of_int r z) t) x y = z * nn t x y)
        ==> !(s:I->bool) (z:I->int) (f:I->A).
                FINITE s /\ (!p. p IN s ==> f p IN ring_carrier r)
                ==> !x y. x < m /\ y < m
                          ==> nn (ring_sum r s
                                   (\p. ring_mul r (ring_of_int r (z p))
                                                   (f p))) x y =
                              isum s (\p. z p * nn (f p) x y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RING_SUM_CLAUSES; ISUM_CLAUSES; FORALL_IN_INSERT; RING_MUL;
               RING_OF_INT; RING_SUM]);;

(* ------------------------------------------------------------------------- *)
(* If the n + n rows lb x are independent over the reals and                 *)
(* lb x * sm t = sum_y nn t x y * lb y with integer matrices nn t, then nn   *)
(* inherits from sm: it is 0 at 0, additive, and compatible with integer     *)
(* multiples (a row of integers is determined by its combination of the lb). *)
(* ------------------------------------------------------------------------- *)

let LATTICE_INTEGER_MATRICES_LINEAR = prove
 (`!(r:A ring) n (sm:A->num->num->complex) (nn:A->num->num->int)
     (lb:num->num->complex).
        (!a i j. i < n /\ j < n
                 ==> sm (ring_of_int r a) i j =
                     if i = j then Cx(real_of_int a) else Cx(&0)) /\
        (!t u i j. t IN ring_carrier r /\ u IN ring_carrier r /\
                   i < n /\ j < n
                   ==> sm (ring_add r t u) i j = sm t i j + sm u i j) /\
        (!t u i j. t IN ring_carrier r /\ u IN ring_carrier r /\
                   i < n /\ j < n
                   ==> sm (ring_mul r t u) i j =
                       vsum {l | l < n} (\l. sm t i l * sm u l j)) /\
        (!c:num->real.
              (!i. i < n
                   ==> vsum {x | x < n + n} (\x. Cx(c x) * lb x i) = Cx(&0))
              ==> !x. x < n + n ==> c x = &0) /\
        (!t x j. t IN ring_carrier r /\ x < n + n /\ j < n
                 ==> vsum {l | l < n} (\l. lb x l * sm t l j) =
                     vsum {y | y < n + n}
                       (\y. Cx(real_of_int(nn t x y)) * lb y j))
        ==> (!x y. x < n + n /\ y < n + n ==> nn (ring_0 r) x y = &0) /\
            (!t u x y. t IN ring_carrier r /\ u IN ring_carrier r /\
                       x < n + n /\ y < n + n
                       ==> nn (ring_add r t u) x y = nn t x y + nn u x y) /\
            (!z t x y. t IN ring_carrier r /\ x < n + n /\ y < n + n
                       ==> nn (ring_mul r (ring_of_int r z) t) x y =
                           z * nn t x y)`,
  REPEAT GEN_TAC THEN INTRO_TAC "sc sa sm ind lat" THEN
  SUBGOAL_THEN
   `!(r1:num->int) (r2:num->int).
        (!j. j < n
             ==> vsum {y | y < n + n}
                   (\y. Cx(real_of_int(r1 y)) * (lb:num->num->complex) y j) =
                 vsum {y | y < n + n} (\y. Cx(real_of_int(r2 y)) * lb y j))
        ==> !y. y < n + n ==> r1 y = r2 y`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REMOVE_THEN "ind" (MP_TAC o SPEC
      `\y:num. real_of_int((r1:num->int) y) - real_of_int(r2 y)`) THEN
    REWRITE_TAC[REAL_SUB_0; GSYM int_eq] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB] THEN
    ASM_SIMP_TAC[VSUM_SUB; FINITE_NUMSEG_LT; COMPLEX_SUB_REFL];
    REMOVE_THEN "ind" (K ALL_TAC) THEN
    DISCH_THEN(LABEL_TAC "uq" o MATCH_MP (TAUT `p ==> ~ ~p`))] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
    USE_THEN "uq" (MP_TAC o SPECL
     [`(nn:A->num->num->int) (ring_0 r) x`; `\y:num. &0:int`] o
     REWRITE_RULE[]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    REMOVE_THEN "lat" (fun th -> ASM_SIMP_TAC[GSYM th; RING_0]) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_ELIM_THM; COMPLEX_VEC_0] THEN X_GEN_TAC `l:num` THEN
    DISCH_TAC THEN
    USE_THEN "sc" (MP_TAC o SPECL [`&0:int`; `l:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[RING_OF_INT_0; int_of_num_th; COND_ID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO];
    MAP_EVERY X_GEN_TAC [`t:A`; `u:A`; `x:num`; `y:num`] THEN STRIP_TAC THEN
    USE_THEN "uq" (MP_TAC o SPECL
     [`(nn:A->num->num->int) (ring_add r t u) x`;
      `\y:num. (nn:A->num->num->int) t x y + nn u x y`] o
     REWRITE_RULE[]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_add_th; CX_ADD; COMPLEX_ADD_RDISTRIB] THEN
    SIMP_TAC[VSUM_ADD; FINITE_NUMSEG_LT] THEN
    REMOVE_THEN "lat" (fun th -> ASM_SIMP_TAC[GSYM th; RING_ADD]) THEN
    SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG_LT] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "sa" (MP_TAC o SPECL [`t:A`; `u:A`; `l:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`z:int`; `t:A`; `x:num`; `y:num`] THEN STRIP_TAC THEN
    USE_THEN "uq" (MP_TAC o SPECL
     [`(nn:A->num->num->int) (ring_mul r (ring_of_int r z) t) x`;
      `\y:num. z * (nn:A->num->num->int) t x y`] o
     REWRITE_RULE[]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; ASM_SMT_TAC[]] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[int_mul_th; CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    REMOVE_THEN "lat" (fun th ->
      ASM_SIMP_TAC[GSYM th; RING_MUL; RING_OF_INT]) THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    USE_THEN "sm" (MP_TAC o SPECL
     [`ring_of_int (r:A ring) z`; `t:A`; `l:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INT]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN
     `vsum {a | a < n}
        (\a. (sm:A->num->num->complex) (ring_of_int r z) l a * sm t a j) =
      Cx(real_of_int z) * sm t l j`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `vsum {a | a < n}
          (\a. (if l = a then Cx(&1) else Cx(&0)) *
               (Cx(real_of_int z) * (sm:A->num->num->complex) t a j))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
        X_GEN_TAC `a:num` THEN DISCH_TAC THEN
        USE_THEN "sc" (MP_TAC o SPECL [`z:int`; `l:num`; `a:num`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
        CONV_TAC COMPLEX_RING;
        MP_TAC(ISPECL
         [`n:num`;
          `\a:num. Cx(real_of_int z) * (sm:A->num->num->complex) t a j`;
          `l:num`] VSUM_COMPLEX_MATRIX_DELTA) THEN
        ASM_REWRITE_TAC[]];
      CONV_TAC COMPLEX_RING]]);;

(* ========================================================================= *)
(* 3. An eigenvector of the matrices as a cusp form.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* If an operator has the matrix mx on the functions fj (its values at z on  *)
(* the fj j are opv j) and v is an eigenvector of mx with the eigenvalue c,  *)
(* then the combination of the fj with the coefficients v is an eigenvector. *)
(* ------------------------------------------------------------------------- *)

let VSUM_COMPLEX_EIGENVECTOR_COMBINATION = prove
 (`!n (fj:num->complex->complex) (mx:num->num->complex) (v:num->complex)
     (c:complex) (opv:num->complex) (z:complex).
        (!j. j < n ==> opv j = vsum {i | i < n} (\i. mx i j * fj i z)) /\
        (!i. i < n ==> vsum {j | j < n} (\j. mx i j * v j) = c * v i)
        ==> vsum {j | j < n} (\j. v j * opv j) =
            c * vsum {j | j < n} (\j. v j * fj j z)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {j | j < n}
      (\j. (v:num->complex) j *
           vsum {i | i < n}
             (\i. (mx:num->num->complex) i j *
                  (fj:num->complex->complex) i z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{j:num | j < n}`; `{i:num | i < n}`; `v:num->complex`;
    `\(j:num) (i:num). (mx:num->num->complex) i j`;
    `\i:num. (fj:num->complex->complex) i z`]
   VSUM_COMPLEX_BILINEAR_SWAP) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum {j | j < n} (\j. (v:num->complex) j * (mx:num->num->complex) i j) =
    c * v i`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV
       [GSYM(MATCH_MP th (ASSUME `(i:num) < n`))]) THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    REWRITE_TAC[COMPLEX_MUL_ASSOC]]);;

(* ------------------------------------------------------------------------- *)
(* Let the cusp forms fj j (j < n) of weight 2 on Gamma_1(N) be independent  *)
(* with the Hecke operators at the primes and the diamond operators acting   *)
(* by the matrices sm, and let v be an eigenvector of all sm t with the      *)
(* eigenvalues cv t. If cv has the eigenvalues of a newform f' of a level M  *)
(* with the character chr at the primes not dividing d (N divides d), then   *)
(* at a prime q dividing M whose square does not divide N the eigenvalue of  *)
(* T_q is the coefficient of f' at q.                                        *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_EIGENVECTOR_NEWFORM_EIGENVALUE = prove
 (`!N M d n (fj:num->complex->complex)
    (sm:(((num+num)->num)->int)->num->num->complex) (v:num->complex)
    (cv:(((num+num)->num)->int)->complex) (f':complex->complex)
    (chr:num->complex) q.
        ~(N = 0) /\ ~(M = 0) /\ ~(d = 0) /\ N divides d /\
        (!j. j < n ==> fj j IN cusp_forms (&2) (congruence_subgroup_1 N)) /\
        (!w. (!z. z IN upper_halfplane
                  ==> vsum {j | j < n} (\j. w j * fj j z) = Cx(&0))
             ==> !j. j < n ==> w j = Cx(&0)) /\
        (!l j z. prime l /\ j < n /\ z IN upper_halfplane
                 ==> hecke_operator_level N l (&2) (fj j) z =
                     vsum {i | i < n}
                       (\i. sm (hecke_gen_one l) i j * fj i z)) /\
        (!e j z. coprime(e,N) /\ j < n /\ z IN upper_halfplane
                 ==> diamond_operator N (&2) e (fj j) z =
                     vsum {i | i < n} (\i. sm (diamond_gen e) i j * fj i z)) /\
        ~(!j. j < n ==> v j = Cx(&0)) /\
        (!t i. t IN ring_carrier hecke_alg_one /\ i < n
               ==> vsum {j | j < n} (\j. sm t i j * v j) = cv t * v i) /\
        f' IN hecke_newforms (&2) M /\ dirichlet_character M chr /\
        f' IN cusp_forms_character (&2) M chr /\
        (!l. prime l /\ ~(l divides d)
             ==> cv (hecke_gen_one l) = qcoefficient (&1) f' l /\
                 cv (diamond_gen l) = chr l) /\
        prime q /\ q divides M /\ ~(q EXP 2 divides N)
        ==> cv (hecke_gen_one q) = qcoefficient (&1) f' q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "nz mz dz nd cf ind hk dm vnz ev nf dc cfc good pq qm q2" THEN
  REMOVE_THEN "ind" (LABEL_TAC "ind" o MATCH_MP (TAUT `p ==> ~ ~p`)) THEN
  ABBREV_TAC
   `gv = \z:complex. vsum {j | j < n}
            (\j. (v:num->complex) j * (fj:num->complex->complex) j z)` THEN
  SUBGOAL_THEN
   `(gv:complex->complex) IN cusp_forms (&2) (congruence_subgroup_1 N)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gv" THEN MATCH_MP_TAC CUSP_FORMS_VSUM THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THEN MATCH_MP_TAC CUSP_FORMS_CMUL THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(!z. z IN upper_halfplane ==> (gv:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [EXPAND_TAC "gv" THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "vnz" MP_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "ind" (MATCH_MP_TAC o REWRITE_RULE[]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l z. prime l /\ z IN upper_halfplane
          ==> hecke_operator_level N l (&2) (gv:complex->complex) z =
              cv (hecke_gen_one l) * gv z`
  (LABEL_TAC "th") THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
    EXPAND_TAC "gv" THEN
    POP_ASSUM(fun th ->
      SIMP_TAC[HECKE_OPERATOR_LEVEL_VSUM; FINITE_NUMSEG_LT;
               HECKE_OPERATOR_LEVEL_CMUL; th]) THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC VSUM_COMPLEX_EIGENVECTOR_COMBINATION THEN
    EXISTS_TAC
     `\(i:num) (j:num).
        (sm:(((num+num)->num)->int)->num->num->complex)
        (hecke_gen_one l) i j` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "hk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "ev" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HECKE_ALG_ONE_GENERATORS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e z. coprime(e,N) /\ z IN upper_halfplane
          ==> diamond_operator N (&2) e (gv:complex->complex) z =
              cv (diamond_gen e) * gv z`
  (LABEL_TAC "td") THENL
   [MAP_EVERY X_GEN_TAC [`e:num`; `z:complex`] THEN STRIP_TAC THEN
    EXPAND_TAC "gv" THEN
    SIMP_TAC[DIAMOND_OPERATOR_VSUM; FINITE_NUMSEG_LT;
             DIAMOND_OPERATOR_CMUL] THEN
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC VSUM_COMPLEX_EIGENVECTOR_COMBINATION THEN
    EXISTS_TAC
     `\(i:num) (j:num).
        (sm:(((num+num)->num)->int)->num->num->complex)
        (diamond_gen e) i j` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "dm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "ev" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[HECKE_ALG_ONE_GENERATORS]];
    ALL_TAC] THEN
  MATCH_MP_TAC HECKE_NEWFORMS_PRIME_DIVIDES_EIGENVALUE THEN
  MAP_EVERY EXISTS_TAC
   [`N:num`; `M:num`; `&2:int`; `d:num`; `chr:num->complex`;
    `gv:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`l:num`; `z:complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`l:num`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `coprime(l:num,N)` ASSUME_TAC THENL
     [ASM_SMT_TAC[PRIME_COPRIME_EQ; DIVIDES_TRANS]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The primes outside a finite set and a level are the primes not dividing   *)
(* a multiple d of the level.                                                *)
(* ------------------------------------------------------------------------- *)

let PRIMES_OUTSIDE_FINITE_SET_DIVISOR = prove
 (`!(ps:num->bool) N.
        FINITE ps /\ ~(N = 0)
        ==> ?d. ~(d = 0) /\ N divides d /\
                !l. prime l /\ ~(l divides d)
                    ==> ~(l divides N) /\ ~(l IN ps)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `N * nproduct {p | p IN ps /\ prime p} (\p. p)` THEN
  SUBGOAL_THEN `FINITE {p:num | p IN ps /\ prime p}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  ASM_SIMP_TAC[MULT_EQ_0; NPRODUCT_EQ_0; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[PRIME_0];
    MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL];
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_RMUL]; ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
    MP_TAC(ISPECL
     [`\p:num. p`; `{p:num | p IN ps /\ prime p}`; `l:num`]
     NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MESON_TAC[DIVIDES_RMUL; DIVIDES_REFL]]);;

(* ------------------------------------------------------------------------- *)
(* A ring homomorphism maps an integer combination to the same combination   *)
(* of the images.                                                            *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_INTEGER_COMBINATION = prove
 (`!r r' (hm:A->B).
        ring_homomorphism (r,r') hm
        ==> !(s:K->bool) z f.
                FINITE s /\ (!p. p IN s ==> f p IN ring_carrier r)
                ==> hm (ring_sum r s
                        (\p. ring_mul r (ring_of_int r (z p)) (f p))) =
                    ring_sum r' s
                        (\p. ring_mul r' (ring_of_int r' (z p)) (hm (f p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th; RING_MUL;
                 RING_OF_INT]) THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:K` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  FIRST_ASSUM(fun th ->
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                 MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th; RING_OF_INT]));;

(* ------------------------------------------------------------------------- *)
(* A normalized eigenform is not the zero function (its first coefficient    *)
(* is 1), and at a prime q of the level where the character does not come    *)
(* from the level divided by q its coefficient has absolute value squared    *)
(* q^(k-1).                                                                  *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_EIGENFORM_WITH_NONZERO = prove
 (`!N k chi f.
        gamma1_eigenform_with N k chi f
        ==> ~(!z. z IN upper_halfplane ==> f z = Cx(&0))`,
  REWRITE_TAC[gamma1_eigenform_with] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `qcoefficient (&1) f 1 = Cx(&1)` THEN
  SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) = (\n:num. Cx(&0))`
   (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN
    REWRITE_TAC[REAL_LT_01; COMPLEX_MUL_LZERO] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0];
    REWRITE_TAC[CX_INJ] THEN CONV_TAC REAL_RAT_REDUCE_CONV]);;

let GAMMA1_EIGENFORM_WITH_RAMIFIED_QCOEFF_NORM = prove
 (`!M k chi f q.
        ~(M = 0) /\ dirichlet_character M chi /\
        gamma1_eigenform_with M k chi f /\ prime q /\ q divides M /\
        (?d. coprime(d,M) /\ (d == 1) (mod (M DIV q)) /\
             ~(chi d = Cx(&1)))
        ==> cnj(qcoefficient (&1) f q) * qcoefficient (&1) f q =
            Cx(&q pow (k - 1))`,
  REPEAT GEN_TAC THEN INTRO_TAC "mz dch ew pq qm dex" THEN
  REWRITE_TAC[COMPLEX_MUL_CNJ; GSYM CX_POW; CX_INJ] THEN
  MATCH_MP_TAC
    CUSP_FORM_NORM_SQ_EQ_POW_OF_QCOEFF_MUL_EQ_OF_NOT_FACTORS_THROUGH THEN
  MAP_EVERY EXISTS_TAC
   [`M:num`; `chi:num->complex`; `f:complex->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "ew" (MP_TAC o MATCH_MP GAMMA1_EIGENFORM_WITH_NONZERO) THEN
  USE_THEN "ew" (STRIP_ASSUME_TAC o REWRITE_RULE[gamma1_eigenform_with]) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `chi0:num->complex` STRIP_ASSUME_TAC) THEN
  USE_THEN "dex" (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
  ASM_SMT_TAC[DIRICHLET_CHARACTER_CONG; DIRICHLET_CHARACTER_EQ_1]);;

(* ------------------------------------------------------------------------- *)
(* A primitive form is a newform with its character.                         *)
(* ------------------------------------------------------------------------- *)

let GAMMA1_PRIMITIVE_FORM_NEWFORM_CHARACTER = prove
 (`!M k chi f.
        ~(M = 0) /\ 1 <= k /\ dirichlet_character M chi /\
        gamma1_primitive_form M k chi f
        ==> f IN hecke_newforms (&k) M /\
            f IN cusp_forms_character (&k) M chi`,
  REPEAT GEN_TAC THEN INTRO_TAC "mz k1 dch prim" THEN
  USE_THEN "prim" (LABEL_TAC "ew" o CONJUNCT1 o
    REWRITE_RULE[gamma1_primitive_form]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GAMMA1_PRIMITIVE_FORM_HECKE_NEWFORMS THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`M:num`; `k:num`; `chi:num->complex`;
                   `f:complex->complex`] MF_BRIDGE_GAMMA1_EIGENFORM_WITH) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Let the Hecke operators at primes and the diamond operators act on        *)
(* independent cusp forms fj of level N by the matrices sm, let muc be       *)
(* complex-valued on the Hecke algebra, and let v be a common eigenvector of *)
(* the sm t for muc or for its complex conjugate. If muc has at almost all   *)
(* primes l the values a_l / chi l and 1 / chi l of a primitive form of      *)
(* level M dividing N with coefficients a_n and character chi, and q divides *)
(* M, q^2 does not divide N, and chi does not come from M / q, then          *)
(* muc(T_q) * a_q = q. (The form with the conjugate coefficients is          *)
(* primitive with the values of muc; the two cases give muc(T_q) =           *)
(* cnj(a_q).)                                                                *)
(* ------------------------------------------------------------------------- *)

let HECKE_MATRICES_CHARACTER_RAMIFIED_EIGENVALUE = prove
 (`!N M d n (fj:num->complex->complex)
    (sm:(((num+num)->num)->int)->num->num->complex) (v:num->complex)
    (muc:(((num+num)->num)->int)->complex) (chi:num->complex)
    (gf:complex->complex) q.
        ~(N = 0) /\ ~(M = 0) /\ ~(d = 0) /\ M divides N /\ N divides d /\
        (!j. j < n ==> fj j IN cusp_forms (&2) (congruence_subgroup_1 N)) /\
        (!w. (!z. z IN upper_halfplane
                  ==> vsum {j | j < n} (\j. w j * fj j z) = Cx(&0))
             ==> !j. j < n ==> w j = Cx(&0)) /\
        (!l j z. prime l /\ j < n /\ z IN upper_halfplane
                 ==> hecke_operator_level N l (&2) (fj j) z =
                     vsum {i | i < n}
                       (\i. sm (hecke_gen_one l) i j * fj i z)) /\
        (!e j z. coprime(e,N) /\ j < n /\ z IN upper_halfplane
                 ==> diamond_operator N (&2) e (fj j) z =
                     vsum {i | i < n} (\i. sm (diamond_gen e) i j * fj i z)) /\
        ~(!j. j < n ==> v j = Cx(&0)) /\
        ((!t i. t IN ring_carrier hecke_alg_one /\ i < n
                ==> vsum {j | j < n} (\j. sm t i j * v j) = muc t * v i) \/
         (!t i. t IN ring_carrier hecke_alg_one /\ i < n
                ==> vsum {j | j < n} (\j. sm t i j * v j) =
                    cnj(muc t) * v i)) /\
        dirichlet_character M chi /\ gamma1_primitive_form M 2 chi gf /\
        (!l. prime l /\ ~(l divides d)
             ==> muc (hecke_gen_one l) * chi l = qcoefficient (&1) gf l /\
                 muc (diamond_gen l) * chi l = Cx(&1)) /\
        prime q /\ q divides M /\ ~(q EXP 2 divides N) /\
        (?e. coprime(e,M) /\ (e == 1) (mod (M DIV q)) /\
             ~(chi e = Cx(&1)))
        ==> muc (hecke_gen_one q) * qcoefficient (&1) gf q = Cx(&q)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "nz mz dz mn nd cf ind hk dm vnz ev dch prim good pq qm q2 dex" THEN
  USE_THEN "prim" (LABEL_TAC "ew" o CONJUNCT1 o
    REWRITE_RULE[gamma1_primitive_form]) THEN
  USE_THEN "ew" (LABEL_TAC "cusp" o CONJUNCT1 o
    REWRITE_RULE[gamma1_has_nebentypus] o last o CONJUNCTS o
    REWRITE_RULE[gamma1_eigenform_with]) THEN
  MP_TAC(ISPECL [`M:num`; `2`; `chi:num->complex`; `gf:complex->complex`]
    GAMMA1_PRIMITIVE_FORM_NEWFORM_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nf") (LABEL_TAC "cfc")) THEN
  USE_THEN "cusp" (MP_TAC o MATCH_MP CUSP_FORM_GAMMA1_CONJ_EXISTS) THEN
  DISCH_THEN(X_CHOOSE_THEN `gb:complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "cuspb")
     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "qb")))) THEN
  MP_TAC(ISPECL [`M:num`; `2`; `chi:num->complex`; `gf:complex->complex`;
                 `gb:complex->complex`] GAMMA1_PRIMITIVE_FORM_CONJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "primb") THEN
  USE_THEN "dch" (LABEL_TAC "dchb" o MATCH_MP DIRICHLET_CHARACTER_CNJ) THEN
  MP_TAC(ISPECL [`M:num`; `2`; `\n:num. cnj(chi n)`; `gb:complex->complex`]
    GAMMA1_PRIMITIVE_FORM_NEWFORM_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nfb") (LABEL_TAC "cfcb")) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l divides d)
        ==> (muc:(((num+num)->num)->int)->complex) (hecke_gen_one l) =
            cnj(qcoefficient (&1) gf l) /\
            muc (diamond_gen l) = cnj((chi:num->complex) l)`
   (LABEL_TAC "evl") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    USE_THEN "good" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(l divides M)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l divides d)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `coprime(l:num,M)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `chi:num->complex`; `l:num`]
      DIRICHLET_CHARACTER_MUL_CNJ) THEN
    ANTS_TAC THENL
     [USE_THEN "dch" (fun th ->
        ASM_REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]);
      ALL_TAC] THEN
    MP_TAC(ISPECL [`M:num`; `&2:int`; `chi:num->complex`;
                   `gf:complex->complex`; `l:num`]
      HECKE_NEWFORMS_QCOEFFICIENT_CNJ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER];
      ALL_TAC] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(muc:(((num+num)->num)->int)->complex) (hecke_gen_one q) =
    cnj(qcoefficient (&1) gf q)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`M:num`; `2`; `chi:num->complex`; `gf:complex->complex`;
                   `q:num`] GAMMA1_EIGENFORM_WITH_RAMIFIED_QCOEFF_NORM) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_POW_1]] THEN
  USE_THEN "ev" (DISJ_CASES_THEN (LABEL_TAC "evv")) THENL
   [MP_TAC(ISPECL [`N:num`; `M:num`; `d:num`; `n:num`;
       `fj:num->complex->complex`;
       `sm:(((num+num)->num)->int)->num->num->complex`; `v:num->complex`;
       `muc:(((num+num)->num)->int)->complex`; `gb:complex->complex`;
       `\n:num. cnj(chi n)`; `q:num`]
      HECKE_MATRICES_EIGENVECTOR_NEWFORM_EIGENVALUE) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`N:num`; `M:num`; `d:num`; `n:num`;
       `fj:num->complex->complex`;
       `sm:(((num+num)->num)->int)->num->num->complex`; `v:num->complex`;
       `\t. cnj((muc:(((num+num)->num)->int)->complex) t)`;
       `gf:complex->complex`; `chi:num->complex`; `q:num`]
      HECKE_MATRICES_EIGENVECTOR_NEWFORM_EIGENVALUE) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_THEN(fun pl -> USE_THEN "evl" (fun th ->
        REWRITE_TAC[MATCH_MP th pl; CNJ_CNJ]));
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[CNJ_CNJ]]]);;

(* ========================================================================= *)
(* 4. The statement.                                                        *)
(* ========================================================================= *)

let G6_TIE = prove
 (` !(k:B ring) (h:real->B) (om:C ring) (s:A ring)
   (M:num) (chi:num->complex) (gf:complex->complex) (p:num) (M2:num)
   (ps:num->bool) io (toC:A->complex) (psi:A->C) (b:num->A) (e:num->A)
   (q:num) (bq:A) lam.
    algebraically_closed_field k /\
    algebraic_extension (rational_field,k) h /\
    ~(M = 0) /\ dirichlet_character M chi /\
    gamma1_primitive_form M 2 chi gf /\
    prime p /\ ~(M2 = 0) /\ M divides M2 /\
    hecke_diamond_inputs_all k h M2 /\
    FINITE ps /\ field om /\
    ring_homomorphism (padic_number_field p,om) io /\
    ring_homomorphism(s,complex_ring) toC /\
    (!x y. x IN ring_carrier s /\ y IN ring_carrier s /\ toC x = toC y
           ==> x = y) /\
    ring_homomorphism(s,om) psi /\
    (!n. b n IN ring_carrier s /\ e n IN ring_carrier s) /\
    (!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
         ==> toC (b l) = qcoefficient (&1) gf l /\ toC (e l) = chi l) /\
    prime q /\ q divides M /\ ~(q EXP 2 divides M) /\
    (?d. coprime(d,M) /\ (d == 1) (mod (M DIV q)) /\ ~(chi d = Cx(&1))) /\
    ~(q EXP 2 divides M2) /\
    bq IN ring_carrier s /\ toC bq = qcoefficient (&1) gf q
    ==> let ee = hecke_module_one_bar k h M2
        and vm = rational_tate_module (jone k h M2) p in
        let hk = rational_hecke_algebra_one (jone k h M2) p ee
        and dia = rational_diamond_one (jone k h M2) p ee
        and tl = rational_hecke_one (jone k h M2) p ee in
        ring_homomorphism(hk,om) lam /\
        (!c. c IN ring_carrier(padic_number_field p)
             ==> lam (RESTRICTION (group_carrier(FST vm)) (SND vm c)) =
                 io c) /\
        (!l. prime l /\ ~(l divides M2) /\ ~(l IN ps)
             ==> ring_mul om (lam (tl l)) (psi (e l)) = psi (b l) /\
                 ring_mul om (lam (dia l)) (psi (e l)) = ring_1 om)
        ==> ring_mul om (lam (tl q)) (psi bq) = ring_of_num om q`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "acl alg mz dch prim pp m2z mdiv hdi fps fom hio htc inj hpsi \
             bes good pq qm q2m dex q2 bqs tbq" THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[rational_hecke_one; rational_diamond_one] THEN
  INTRO_TAC "lh lio lgood" THEN
  MP_TAC(ISPECL [`k:B ring`; `h:real->B`; `M2:num`]
    X1_HECKE_MATRICES_ON_CUSP_FORMS_LATTICE) THEN
  ASM_REWRITE_TAC[MULT_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `fj:num->complex->complex`
   (X_CHOOSE_THEN `sm:(((num+num)->num)->int)->num->num->complex`
    (X_CHOOSE_THEN `lb:num->num->complex`
     (X_CHOOSE_THEN `nn:(((num+num)->num)->int)->num->num->int`
       MP_TAC))))) THEN
  INTRO_TAC "c0 c1 c1s c2a c2b c2c c3 c4 c5 c5n c6a c6b c6c" THEN
  REMOVE_THEN "c1" (LABEL_TAC "c1" o MATCH_MP (TAUT `p ==> ~ ~p`)) THEN
  REMOVE_THEN "c6a" (LABEL_TAC "c6a" o MATCH_MP (TAUT `p ==> ~ ~p`)) THEN
  REMOVE_THEN "c1s" (K ALL_TAC) THEN REMOVE_THEN "c6c" (K ALL_TAC) THEN
  REMOVE_THEN "c5" (K ALL_TAC) THEN
  SUBGOAL_THEN `field (k:B ring)` (LABEL_TAC "fk") THENL
   [USE_THEN "acl" (ACCEPT_TAC o CONJUNCT1 o
      REWRITE_RULE[algebraically_closed_field]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module hecke_alg_one
      (jone (k:B ring) h M2,hecke_module_one_bar k h M2)`
   (LABEL_TAC "md") THENL
   [MATCH_MP_TAC JONE_HECKE_MODULE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "lh" (fun lh -> USE_THEN "md" (fun md -> USE_THEN "pp" (fun pp ->
    USE_THEN "fom" (fun fom -> LABEL_TAC "ch0"
      (MATCH_MP RATIONAL_HECKE_ALGEBRA_ONE_POINT_CHAR
         (CONJ pp (CONJ md (CONJ fom lh)))))))) THEN
  ABBREV_TAC
   `(mh:(((num+num)->num)->int)->C) t =
    lam (RESTRICTION
          (group_carrier
            (FST (rational_tate_module (jone (k:B ring) h M2) p)))
          (rational_hecke_rep_one (hecke_module_one_bar k h M2) t))` THEN
  POP_ASSUM(LABEL_TAC "mhd") THEN
  SUBGOAL_THEN
   `ring_homomorphism (hecke_alg_one,(om:C ring)) mh`
   (LABEL_TAC "mhh") THENL
   [MP_TAC(ISPECL [`jone (k:B ring) h M2`; `p:num`;
                   `hecke_module_one_bar (k:B ring) h M2`]
      RATIONAL_HECKE_REP_ONE_RING_HOMOMORPHISM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "lh" (fun lh -> DISCH_THEN(fun th ->
      MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ th lh)))) THEN
    ASM_REWRITE_TAC[o_DEF; ETA_AX];
    ALL_TAC] THEN
  USE_THEN "mhh" (LABEL_TAC "mhc" o
    REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
    REWRITE_RULE[ring_homomorphism]) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg_one /\
        (!x y. x < n + n /\ y < n + n
               ==> (nn:(((num+num)->num)->int)->num->num->int) t x y = &0)
        ==> (mh:(((num+num)->num)->int)->C) t = ring_0 om`
   (LABEL_TAC "kill") THENL
   [X_GEN_TAC `t:((num+num)->num)->int` THEN STRIP_TAC THEN
    USE_THEN "mhd" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`jone (k:B ring) h M2`; `p:num`;
                   `hecke_module_one_bar (k:B ring) h M2`;
                   `t:((num+num)->num)->int`]
      RATIONAL_HECKE_REP_ONE_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "c5n" MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "lh" (ACCEPT_TAC o MATCH_MP RING_HOMOMORPHISM_0);
    ALL_TAC] THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
   ["mhd"; "lh"; "lio"; "md"; "c5n"; "hio"; "fk"; "acl"; "alg"; "hdi"] THEN
  MP_TAC(ISPECL [`hecke_alg_one`; `n:num`;
     `sm:(((num+num)->num)->int)->num->num->complex`;
     `nn:(((num+num)->num)->int)->num->num->int`;
     `lb:num->num->complex`] LATTICE_INTEGER_MATRICES_LINEAR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[HECKE_ALG_ONE_OF_INT] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "c6a" (ACCEPT_TAC o REWRITE_RULE[]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "lin" o MATCH_MP
    (INST_TYPE [`:num`,`:I`] INTEGER_MATRICES_RING_SUM)) THEN
  SUBGOAL_THEN
   `!(ix:num->bool) (z:num->int) (f:num->((num+num)->num)->int).
        FINITE ix /\ (!p. p IN ix ==> f p IN ring_carrier hecke_alg_one) /\
        (!x y. x < n + n /\ y < n + n
               ==> isum ix (\p. z p *
                     (nn:(((num+num)->num)->int)->num->num->int)
                       (f p) x y) = &0)
        ==> (mh:(((num+num)->num)->int)->C)
              (ring_sum hecke_alg_one ix
                (\p. ring_mul hecke_alg_one
                       (ring_of_int hecke_alg_one (z p)) (f p))) =
            ring_0 om`
   (LABEL_TAC "rel") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "kill" MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM];
      REPEAT STRIP_TAC THEN
      USE_THEN "lin" (MP_TAC o SPECL [`ix:num->bool`; `z:num->int`;
        `f:num->((num+num)->num)->int`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPECL [`x:num`; `y:num`]) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "lin" (K ALL_TAC) THEN REMOVE_THEN "kill" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!t. t IN ring_carrier hecke_alg_one
        ==> algebraic_over (subfield_generated (om:C ring) {},om) I
              ((mh:(((num+num)->num)->int)->C) t)`
   (LABEL_TAC "algm") THENL
   [X_GEN_TAC `t:((num+num)->num)->int` THEN DISCH_THEN(LABEL_TAC "tin") THEN
    MP_TAC(ISPECL [`{x:num | x < n + n} CROSS {y:num | y < n + n}`]
      (INST_TYPE [`:num`,`:I`] INTEGER_VECTORS_DEPENDENT)) THEN
    ANTS_TAC THENL [SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG_LT]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`0..(n + n) * (n + n)`;
      `\i (e:num#num). (nn:(((num+num)->num)->int)->num->num->int)
            (ring_pow hecke_alg_one t i) (FST e) (SND e)`]) THEN
    ANTS_TAC THENL
     [SIMP_TAC[FINITE_NUMSEG; CARD_CROSS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
               CARD_NUMSEG] THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; FST; SND;
                IN_NUMSEG; LE_0] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num->int`
     (CONJUNCTS_THEN2 (LABEL_TAC "znz") (LABEL_TAC "zrel"))) THEN
    USE_THEN "rel" (MP_TAC o SPECL
     [`0..(n + n) * (n + n)`; `z:num->int`;
      `\i. ring_pow hecke_alg_one (t:((num+num)->num)->int) i`]) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN
        FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "zrel" ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "mhh" (fun th -> MP_TAC(ISPECL
     [`0..(n + n) * (n + n)`; `z:num->int`;
      `\i. ring_pow hecke_alg_one (t:((num+num)->num)->int) i`]
     (MATCH_MP (INST_TYPE [`:num`,`:K`]
        RING_HOMOMORPHISM_INTEGER_COMBINATION) th))) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_POW THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "mhh" (fun th -> USE_THEN "tin" (fun tin ->
      REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_POW th) tin])) THEN
    DISCH_TAC THEN
    MATCH_MP_TAC ALGEBRAIC_OVER_PRIME_FIELD_INTEGER_RELATION THEN
    MAP_EVERY EXISTS_TAC [`(n + n) * (n + n):num`; `z:num->int`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "mhc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "znz" MP_TAC THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism ((s:A ring),complex_ring) toC`
   (LABEL_TAC "tcm") THENL
   [REWRITE_TAC[ring_monomorphism] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "inj" (K ALL_TAC) THEN
  USE_THEN "prim" (LABEL_TAC "ew" o CONJUNCT1 o
    REWRITE_RULE[gamma1_primitive_form]) THEN
  MP_TAC(ISPECL [`M:num`; `2`; `chi:num->complex`; `gf:complex->complex`]
    GAMMA1_EIGENFORM_WITH_QCOEFF_INTEGRAL_ELEMENT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "aint" o CONJUNCT1) THEN
  REMOVE_THEN "ew" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!y:A. y IN ring_carrier s /\
          integral_element (integer_ring,complex_ring)
            (ring_of_int complex_ring) ((toC:A->complex) y)
          ==> integral_element (integer_ring,s) (ring_of_int s) y`
   (LABEL_TAC "intc") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`integer_ring`; `s:A ring`; `complex_ring`; `ring_of_int (s:A ring)`;
      `toC:A->complex`; `y:A`] INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE) THEN
    ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT] THEN
    SUBGOAL_THEN
     `(toC:A->complex) o ring_of_int s = ring_of_int complex_ring`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
      USE_THEN "htc" (fun th ->
        REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]);
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l. prime l /\ ~(l divides M) /\ ~(l IN ps)
         ==> integral_element (integer_ring,s) (ring_of_int s)
               ((b:num->A) l) /\
             integral_element (integer_ring,s) (ring_of_int s)
               ((e:num->A) l)) /\
    integral_element (integer_ring,s) (ring_of_int s) (bq:A)`
   (CONJUNCTS_THEN2 (LABEL_TAC "ib") (LABEL_TAC "iq")) THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `l:num` THEN DISCH_THEN(fun gl ->
        STRIP_ASSUME_TAC gl THEN
        USE_THEN "good" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th gl))) THEN
      CONJ_TAC THEN USE_THEN "intc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_ROOT_OF_IMAGE THEN
      MAP_EVERY EXISTS_TAC [`phi M`; `&1:int`] THEN
      ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT; PHI_EQ_0;
                      INTEGER_RING; COMPLEX_RING_CLAUSES; IN_UNIV;
                      COMPLEX_RING_POW; COMPLEX_RING_OF_INT;
                      int_of_num_th] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_ROOT THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      FIRST_ASSUM(fun th -> ASM_REWRITE_TAC[MATCH_MP PRIME_COPRIME_EQ th]);
      USE_THEN "intc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC)) ["intc"; "aint"] THEN
  MP_TAC(ISPECL
   [`om:C ring`; `s:A ring`; `complex_ring`; `psi:A->C`; `toC:A->complex`;
    `{y:A | integral_element (integer_ring,s) (ring_of_int s) y}`;
    `IMAGE (mh:(((num+num)->num)->int)->C) (ring_carrier hecke_alg_one)`]
   SUBFIELD_GENERATED_ALGEBRAIC_EMBEDDING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING; FORALL_IN_IMAGE;
                    IN_ELIM_THM; SUBSET; INTEGRAL_ELEMENT_IN_CARRIER];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ABBREV_TAC
   `fl = subfield_generated (om:C ring)
          (IMAGE (psi:A->C)
             {y | integral_element (integer_ring,s) (ring_of_int s) y} UNION
           IMAGE (mh:(((num+num)->num)->int)->C)
                 (ring_carrier hecke_alg_one))` THEN
  POP_ASSUM(LABEL_TAC "fld") THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:C->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "sgm") (LABEL_TAC "sgy"))) THEN
  SUBGOAL_THEN
   `ring_mul (fl:C ring) = ring_mul om /\ ring_1 fl = ring_1 om /\
    ring_0 fl = ring_0 om /\ ring_of_num fl = ring_of_num om`
   (LABEL_TAC "flo") THENL
   [EXPAND_TAC "fl" THEN
    REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED; RING_OF_NUM_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!t. t IN ring_carrier hecke_alg_one
         ==> (mh:(((num+num)->num)->int)->C) t IN ring_carrier fl) /\
    (!y:A. integral_element (integer_ring,s) (ring_of_int s) y
           ==> (psi:A->C) y IN ring_carrier fl)`
   (CONJUNCTS_THEN2 (LABEL_TAC "mhl") (LABEL_TAC "psl")) THENL
   [EXPAND_TAC "fl" THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN REWRITE_TAC[IN_UNION] THEN
    CONJ_TAC THENL
     [USE_THEN "mhc" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISJ2_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "hpsi" (MATCH_MP_TAC o
        REWRITE_RULE[SUBSET; FORALL_IN_IMAGE] o CONJUNCT1 o
        REWRITE_RULE[ring_homomorphism]) THEN
      FIRST_ASSUM(ACCEPT_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER);
      DISJ1_TAC THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (hecke_alg_one,(fl:C ring)) mh`
   (LABEL_TAC "mhfl") THENL
   [EXPAND_TAC "fl" THEN
    REWRITE_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  USE_THEN "sgm" (LABEL_TAC "sgh" o
    MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  USE_THEN "sgh" (fun th -> USE_THEN "flo" (fun flo ->
    LABEL_TAC "sgmul" (REWRITE_RULE[flo; COMPLEX_RING_CLAUSES]
      (MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    LABEL_TAC "sg1" (REWRITE_RULE[flo; COMPLEX_RING_CLAUSES]
      (MATCH_MP RING_HOMOMORPHISM_1 th)) THEN
    LABEL_TAC "sg0" (REWRITE_RULE[flo; COMPLEX_RING_CLAUSES]
      (MATCH_MP RING_HOMOMORPHISM_0 th)) THEN
    LABEL_TAC "sgnum" (REWRITE_RULE[flo; COMPLEX_RING_OF_NUM]
      (MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)))) THEN
  USE_THEN "mhfl" (fun th -> USE_THEN "sgh" (fun sgh ->
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_COMPOSE (CONJ th sgh)))) THEN
  ABBREV_TAC `muc = (sg:C->complex) o (mh:(((num+num)->num)->int)->C)` THEN
  POP_ASSUM(LABEL_TAC "mucd" o REWRITE_RULE[FUN_EQ_THM; o_THM]) THEN
  DISCH_THEN(LABEL_TAC "much") THEN
  MAP_EVERY (fun s -> REMOVE_THEN s (K ALL_TAC))
   ["algm"; "mhc"; "mhh"; "htc"; "tcm"; "hpsi"; "ch0"; "fom"; "fld";
    "mhfl"; "sgh"] THEN
  MP_TAC(ISPECL
   [`n:num`; `ring_carrier hecke_alg_one`; `ring_mul hecke_alg_one`;
    `ring_1 hecke_alg_one`;
    `sm:(((num+num)->num)->int)->num->num->complex`;
    `nn:(((num+num)->num)->int)->num->num->int`;
    `lb:num->num->complex`; `muc:(((num+num)->num)->int)->complex`]
   COMPLEX_LATTICE_MATRICES_CHARACTER_EIGENVECTOR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RING_1] THEN
    USE_THEN "much" (fun th -> REWRITE_TAC[COMPLEX_RING_CLAUSES;
      REWRITE_RULE[COMPLEX_RING_CLAUSES] (MATCH_MP RING_HOMOMORPHISM_1 th)])
    THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REWRITE_RULE[RING_OF_INT_1]
        (SPEC `&1:int` HECKE_ALG_ONE_OF_INT)] THEN
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
      DISCH_THEN(fun ij -> USE_THEN "c2a" (fun th ->
        REWRITE_TAC[MATCH_MP th ij; int_of_num_th]));
      MAP_EVERY X_GEN_TAC
       [`t:((num+num)->num)->int`; `u:((num+num)->num)->int`] THEN
      STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC RING_MUL_SYM THEN ASM_REWRITE_TAC[];
        USE_THEN "much" (fun th -> MP_TAC(ISPECL
          [`t:((num+num)->num)->int`; `u:((num+num)->num)->int`]
          (MATCH_MP RING_HOMOMORPHISM_MUL th))) THEN
        ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES];
        REPEAT STRIP_TAC THEN USE_THEN "c2c" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[]];
      USE_THEN "c6a" (ACCEPT_TAC o REWRITE_RULE[]);
      USE_THEN "c6b" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`r:num`; `z:num->int`; `f:num->((num+num)->num)->int`] THEN
      STRIP_TAC THEN
      USE_THEN "rel" (MP_TAC o SPECL
       [`{p:num | p < r}`; `z:num->int`;
        `f:num->((num+num)->num)->int`]) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o AP_TERM `sg:C->complex`) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "much" (fun th -> MP_TAC(ISPECL
       [`{p:num | p < r}`; `z:num->int`; `f:num->((num+num)->num)->int`]
       (MATCH_MP (INST_TYPE [`:num`,`:K`]
          RING_HOMOMORPHISM_INTEGER_COMBINATION) th))) THEN
      REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      SIMP_TAC[COMPLEX_RING_SUM; FINITE_NUMSEG_LT; COMPLEX_RING_CLAUSES;
               COMPLEX_RING_OF_INT]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "vnz") (LABEL_TAC "ev"))) THEN
  MP_TAC(SPECL [`ps:num->bool`; `M2:num`]
     PRIMES_OUTSIDE_FINITE_SET_DIVISOR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 (LABEL_TAC "dz")
   (CONJUNCTS_THEN2 (LABEL_TAC "m2d") (LABEL_TAC "dgood")))) THEN
  MP_TAC(ISPECL [`M2:num`; `M:num`; `d:num`; `n:num`;
     `fj:num->complex->complex`;
     `sm:(((num+num)->num)->int)->num->num->complex`; `v:num->complex`;
     `muc:(((num+num)->num)->int)->complex`; `chi:num->complex`;
     `gf:complex->complex`; `q:num`]
    HECKE_MATRICES_CHARACTER_RAMIFIED_EIGENVALUE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "c1" (ACCEPT_TAC o REWRITE_RULE[]); ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN DISCH_THEN(fun pl ->
      STRIP_ASSUME_TAC pl THEN
      USE_THEN "dgood" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th pl))) THEN
    SUBGOAL_THEN `~(l divides M)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(l divides M2)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `M:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `prime l /\ ~(l divides M) /\ ~(l IN ps)` (fun gl ->
      USE_THEN "good" (fun th -> CONJUNCTS_THEN2
        (LABEL_TAC "tb") (LABEL_TAC "te") (MATCH_MP th gl)) THEN
      USE_THEN "ib" (fun th -> CONJUNCTS_THEN2
        (LABEL_TAC "ibl") (LABEL_TAC "iel") (MATCH_MP th gl)))
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `prime l /\ ~(l divides M2) /\ ~(l IN ps)` (fun gl ->
      USE_THEN "lgood" (fun th -> MP_TAC(MATCH_MP th gl)))
    THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN (MP_TAC o AP_TERM `sg:C->complex`)) THEN
    USE_THEN "iel" (fun iel -> USE_THEN "psl" (fun psl ->
     USE_THEN "mhl" (fun mhl -> USE_THEN "sgmul" (fun sgmul ->
      let pe = MATCH_MP psl iel in
      let m1 = MATCH_MP mhl (MATCH_MP
        (CONJUNCT1 HECKE_ALG_ONE_GENERATORS) (ASSUME `prime l`)) in
      let m2 = MATCH_MP mhl (SPEC `l:num`
        (CONJUNCT1(CONJUNCT2 HECKE_ALG_ONE_GENERATORS))) in
      REWRITE_TAC[MATCH_MP sgmul (CONJ m1 pe);
                  MATCH_MP sgmul (CONJ m2 pe)])))) THEN
    USE_THEN "iel" (fun iel -> USE_THEN "ibl" (fun ibl ->
     USE_THEN "sgy" (fun sgy ->
      REWRITE_TAC[MATCH_MP sgy iel; MATCH_MP sgy ibl]))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  USE_THEN "sgm" (MATCH_MP_TAC o CONJUNCT2 o
    REWRITE_RULE[ring_monomorphism]) THEN
  SUBGOAL_THEN
   `(mh:(((num+num)->num)->int)->C) (hecke_gen_one q) IN ring_carrier fl /\
    (psi:A->C) bq IN ring_carrier fl`
   (CONJUNCTS_THEN2 (LABEL_TAC "mql") (LABEL_TAC "pbl")) THENL
   [CONJ_TAC THENL
     [USE_THEN "mhl" MATCH_MP_TAC THEN
      MATCH_MP_TAC(CONJUNCT1 HECKE_ALG_ONE_GENERATORS) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "psl" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "flo" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1 th)]) THEN
    MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC[];
    USE_THEN "flo" (fun th ->
      REWRITE_TAC[GSYM(last(CONJUNCTS th)); RING_OF_NUM]);
    USE_THEN "sgmul" (fun th -> USE_THEN "mql" (fun m ->
      USE_THEN "pbl" (fun pb -> REWRITE_TAC[MATCH_MP th (CONJ m pb)]))) THEN
    USE_THEN "sgy" (fun th -> USE_THEN "iq" (fun iq ->
      REWRITE_TAC[MATCH_MP th iq])) THEN
    ASM_REWRITE_TAC[]]);;

the_interface := mg_tie_end_saved_interface;;
type_invention_error := mg_tie_end_saved_tie;;
