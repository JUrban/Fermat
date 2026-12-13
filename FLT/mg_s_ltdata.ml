(* ========================================================================= *)
(* The data of Langlands-Tunnell for a semistable curve with irreducible     *)
(* representation on its 3-torsion: the newform f1 of weight one and level   *)
(* N1 with the character chi_-3, the level N and the form h of the           *)
(* coefficients b.                                                           *)
(*                                                                           *)
(* This file holds the lemmas. The statements that rest on the               *)
(* representation on the 3-torsion, the weight one form of Langlands and     *)
(* Tunnell, the Euler factors and the tame level of Deligne and Serre, the   *)
(* clauses of a normalized newform of weight one and two recursions of Hecke *)
(* eigenvalues (MGSL_NEWFORM_FULL, MG_S_DS_TAME_NEW, MGSL_NEWFORM_DATA and   *)
(* MG_S_LT_DATA) are in FLT/mg_s_ltjoin.ml.                                  *)
(*                                                                           *)
(*   MGSL_NORMNEW_CHAR_HECKE_NEWFORMS  a normalized newform with a           *)
(*                         character is a newform of the library (weight 1)  *)
(*   MGSL_CHAR_CHI3        a character that is chi_-3 at almost all primes   *)
(*   MGSL_LEVEL_AT_Q       a prime q <> 3 divides N1 iff the representation  *)
(*                         is ramified at q, and then q^2 || N1              *)
(*   MGSL_LEVEL_AT_THREE   3 || N1 and a_3 = 1 or -1 if inertia at 3 has an  *)
(*                         image of order 2                                  *)
(*   MGSL_LT_DATA_ASSEMBLE the data from their parts                         *)
(* ========================================================================= *)

let mg_s_ltdata_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_galois2.ml";;
type_invention_error := false;;
needs "FLT/mf_w1cards.ml";;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
prioritize_int();;
type_invention_error := false;;
needs "FLT/mf_gammah.ml";;
type_invention_error := false;;
needs "FLT/mf_nebeneigen.ml";;
type_invention_error := false;;
needs "Modular/newform_basis.ml";;
type_invention_error := mg_s_ltdata_saved_tie;;

let mg_s_ltdata_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A normalized newform of weight one with a character is a newform of the   *)
(* library: its Hecke eigenvalues are those of a library newform g of a      *)
(* level l dividing N; l < N is against strong multiplicity one, and for     *)
(* l = N the two forms agree.                                                *)
(* ------------------------------------------------------------------------- *)

let MGSL_QCOEFF_ZERO = prove
 (`!f. (!z. z IN upper_halfplane ==> f z = Cx(&0))
  ==> !n. qcoefficient (&1) f n = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) = \n. Cx(&0)`
   (fun th -> REWRITE_TAC[th]) THEN
  TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z:complex. Cx(&0))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
   ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC QCOEFF_UNIQUE THEN
  REWRITE_TAC[REAL_LT_01; COMPLEX_MUL_LZERO] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0]);;

let MGSL_NORMNEW_CHAR_HECKE_NEWFORMS = prove
 (`!N (eps:num->complex) (f:complex->complex).
        ~(N = 0) /\ dirichlet_character N eps /\ normnew_char N 1 eps f
        ==> f IN hecke_newforms (&1) N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [normnew_char]) THEN
  REWRITE_TAC[newform_char; IN_NEWSPACE_CHAR] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`N:num`; `1`; `eps:num->complex`; `f:complex->complex`]
    NORMNEW_CHAR_HECKE) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN DISCH_THEN(LABEL_TAC "hk") THEN
  MP_TAC(ISPECL [`N:num`; `&1:int`; `N:num`; `eps:num->complex`;
    `f:complex->complex`; `qcoefficient (&1) (f:complex->complex)`]
    CUSP_FORMS_CHARACTER_EIGENFUNCTION_HECKE_NEWFORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM cusp_form_char] THEN
    MAP_EVERY X_GEN_TAC [`m:num`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`N:num`; `m:num`; `1`; `eps:num->complex`;
      `f:complex->complex`; `z:complex`]
      MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR) THEN
    ASM_SIMP_TAC[LE_REFL; CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "hk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `c':num->complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ch")
         (CONJUNCTS_THEN2 (LABEL_TAC "lam")
           (X_CHOOSE_THEN `a:num->complex`
             (LABEL_TAC "sum"))))))))))) THEN
  SUBGOAL_THEN `~(l = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char 1 l (c':num->complex) g` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cusp_form_char]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_HECKE_NEWFORMS]) THEN
  SUBGOAL_THEN `qcoefficient (&1) (g:complex->complex) 1 =
      Cx(&1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `l:num = N` THENL
   [UNDISCH_THEN `l:num = N` SUBST_ALL_TAC THEN
    SUBGOAL_THEN `!z. z IN upper_halfplane
        ==> (f:complex->complex) z = a 1 * g z`
    ASSUME_TAC THENL
     [REMOVE_THEN "sum" MP_TAC THEN
      ASM_SIMP_TAC[DIV_REFL; DIVIDES_ONE; SING_GSPEC; VSUM_SING;
                   COMPLEX_MUL_LID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`&1:real`; `g:complex->complex`;
      `qcoefficient (&1) (g:complex->complex)`; `(a:num->complex) 1`]
      QCOEFF_CMUL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_LT_01; GSYM qexp1] THEN
      MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
      MAP_EVERY EXISTS_TAC [`1`; `N:num`; `c':num->complex`] THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC] THEN
    SUBGOAL_THEN `(a:num->complex) 1 = Cx(&1)` SUBST_ALL_TAC THENL
     [SUBGOAL_THEN
       `qcoefficient (&1) (f:complex->complex) =
           qcoefficient (&1) (\z. a 1 * g z)`
      MP_TAC THENL
       [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN BETA_TAC THEN
        FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o C AP_THM `1`) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC HECKE_NEWFORMS_EQ THEN EXISTS_TAC `g:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "sum" (K ALL_TAC) THEN ASM_SIMP_TAC[COMPLEX_MUL_LID];
    SUBGOAL_THEN `charlev l N (eps:num->complex)` ASSUME_TAC THENL
     [REWRITE_TAC[charlev] THEN
      MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `l:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `liftchar l N (eps:num->complex) = c'` ASSUME_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC LIFTCHAR_UNIQUE THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `l:num`; `1`; `eps:num->complex`;
      `f:complex->complex`; `g:complex->complex`]
      STRONG_MULTIPLICITY_ONE_LOWER_CHAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[LCHAR_LIFTCHAR]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `z:complex`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l:num`; `N:num`; `eps:num->complex`; `n:num`; `1`;
        `g:complex->complex`] HECKEW_LIFTCHAR) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`l:num`; `n:num`; `1`; `c':num->complex`;
        `g:complex->complex`; `z:complex`]
        MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR) THEN
      ASM_SIMP_TAC[LE_REFL; CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `qcoefficient (&1) (f:complex->complex) n =
                    qcoefficient (&1) (g:complex->complex) n`
      SUBST1_TAC THENL
       [USE_THEN "lam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[COPRIME_RMUL];
        ALL_TAC] THEN
      REFL_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP MGSL_QCOEFF_ZERO) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* A Dirichlet character modulo N that is chi_-3 at the primes not dividing  *)
(* 3 N: then 3 divides N (a prime that is 1 modulo N and 2 modulo 3 would    *)
(* have the values 1 and -1), and the character is chi_-3 on the numbers     *)
(* prime to N (each class has a prime).                                      *)
(* ------------------------------------------------------------------------- *)

let MGSL_CHI_NEG_THREE_CONG = prove
 (`!m n. (m == n) (mod 3) ==> chi_neg_three m = chi_neg_three n`,
  REWRITE_TAC[CONG; chi_neg_three] THEN SIMP_TAC[]);;

let MGSL_CHAR_CHI3 = prove
 (`!N (eps:num->complex).
        ~(N = 0) /\ dirichlet_character N eps /\
        (!p. prime p /\ ~(p divides 3 * N)
             ==> eps p = Cx(real_of_int(chi_neg_three p)))
        ==> 3 divides N /\ eps = mgs_chi3 N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ep"))) THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_CASES_TAC `3 divides N` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`N:num`; `3`; `1`; `2`] CHINESE_REMAINDER_UNIQUE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ARITH_EQ] THEN ONCE_REWRITE_TAC[COPRIME_SYM] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_3];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    SUBGOAL_THEN `coprime(c,3 * N)` ASSUME_TAC THENL
     [REWRITE_TAC[COPRIME_RMUL] THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[COPRIME_SYM] THEN
        SIMP_TAC[PRIME_COPRIME_EQ; PRIME_3; DIVIDES_MOD] THEN
        UNDISCH_TAC `(c == 2) (mod 3)` THEN REWRITE_TAC[CONG] THEN
        CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
        UNDISCH_TAC `(c == 1) (mod N)` THEN CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`3 * N`; `c:num`] DIRICHLET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] o
      MATCH_MP INFINITE_NONEMPTY) THEN
    USE_THEN "ep" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GSYM PRIME_COPRIME_EQ] THEN
      UNDISCH_TAC `(p == c) (mod (3 * N))` THEN
      UNDISCH_TAC `coprime(c,3 * N)` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `(eps:num->complex) p = Cx(&1)` SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(eps:num->complex) 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
        ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(p == c) (mod (3 * N))` THEN
        UNDISCH_TAC `(c == 1) (mod N)` THEN CONV_TAC NUMBER_RULE;
        ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]];
      ALL_TAC] THEN
    SUBGOAL_THEN `chi_neg_three p = chi_neg_three 2` SUBST1_TAC THENL
     [MATCH_MP_TAC MGSL_CHI_NEG_THREE_CONG THEN
      MATCH_MP_TAC(NUMBER_RULE
       `!d n c e p. (c == e) (mod d) /\ (p == c) (mod (d * n))
                    ==> (p == e) (mod d)`) THEN
      MAP_EVERY EXISTS_TAC [`N:num`; `c:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CHI_NEG_THREE_VALUES; int_neg_th; int_of_num_th; CX_INJ] THEN
    REAL_ARITH_TAC;
    DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM; mgs_chi3] THEN
    X_GEN_TAC `j:num` THEN COND_CASES_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_0]] THEN
    MP_TAC(SPECL [`N:num`; `j:num`] DIRICHLET) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] o
      MATCH_MP INFINITE_NONEMPTY) THEN
    SUBGOAL_THEN `~(p divides N)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM PRIME_COPRIME_EQ] THEN
      UNDISCH_TAC `(p == j) (mod N)` THEN
      UNDISCH_TAC `coprime(j:num,N)` THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    USE_THEN "ep" (MP_TAC o SPEC `p:num`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[PRIME_DIVPROD_EQ] THEN ASM_MESON_TAC[DIVIDES_TRANS];
      DISCH_TAC] THEN
    TRANS_TAC EQ_TRANS `(eps:num->complex) p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p == j) (mod N)` THEN CONV_TAC NUMBER_RULE;
      ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC MGSL_CHI_NEG_THREE_CONG THEN
      MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN EXISTS_TAC `N:num` THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Inertia in the representation on the 3-torsion points of a semistable     *)
(* curve: the image of an inertia group at q <> 3 has order prime to q, and  *)
(* the image of an inertia group at 3 that fixes a nonzero 3-torsion point   *)
(* has order 2.                                                              *)
(* ------------------------------------------------------------------------- *)

let MGSL_E3_TAME = prove
 (`!(k:A ring) w (rho:(A->A)->int^2^2).
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\ ec_mod_rep_irreducible k w 3 /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        (!l v m g.
           prime l /\ ec_good_prime_for w l /\ ~(l = 3) /\
           valuation_lies_over k (v,m) l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) l g
           ==> ring_matrix_trace (integer_mod_ring 3) (rho g) =
               ring_of_int (integer_mod_ring 3) (ec_ap w l))
        ==> !q v m. prime q /\ ~(q = 3) /\ valuation_lies_over k (v,m) q
                    ==> coprime(CARD(IMAGE rho
                                  (group_carrier
                                    (inertia_group
                                       (subfield_generated k {},k) I
                                       (subring_generated k v) m))),q)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `rho:(A->A)->int^2^2`] THEN
  REWRITE_TAC[qbar_setting; ec_semistable_model; residual_galois_rep;
              ec_good_prime_for; ec_ap] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC EC_INERTIA_IMAGE_COPRIME_MOD3_UNCOND THEN
  MAP_EVERY EXISTS_TAC [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN ASM_REWRITE_TAC[]);;

let MGSL_E3_TWO = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 (rho:(A->A)->int^2^2) v m x.
        qbar_setting k /\
        ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model(A1,A2,A3,A4,A6) /\
        ec_mod_rep_irreducible k (A1,A2,A3,A4,A6) 3 /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rho /\
        IMAGE rho (group_carrier
                    (galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3)) /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        (!l v m g.
           prime l /\ ec_good_prime_for (A1,A2,A3,A4,A6) l /\ ~(l = 3) /\
           valuation_lies_over k (v,m) l /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) l g
           ==> ring_matrix_trace (integer_mod_ring 3) (rho g) =
               ring_of_int (integer_mod_ring 3) (ec_ap (A1,A2,A3,A4,A6) l)) /\
        valuation_lies_over k (v,m) 3 /\
        x IN ec_tors (k,ring_of_int k A1,ring_of_int k A2,
                      ring_of_int k A3,ring_of_int k A4,
                      ring_of_int k A6) 3 /\
        ~(x = NONE) /\
        (!g. g IN group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m)
             ==> ec_map g x = x)
        ==> CARD(IMAGE rho
                  (group_carrier
                    (inertia_group(subfield_generated k {},k) I
                       (subring_generated k v) m))) = 2`,
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `rho:(A->A)->int^2^2`; `v:A->bool`; `m:A->bool`; `x:(A#A)option`] THEN
  REWRITE_TAC[qbar_setting; ec_semistable_model; residual_galois_rep;
              ec_good_prime_for; ec_ap; ec_mod_rep_irreducible] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `x:(A#A)option` (cases "option")) THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x1:A` (X_CHOOSE_THEN `y1:A` SUBST_ALL_TAC)) THEN
  MATCH_MP_TAC EC_INERTIA_IMAGE_THREE_CARD_TWO_UNCOND THEN
  MAP_EVERY EXISTS_TAC
   [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `x1:A`; `y1:A`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`v':A->bool`; `m':A->bool`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The level of the newform at a prime q <> 3. A group acting on the plane   *)
(* through matrices one of which has trace -1 and determinant 1 has no       *)
(* invariant vector other than 0 (1 is not a root of X^2 + X + 1).           *)
(* ------------------------------------------------------------------------- *)

let MGSL_INVARIANTS_DIM_ZERO = prove
 (`!(H:K group) (r:K->complex^2^2) h.
        group_homomorphism (H,general_linear_group complex_ring) r /\
        h IN group_carrier H /\
        ring_matrix_trace complex_ring (r h) = --Cx(&1) /\
        ring_matrix_det complex_ring (r h) = Cx(&1)
        ==> ds_invariants_dim complex_ring H r = 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ds_invariants_dim] THEN
  SUBGOAL_THEN
   `ds_invariants complex_ring (H:K group) (r:K->complex^2^2) =
    {group_id(FST(free_module complex_ring {i | i < dimindex(:2)}))}`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`complex_ring`;
      `FST(free_module complex_ring {i | i < dimindex(:2)})`;
      `SND(free_module complex_ring {i | i < dimindex(:2)})`]
      MODULE_DIMENSION_TRIVIAL_SUBMODULE) THEN
    REWRITE_TAC[PAIR; FIELD_COMPLEX_RING; MODULE_FREE_MODULE]] THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `x:num->complex` THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`complex_ring`; `H:K group`; `r:K->complex^2^2`]
      DS_INVARIANTS_SUBMODULE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP IN_SUBGROUP_ID o
      MATCH_MP SUBMODULE_IMP_SUBGROUP o
      GEN_REWRITE_RULE (RATOR_CONV o RAND_CONV) [GSYM PAIR])] THEN
  REWRITE_TAC[ds_invariants; group_invariants; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `h:K`)) THEN
  ASM_REWRITE_TAC[matrix_action] THEN
  DISCH_THEN(MP_TAC o AP_TERM `shift_vector:(num->complex)->complex^2`) THEN
  REWRITE_TAC[SHIFT_VECTOR_UNSHIFT_VECTOR] THEN
  ABBREV_TAC `w:complex^2 = shift_vector(x:num->complex)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(w:complex^2)$1 = Cx(&0) /\ w$2 = Cx(&0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`complex_ring`; `(r:K->complex^2^2) h`; `w:complex^2`]
      RING_MATRIX_VECTOR_MUL_COMPONENTS_2) THEN
    MP_TAC(ISPECL [`complex_ring`; `(r:K->complex^2^2) h`]
      RING_MATRIX_TRACE_DET_2) THEN
    ASM_REWRITE_TAC[ring_matrix; ring_vector; ring_sub;
                    COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP UNSHIFT_VECTOR_SHIFT_VECTOR_FREE_MODULE)
  THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[FREE_MODULE; SUM_GROUP_CLAUSES; RING_ADDITIVE_GROUP; FST;
              unshift_vector; DIMINDEX_2; COMPLEX_RING_CLAUSES] THEN
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
   (ARITH_RULE `i < 2 ==> i = 0 \/ i = 1`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* A prime q <> 3 divides the level N1 exactly when the representation on    *)
(* the 3-torsion is ramified at q, and then q^2 || N1: the image of inertia  *)
(* is trivial (invariants of dimension 2) or has an element of order 3,      *)
(* whose lift has trace -1 (invariants of dimension 0).                      *)
let MGSL_LEVEL_AT_Q = prove
 (`!(k:A ring) w (rb:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) N1 q.
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
              ==> ring_matrix_det (integer_mod_ring 3) (rb sg) =
                  cyclotomic_character k 3 sg) /\
        (!l v m sg.
            prime l /\ ec_good_prime_for w l /\ ~(l = 3) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
            ==> ring_matrix_trace (integer_mod_ring 3) (rb sg) =
                ring_of_int (integer_mod_ring 3) (ec_ap w l)) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!y. y IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi y) = y) /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        prime q /\ ~(q = 3) /\
        (!v m. valuation_lies_over k (v,m) q
               ==> coprime(CARD(IMAGE rb
                     (group_carrier
                       (inertia_group (subfield_generated k {},k) I
                          (subring_generated k v) m))),q)) /\
        (!v m.
           valuation_lies_over k (v,m) q /\
           coprime(CARD(IMAGE (\t. ring_matrix_map iota (psi(rb t)))
                    (group_carrier
                      (inertia_group
                         (subfield_generated k {},k) I
                         (subring_generated k v) m))),q)
           ==> !e. q EXP e divides N1 <=>
                   e + ds_invariants_dim complex_ring
                         (inertia_group
                            (subfield_generated k {},k) I
                            (subring_generated k v) m)
                         (\t. ring_matrix_map iota (psi(rb t))) <= 2)
        ==> (q divides N1 <=>
             ~galois_rep_unramified_at (subfield_generated k {},k) I
                (general_linear_group (integer_mod_ring 3)) rb q) /\
            (q divides N1
             ==> q EXP 2 divides N1 /\ ~(q EXP 3 divides N1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qb") (CONJUNCTS_THEN2
   (LABEL_TAC "disc") (CONJUNCTS_THEN2 (LABEL_TAC "ss") (CONJUNCTS_THEN2
   (LABEL_TAC "res") (CONJUNCTS_THEN2 (LABEL_TAC "det") (CONJUNCTS_THEN2
   (LABEL_TAC "tr") (CONJUNCTS_THEN2 (LABEL_TAC "psih") (CONJUNCTS_THEN2
   (LABEL_TAC "sec") (CONJUNCTS_THEN2 (LABEL_TAC "iota") (CONJUNCTS_THEN2
   (LABEL_TAC "pq") (CONJUNCTS_THEN2 (LABEL_TAC "q3") (CONJUNCTS_THEN2
   (LABEL_TAC "tame") (LABEL_TAC "lev"))))))))))))) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},(k:A ring)) I,
      general_linear_group(integer_mod_ring 3)) (rb:(A->A)->int^2^2)`
   (LABEL_TAC "rbh") THENL
   [USE_THEN "res" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [residual_galois_rep]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},(k:A ring)) I,
      general_linear_group complex_ring)
     (\t. ring_matrix_map (iota:int#int->complex)
      ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t)))`
   (LABEL_TAC "rh") THENL
   [MATCH_MP_TAC LT_LIFTC_HOMOMORPHISM THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(v:A->bool) (m:A->bool).
      valuation_lies_over (k:A ring) (v,m) q
      ==> coprime(CARD(IMAGE (\t. ring_matrix_map (iota:int#int->complex)
            ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t)))
           (group_carrier(inertia_group (subfield_generated k {},k)
              I (subring_generated k v) m))),q)`
   (LABEL_TAC "cpr") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_INERTIA_CARD_LIFT THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    USE_THEN "tame" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~galois_rep_unramified_at (subfield_generated k {},(k:A ring)) I
       (general_linear_group (integer_mod_ring 3)) (rb:(A->A)->int^2^2) q
    ==> q divides N1 /\ q EXP 2 divides N1 /\ ~(q EXP 3 divides N1)`
   (LABEL_TAC "A") THENL
   [REWRITE_TAC[galois_rep_unramified_at; NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
     (X_CHOOSE_THEN `g:A->A` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `(g:A->A) IN group_carrier(galois_group(subfield_generated k {},k) I)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MGSG_INERTIA_IN_GALOIS THEN
      MAP_EVERY EXISTS_TAC [`v:A->bool`; `m:A->bool`] THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(rb:(A->A)->int^2^2) g IN
      group_carrier(general_linear_group(integer_mod_ring 3))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MGSG_RB_IN_GL THEN EXISTS_TAC `k:A ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:int#int#int#int#int`; `rb:(A->A)->int^2^2`; `q:num`;
      `v:A->bool`; `m:A->bool`; `g:A->A`] MGSG_RB_INERTIA_TRACE_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `(rb:(A->A)->int^2^2) g`]
      MGSG_PSI_TRACE_UNIPOTENT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `~((rb:(A->A)->int^2^2) g =
          group_id(general_linear_group(integer_mod_ring 3)))` THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP];
      DISCH_TAC] THEN
    MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `(rb:(A->A)->int^2^2) g`]
      LT_SECTION_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
      `(rb:(A->A)->int^2^2) g`] LT_LIFTC_TRACE_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "iota" (fun th ->
      REWRITE_TAC[MATCH_MP LT_IOTA_PAIR_CLAUSES th]) THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_homomorphism
       (inertia_group (subfield_generated k {},(k:A ring)) I
          (subring_generated k (v:A->bool)) (m:A->bool),
        general_linear_group complex_ring)
       (\t. ring_matrix_map (iota:int#int->complex)
        ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[inertia_group] THEN
      MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
      USE_THEN "rh" ACCEPT_TAC;
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
     [`inertia_group (subfield_generated k {},(k:A ring)) I
         (subring_generated k (v:A->bool)) (m:A->bool)`;
      `\t. ring_matrix_map (iota:int#int->complex)
        ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t))`;
      `g:A->A`] MGSL_INVARIANTS_DIM_ZERO)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    USE_THEN "lev" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cpr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN(fun th ->
      MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th))
    THEN REWRITE_TAC[EXP_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_unramified_at (subfield_generated k {},(k:A ring)) I
       (general_linear_group (integer_mod_ring 3)) (rb:(A->A)->int^2^2) q
    ==> ~(q divides N1)`
   (LABEL_TAC "B") THENL
   [REWRITE_TAC[galois_rep_unramified_at] THEN
    DISCH_THEN(LABEL_TAC "un") THEN
    MP_TAC(ISPECL [`k:A ring`; `q:num`] LT_FROBENIUS_EXISTS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
     (X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `ring_matrix_map (iota:int#int->complex)
       ((psi:int^2^2->(int#int)^2^2)
          (group_id(general_linear_group(integer_mod_ring 3)))) =
      group_id(general_linear_group complex_ring)`
    ASSUME_TAC THENL
     [USE_THEN "rbh" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      USE_THEN "rh" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
        GEN_REWRITE_RULE I [group_homomorphism]) THEN
      BETA_TAC THEN
      DISCH_THEN(fun th -> DISCH_THEN(SUBST1_TAC o SYM) THEN ACCEPT_TAC th);
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `galois_group(subfield_generated k {},(k:A ring)) I`;
      `inertia_group (subfield_generated k {},(k:A ring)) I
         (subring_generated k (v:A->bool)) (m:A->bool)`;
      `\t. ring_matrix_map (iota:int#int->complex)
        ((psi:int^2^2->(int#int)^2^2)((rb:(A->A)->int^2^2) t))`]
      DS_INVARIANTS_DIM_TRIVIAL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FIELD_COMPLEX_RING] THEN CONJ_TAC THENL
       [USE_THEN "rh" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `t:A->A` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "un" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`; `t:A->A`]) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC] THEN
    USE_THEN "lev" (MP_TAC o SPECL [`v:A->bool`; `m:A->bool`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "cpr" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[EXP_1] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "A" MP_TAC THEN USE_THEN "B" MP_TAC THEN CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The level of the newform at 3 when an inertia group at 3 has an image of  *)
(* order 2 in GL2(F_3): the nontrivial element has determinant -1, its lift  *)
(* is an involution with a line of invariants, so 3 || N1; a Frobenius       *)
(* element commutes with it and acts on that line by 1 or -1, which is the   *)
(* coefficient at 3.                                                         *)
(* ------------------------------------------------------------------------- *)

let MGSL_LEVEL_AT_THREE = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (N1:num) (f1:complex->complex) v3 m3.
        qbar_setting k /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rho /\
        (!g. g IN group_carrier
                    (galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho g) =
                 cyclotomic_character k 3 g) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!g. g IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi g) = g) /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        valuation_lies_over k (v3,m3) 3 /\
        CARD(IMAGE rho
              (group_carrier
                (inertia_group(subfield_generated k {},k) I
                   (subring_generated k v3) m3))) = 2 /\
        (!l v m.
           prime l /\ valuation_lies_over k (v,m) l /\
           coprime(CARD(IMAGE (\t. ring_matrix_map iota (psi(rho t)))
                    (group_carrier
                      (inertia_group
                         (subfield_generated k {},k) I
                         (subring_generated k v) m))),l)
           ==> (!e. l EXP e divides N1 <=>
                    e + ds_invariants_dim complex_ring
                          (inertia_group
                             (subfield_generated k {},k) I
                             (subring_generated k v) m)
                          (\t. ring_matrix_map iota (psi(rho t))) <= 2) /\
               (!s. is_frobenius_at
                      (subfield_generated k {},k) I (v,m) l s
                    ==> (!x. x IN ds_invariants complex_ring
                                   (inertia_group
                                      (subfield_generated k {},k) I
                                      (subring_generated k v) m)
                                   (\t. ring_matrix_map iota (psi(rho t)))
                             ==> matrix_action complex_ring
                                   (\t. ring_matrix_map iota
                                          (psi(rho t))) s x IN
                                 ds_invariants complex_ring
                                   (inertia_group
                                      (subfield_generated k {},k) I
                                      (subring_generated k v) m)
                                   (\t. ring_matrix_map iota
                                          (psi(rho t)))) /\
                        qcoefficient (&1) f1 l =
                        ds_invariants_trace complex_ring
                          (inertia_group
                             (subfield_generated k {},k) I
                             (subring_generated k v) m)
                          (\t. ring_matrix_map iota (psi(rho t))) s))
        ==> 3 divides N1 /\ ~(9 divides N1) /\
            (qcoefficient (&1) f1 3 = Cx(&1) \/
             qcoefficient (&1) f1 3 = --Cx(&1))`,
  let lt_gal = `galois_group(subfield_generated k {},(k:A ring)) I` in
  let lt_gf3 = `general_linear_group(integer_mod_ring 3):(int^2^2)group` in
  let lt_gc = `general_linear_group complex_ring:(complex^2^2)group` in
  let lt_ig3 = `inertia_group (subfield_generated k {},(k:A ring)) I
                 (subring_generated k (v3:A->bool)) (m3:A->bool)` in
  let lt_h3 = `group_carrier(inertia_group (subfield_generated k {},
                (k:A ring)) I (subring_generated k (v3:A->bool))
                (m3:A->bool))` in
  let lt_rl = `\s. ring_matrix_map (iota:int#int->complex)
                ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))` in
  let lt_l = `\g:int^2^2. ring_matrix_map (iota:int#int->complex)
                ((psi:int^2^2->(int#int)^2^2) g)` in
  let lt_b = `ring_matrix_map (iota:int#int->complex)
               ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) t0))` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qb") (CONJUNCTS_THEN2
   (LABEL_TAC "res") (CONJUNCTS_THEN2 (LABEL_TAC "det") (CONJUNCTS_THEN2
   (LABEL_TAC "psih") (CONJUNCTS_THEN2 (LABEL_TAC "sec") (CONJUNCTS_THEN2
   (LABEL_TAC "iota") (CONJUNCTS_THEN2 (LABEL_TAC "lo3") (CONJUNCTS_THEN2
   (LABEL_TAC "c3") (LABEL_TAC "ds1"))))))))) THEN
  (SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},(k:A ring)) I,
      general_linear_group(integer_mod_ring 3)) (rho:(A->A)->int^2^2)`
   (LABEL_TAC "rhoh") THENL
   [USE_THEN "res" (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [residual_galois_rep]);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated k {},(k:A ring)) I,
      general_linear_group complex_ring)
     (\s. ring_matrix_map (iota:int#int->complex)
      ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s)))`
   (LABEL_TAC "rh") THENL
   [MATCH_MP_TAC LT_LIFTC_HOMOMORPHISM THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC]) THEN
  (USE_THEN "qb" (STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  USE_THEN "lo3" (STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [valuation_lies_over])) THEN
  (SUBGOAL_THEN
   `group_carrier(inertia_group (subfield_generated k {},(k:A ring))
       I (subring_generated k (v3:A->bool)) (m3:A->bool)) SUBSET
    group_carrier(galois_group(subfield_generated k {},k) I)`
   (LABEL_TAC "h3G") THENL
   [REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_carrier(inertia_group (subfield_generated k {},(k:A ring))
       I (subring_generated k (v3:A->bool)) (m3:A->bool)) subgroup_of
    galois_group(subfield_generated k {},k) I`
   (LABEL_TAC "h3s") THENL
   [REWRITE_TAC[inertia_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]) THEN
  (SUBGOAL_THEN
   `group_homomorphism
     (inertia_group (subfield_generated k {},(k:A ring)) I
        (subring_generated k (v3:A->bool)) (m3:A->bool),
      general_linear_group complex_ring)
     (\s. ring_matrix_map (iota:int#int->complex)
      ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s)))`
   (LABEL_TAC "rhI") THENL
   [REWRITE_TAC[inertia_group] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED THEN
    USE_THEN "rh" ACCEPT_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!x:A->A. x IN group_carrier(galois_group(subfield_generated k
                                 {},(k:A ring)) I)
             ==> (rho:(A->A)->int^2^2) x IN
                 group_carrier(general_linear_group(integer_mod_ring 3))`
   (LABEL_TAC "rhoG") THENL
   [USE_THEN "rhoh" (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `v3:A->bool`; `m3:A->bool`]
    LT_INERTIA_THREE_CYCLOTOMIC_NONTRIVIAL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A->A` (CONJUNCTS_THEN2 (LABEL_TAC "t0H")
    (LABEL_TAC "t0c")))) THEN
  (SUBGOAL_THEN
   `(t0:A->A) IN group_carrier(galois_group(subfield_generated k
                                 {},(k:A ring)) I)`
   (LABEL_TAC "t0G") THENL
   [USE_THEN "h3G" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    USE_THEN "t0H" ACCEPT_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `ring_matrix_det (integer_mod_ring 3) ((rho:(A->A)->int^2^2) t0) =
    (&2:int)`
   (LABEL_TAC "dt0") THENL
   [MP_TAC(SPEC `ring_matrix_det (integer_mod_ring 3)
                   ((rho:(A->A)->int^2^2) t0)` LT_Z3_UNIT_CASES) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q \/ r) ==> r`) THEN
    CONJ_TAC THENL
     [USE_THEN "rhoG" (MP_TAC o SPEC `t0:A->A`) THEN
      ANTS_TAC THENL [USE_THEN "t0G" ACCEPT_TAC; ALL_TAC] THEN
      SIMP_TAC[GENERAL_LINEAR_GROUP; IN_ELIM_THM];
      USE_THEN "det" (MP_TAC o SPEC `t0:A->A`) THEN
      ANTS_TAC THENL [USE_THEN "t0G" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN USE_THEN "t0c" ACCEPT_TAC];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `~((rho:(A->A)->int^2^2) t0 =
      group_id(general_linear_group(integer_mod_ring 3)))`
   (LABEL_TAC "g0n") THENL
   [REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN(fun th ->
      USE_THEN "dt0" (MP_TAC o REWRITE_RULE[th; RING_MATRIX_DET_1])) THEN
    REWRITE_TAC[INTEGER_MOD_RING] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL
    [`galois_group(subfield_generated k {},(k:A ring)) I`;
     `general_linear_group(integer_mod_ring 3):(int^2^2)group`;
     `rho:(A->A)->int^2^2`; lt_h3; `t0:A->A`]
       GROUP_HOMOMORPHISM_IMAGE_ORDER_TWO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "rhoh" ACCEPT_TAC;
      USE_THEN "h3s" ACCEPT_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `group_carrier(general_linear_group(integer_mod_ring 3):
                                (int^2^2)group)` THEN
      CONJ_TAC THENL
       [MP_TAC LT_GL2_F3_HAS_SIZE THEN SIMP_TAC[HAS_SIZE];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A->A` THEN
        DISCH_TAC THEN USE_THEN "rhoG" MATCH_MP_TAC THEN
        USE_THEN "h3G" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      USE_THEN "c3" ACCEPT_TAC;
      USE_THEN "t0H" ACCEPT_TAC;
      USE_THEN "g0n" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "im3") (LABEL_TAC "g0sq") o
    REWRITE_RULE[GENERAL_LINEAR_GROUP])) THEN
  (SUBGOAL_THEN
   `ring_matrix_map (iota:int#int->complex)
     ((psi:int^2^2->(int#int)^2^2)(ring_matrix_1 (integer_mod_ring 3))) =
    ring_matrix_1 complex_ring`
   (LABEL_TAC "LI") THENL
   [USE_THEN "rhoh" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    USE_THEN "rh" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN BETA_TAC THEN
    DISCH_THEN(fun th -> DISCH_THEN(SUBST1_TAC o SYM) THEN ACCEPT_TAC th);
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!h:A->A.
      h IN group_carrier(inertia_group (subfield_generated k {},
             (k:A ring)) I (subring_generated k (v3:A->bool)) (m3:A->bool))
      ==> ring_matrix_map (iota:int#int->complex)
            ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) h)) =
          ring_matrix_1 complex_ring \/
          ring_matrix_map iota (psi(rho h)) =
          ring_matrix_map iota (psi(rho(t0:A->A)))`
   (LABEL_TAC "rimg") THENL
   [X_GEN_TAC `h:A->A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(rho:(A->A)->int^2^2) h = ring_matrix_1 (integer_mod_ring 3) \/
      rho h = rho(t0:A->A)`
     (DISJ_CASES_THEN SUBST1_TAC) THENL
     [SUBGOAL_THEN
       `(rho:(A->A)->int^2^2) h IN
        IMAGE rho (group_carrier(inertia_group
          (subfield_generated k {},(k:A ring)) I
          (subring_generated k (v3:A->bool)) (m3:A->bool)))`
       MP_TAC THENL
       [MATCH_MP_TAC FUN_IN_IMAGE THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      USE_THEN "im3" SUBST1_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY];
      DISJ1_TAC THEN USE_THEN "LI" ACCEPT_TAC;
      REWRITE_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(BETA_RULE(ISPECL [lt_gal; lt_gf3; lt_gc; `rho:(A->A)->int^2^2`;
                           lt_l; `t0:A->A`]
                             GROUP_HOMOMORPHISM_SQUARE_LIFT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN USE_THEN "g0sq" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "Bsq" o REWRITE_RULE[GENERAL_LINEAR_GROUP])]) THEN
  (SUBGOAL_THEN
   `ring_matrix_det complex_ring
     (ring_matrix_map (iota:int#int->complex)
       ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) t0))) =
    --Cx(&1)`
   (LABEL_TAC "dB") THENL
   [MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
      `(rho:(A->A)->int^2^2) t0`] LT_LIFTC_TRACE_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "iota" ACCEPT_TAC; USE_THEN "psih" ACCEPT_TAC;
        USE_THEN "rhoG" MATCH_MP_TAC THEN USE_THEN "t0G" ACCEPT_TAC];
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`psi:int^2^2->(int#int)^2^2`; `(rho:(A->A)->int^2^2) t0`]
      LT_SECTION_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "psih" ACCEPT_TAC; USE_THEN "sec" ACCEPT_TAC;
        USE_THEN "rhoG" MATCH_MP_TAC THEN USE_THEN "t0G" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    USE_THEN "dt0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "iota" (fun th ->
      REWRITE_TAC[MATCH_MP LT_IOTA_PAIR_CLAUSES th]) THEN
    REWRITE_TAC[int_neg_th; int_of_num_th; CX_NEG];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `CARD(IMAGE (\s. ring_matrix_map (iota:int#int->complex)
      ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s)))
      (group_carrier(inertia_group (subfield_generated k {},
         (k:A ring)) I (subring_generated k (v3:A->bool)) (m3:A->bool)))) =
    2`
   (LABEL_TAC "c3r") THENL
   [MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
      `rho:(A->A)->int^2^2`; lt_h3] LT_LIFTC_INJECTIVE_IMAGE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "iota" ACCEPT_TAC; USE_THEN "sec" ACCEPT_TAC;
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A->A` THEN
        DISCH_TAC THEN USE_THEN "rhoG" MATCH_MP_TAC THEN
        USE_THEN "h3G" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN SUBST1_TAC THEN USE_THEN "c3" ACCEPT_TAC];
    ALL_TAC]) THEN
  (USE_THEN "ds1" (MP_TAC o SPECL [`3:num`; `v3:A->bool`; `m3:A->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[PRIME_3]; USE_THEN "lo3" ACCEPT_TAC;
      USE_THEN "c3r" SUBST1_TAC THEN
      MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN
      REWRITE_TAC[PRIME_2; PRIME_3; ARITH_EQ]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iff3") (LABEL_TAC "fr3"))) THEN
  (SUBGOAL_THEN
   `ds_invariants_dim complex_ring
     (inertia_group (subfield_generated k {},(k:A ring)) I
        (subring_generated k (v3:A->bool)) (m3:A->bool))
     (\s. ring_matrix_map (iota:int#int->complex)
      ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))) = 1`
   (LABEL_TAC "d1") THENL
   [SUBGOAL_THEN
     `ds_invariants_dim complex_ring
       (inertia_group (subfield_generated k {},(k:A ring)) I
          (subring_generated k (v3:A->bool)) (m3:A->bool))
       (\s. ring_matrix_map (iota:int#int->complex)
        ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))) <= 2`
     MP_TAC THENL
     [USE_THEN "iff3" (MP_TAC o SPEC `0:num`) THEN
      REWRITE_TAC[EXP; DIVIDES_1; ADD_CLAUSES];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ds_invariants_dim complex_ring
         (inertia_group (subfield_generated k {},(k:A ring)) I
            (subring_generated k (v3:A->bool)) (m3:A->bool))
         (\s. ring_matrix_map (iota:int#int->complex)
          ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))) = 2)`
     MP_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(ISPECL [`complex_ring`; lt_ig3; lt_rl; `t0:A->A`]
        DS_INVARIANTS_DIM_FULL) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REWRITE_TAC[FIELD_COMPLEX_RING]; USE_THEN "rhI" ACCEPT_TAC;
          REWRITE_TAC[DIMINDEX_2] THEN FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "t0H" ACCEPT_TAC];
        ALL_TAC] THEN
      BETA_TAC THEN DISCH_THEN(fun th ->
        USE_THEN "dB" (MP_TAC o REWRITE_RULE[th; RING_MATRIX_DET_1])) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; GSYM CX_NEG; CX_INJ] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `~(ds_invariants_dim complex_ring
         (inertia_group (subfield_generated k {},(k:A ring)) I
            (subring_generated k (v3:A->bool)) (m3:A->bool))
         (\s. ring_matrix_map (iota:int#int->complex)
          ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))) = 0)`
     MP_TAC THENL
     [MP_TAC(ISPEC lt_b COMPLEX_MATRIX_INVOLUTION_FIXED_VECTOR) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [USE_THEN "Bsq" ACCEPT_TAC; USE_THEN "dB" ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:complex^2` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [lt_ig3; lt_rl; lt_b; `w:complex^2`]
        DS_INVARIANTS_FIXED_VECTOR) THEN
      ANTS_TAC THENL
       [BETA_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ALL_TAC] THEN
      STRIP_TAC THEN MATCH_MP_TAC DS_INVARIANTS_DIM_NONZERO THEN
      EXISTS_TAC `unshift_vector(w:complex^2)` THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REWRITE_TAC[FIELD_COMPLEX_RING];
      ALL_TAC] THEN
    ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `3 divides (N1:num) /\ ~(9 divides N1)`
   (CONJUNCTS_THEN2 (LABEL_TAC "3n1") (LABEL_TAC "9n1")) THENL
   [CONJ_TAC THENL
     [USE_THEN "iff3" (MP_TAC o SPEC `1:num`);
      USE_THEN "iff3" (MP_TAC o SPEC `2:num`)] THEN
    USE_THEN "d1" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `3:num`; `v3:A->bool`; `m3:A->bool`]
    IS_FROBENIUS_AT_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[PRIME_3];
    DISCH_THEN(X_CHOOSE_THEN `s3:A->A` (LABEL_TAC "fs3"))]) THEN
  (USE_THEN "fr3" (MP_TAC o SPEC `s3:A->A`) THEN
  ANTS_TAC THENL [USE_THEN "fs3" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inv3") (LABEL_TAC "tr3"))) THEN
  (MP_TAC(ISPECL [`k:A ring`; `3:num`; `v3:A->bool`; `m3:A->bool`; `3:num`;
                 `s3:A->A`] IS_FROBENIUS_AT_RING_OF_INTEGERS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[PRIME_3];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "fs3" (MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [th])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s3G") (LABEL_TAC "s3m") o
    REWRITE_RULE[DECOMPOSITION_GROUP; IN_ELIM_THM])) THEN
  (MP_TAC(ISPECL [`k:A ring`; `v3:A->bool`; `m3:A->bool`; `v3:A->bool`;
                 `m3:A->bool`; `s3:A->A`]
    INERTIA_GROUP_VALUATION_CONJUGATE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `(s3:A->A) o (t0:A->A) o inverse s3 IN
      group_carrier(inertia_group (subfield_generated k {},
         (k:A ring)) I (subring_generated k (v3:A->bool)) (m3:A->bool))`
     (LABEL_TAC "cj") THENL
     [GEN_REWRITE_TAC RAND_CONV [th] THEN REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `t0:A->A` THEN BETA_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "t0H" ACCEPT_TAC;
      ALL_TAC])) THEN
  (MP_TAC(ISPECL
    [lt_gal; lt_gf3; `rho:(A->A)->int^2^2`; lt_h3; `s3:A->A`; `t0:A->A`]
    GROUP_HOMOMORPHISM_CONJUGATE_COMMUTE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP; GALOIS_GROUP] THEN
    FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "cm" o REWRITE_RULE[GENERAL_LINEAR_GROUP])]) THEN
  (MP_TAC(SPEC `(rho:(A->A)->int^2^2) t0` GL2_F3_INVOLUTION_CENTRALIZER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "rhoG" MATCH_MP_TAC THEN USE_THEN "t0G" ACCEPT_TAC;
      USE_THEN "g0sq" ACCEPT_TAC;
      USE_THEN "dt0" SUBST1_TAC THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(rho:(A->A)->int^2^2) s3`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "rhoG" MATCH_MP_TAC THEN USE_THEN "s3G" ACCEPT_TAC;
      USE_THEN "cm" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "x2")]) THEN
  (MP_TAC(BETA_RULE(ISPECL [lt_gal; lt_gf3; lt_gc; `rho:(A->A)->int^2^2`;
                           lt_l; `s3:A->A`]
                             GROUP_HOMOMORPHISM_SQUARE_LIFT)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN USE_THEN "x2" ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "rs3" o REWRITE_RULE[GENERAL_LINEAR_GROUP])]) THEN
  (MP_TAC(BETA_RULE(ISPECL [lt_ig3; lt_rl; `s3:A->A`]
    DS_INVARIANTS_TRACE_INVOLUTION)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "tr3" (fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_THEN(LABEL_TAC "q3pm")) THEN
  USE_THEN "3n1" (fun th1 -> USE_THEN "9n1" (fun th2 ->
    USE_THEN "q3pm" (fun th3 -> ACCEPT_TAC(CONJ th1 (CONJ th2 th3))))));;

(* ------------------------------------------------------------------------- *)
(* The depletion at 3 of a form f1 with a character, when its coefficients   *)
(* are multiplicative at 3: f1(z) - a_3 f1(3 z) is a cusp form on Gamma_1 of *)
(* 3 times the level whose coefficients are those of f1 at the numbers prime *)
(* to 3 and 0 at the others.                                                 *)
(* ------------------------------------------------------------------------- *)

let MGSL_DEPLETE_THREE = prove
 (`!N1 (eps:num->complex) (f1:complex->complex).
        ~(N1 = 0) /\ dirichlet_character N1 eps /\
        cusp_form_char 1 N1 eps f1 /\
        (!n. qcoefficient (&1) f1 (3 * n) =
         qcoefficient (&1) f1 3 * qcoefficient (&1) f1 n)
        ==> cusp_form 1 (congruence_subgroup_1 (3 * N1))
              (\z. f1 z - qcoefficient (&1) f1 3 * f1(Cx(&3) * z)) /\
            (!n. qcoefficient (&1)
                   (\z. f1 z - qcoefficient (&1) f1 3 * f1(Cx(&3) * z)) n =
                 if coprime(n,3) then qcoefficient (&1) f1 n else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `a3 = qcoefficient (&1) (f1:complex->complex) 3` THEN
  SUBGOAL_THEN `~(3 * N1 = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `dirichlet_character (3 * N1)
      (\a. if coprime(a,3 * N1) then (eps:num->complex) a else Cx(&0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN EXISTS_TAC `N1:num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIVIDES_LMUL THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. ~(d = 0) /\ N1 * d divides 3 * N1
        ==> cusp_form 1 (congruence_subgroup_1 (3 * N1))
              (\z. (f1:complex->complex)(Cx(&d) * z))`
   (LABEL_TAC "dil") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CUSP_FORM_CHAR_GAMMA1 THEN
    EXISTS_TAC `\a. if coprime(a,3 * N1) then (eps:num->complex) a
                    else Cx(&0)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CUSP_FORM_CHAR_DILATE_LIFT THEN
    MAP_EVERY EXISTS_TAC [`N1:num`; `eps:num->complex`] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form 1 (congruence_subgroup_1 (3 * N1)) (f1:complex->complex) /\
    cusp_form 1 (congruence_subgroup_1 (3 * N1))
        (\z. (f1:complex->complex)(Cx(&3) * z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "dil" (MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[ARITH_EQ; MULT_CLAUSES; COMPLEX_MUL_LID; ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC DIVIDES_LMUL THEN REWRITE_TAC[DIVIDES_REFL];
      USE_THEN "dil" (MP_TAC o SPEC `3`) THEN
      REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN MATCH_MP_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN REWRITE_TAC[DIVIDES_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qexp1 (f1:complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC QEXP1_CUSP_CHAR THEN
    MAP_EVERY EXISTS_TAC [`1`; `N1:num`; `eps:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
           [`1`; `congruence_subgroup_1 (3 * N1)`; `f1:complex->complex`;
      `\z:complex. (a3:complex) * (f1:complex->complex)(Cx(&3) * z)`]
      CUSP_FORM_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`1`; `congruence_subgroup_1 (3 * N1)`; `a3:complex`;
      `\z:complex. (f1:complex->complex)(Cx(&3) * z)`] CUSP_FORM_CMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN
   `(\z. (f1:complex->complex) z - a3 * f1(Cx(&3) * z)) =
    (\z. Cx(&1) * f1 z + --a3 * (\z. f1(Cx(&3) * z)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MP_TAC(ISPECL [`f1:complex->complex`;
    `\z:complex. (f1:complex->complex)(Cx(&3) * z)`; `Cx(&1)`;
    `--(a3:complex)`] QCOEFF_QEXP1_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QEXP1_DILATE THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`3`; `f1:complex->complex`] QCOEFF_DILATE_QEXP1) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(n,3) <=> ~(3 divides n)` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN SIMP_TAC[PRIME_COPRIME_EQ; PRIME_3];
    ALL_TAC] THEN
  ASM_CASES_TAC `3 divides n` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients b: the coefficients of the newform f1, or of its         *)
(* depletion at 3, are the images under iota of a formal Hecke eigensystem   *)
(* over Z[sqrt -2] for chi_-3 away from the level, with the traces of the    *)
(* lift at the Frobenius elements. M is 1 (when a_3 is in the image of iota) *)
(* or 3, and g1 has the coefficients of f1 at the numbers prime to M.        *)
(* ------------------------------------------------------------------------- *)

let MGSL_COEFF_DATA = prove
 (`!(k:A ring) (rho:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (N1:num) (f1:complex->complex) (M:num)
    (g1:complex->complex).
        qbar_setting k /\
        group_homomorphism
          (galois_group(subfield_generated k {},k) I,
           general_linear_group(integer_mod_ring 3)) rho /\
        (!t. t IN group_carrier(galois_group(subfield_generated k {},k) I)
             ==> ring_matrix_det (integer_mod_ring 3) (rho t) =
                 cyclotomic_character k 3 t) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!x. x IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi x) = x) /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        ~(N1 = 0) /\ 3 divides N1 /\
        qcoefficient (&1) f1 1 = Cx(&1) /\
        (!p v m s n.
           prime p /\ ~(p divides N1) /\ valuation_lies_over k (v,m) p /\
           is_frobenius_at (subfield_generated k {},k) I (v,m) p s
           ==> qcoefficient (&1) f1 p =
               ring_matrix_trace complex_ring
                 (ring_matrix_map iota (psi(rho s))) /\
               qcoefficient (&1) f1 (p * n) +
               ring_matrix_det complex_ring
                 (ring_matrix_map iota (psi(rho s))) *
               (if p divides n then qcoefficient (&1) f1 (n DIV p) else Cx(&0))
                   =
               qcoefficient (&1) f1 p * qcoefficient (&1) f1 n) /\
        (!l n. prime l /\ l divides N1
               ==> qcoefficient (&1) f1 (l * n) =
                   qcoefficient (&1) f1 l * qcoefficient (&1) f1 n) /\
        (!l. prime l /\ l divides N1 /\ ~(l = 3)
             ==> qcoefficient (&1) f1 l = Cx(&0)) /\
        (M = 1 /\ (?x. qcoefficient (&1) f1 3 = iota x) \/ M = 3) /\
        cusp_form 1 (congruence_subgroup_1 (N1 * M)) g1 /\
        (!n. qcoefficient (&1) g1 n =
             if coprime(n,M) then qcoefficient (&1) f1 n else Cx(&0))
        ==> ?b. formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
                  (\l. if l divides N1 * M then (&0,&0)
                       else (chi_neg_three l,&0)) b /\
                (!n. qcoefficient (&1) g1 n = iota(b n)) /\
                (!p v m t.
                    prime p /\ ~(p divides 3 * N1 * M) /\
                    valuation_lies_over k (v,m) p /\
                    is_frobenius_at (subfield_generated k {},k) I (v,m) p t
                    ==> b p = ring_matrix_trace (zsqrtd_ring(--(&2)))
                                (psi(rho t)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "qb") (CONJUNCTS_THEN2
   (LABEL_TAC "rhoh") (CONJUNCTS_THEN2 (LABEL_TAC "det") (CONJUNCTS_THEN2
   (LABEL_TAC "psih") (CONJUNCTS_THEN2 (LABEL_TAC "sec") (CONJUNCTS_THEN2
   (LABEL_TAC "iota") (CONJUNCTS_THEN2 (LABEL_TAC "n1nz") (CONJUNCTS_THEN2
   (LABEL_TAC "3n1") (CONJUNCTS_THEN2 (LABEL_TAC "q11") (CONJUNCTS_THEN2
   (LABEL_TAC "hk1") (CONJUNCTS_THEN2 (LABEL_TAC "ml1") (CONJUNCTS_THEN2
   (LABEL_TAC "lvl0") (CONJUNCTS_THEN2 (LABEL_TAC "mc") (CONJUNCTS_THEN2
   (LABEL_TAC "cg1") (LABEL_TAC "qg"))))))))))))))) THEN
  ((SUBGOAL_THEN
   `formal_hecke_eigensystem complex_ring
     (\l. if l divides N1 then Cx(&0)
          else qcoefficient (&1) f1 l * qcoefficient (&1) f1 l -
              qcoefficient (&1) f1 (l * l))
     (qcoefficient (&1) f1)`
   (LABEL_TAC "fe1") THENL
   [MATCH_MP_TAC LT_HECKE_SEQUENCE_EIGENSYSTEM THEN REPEAT CONJ_TAC THENL
     [USE_THEN "q11" ACCEPT_TAC;
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `p:num`] LT_FROBENIUS_EXISTS) THEN
      ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
        (X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC))) THEN
      EXISTS_TAC `ring_matrix_det complex_ring
        (ring_matrix_map (iota:int#int->complex)
          ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s)))` THEN
      X_GEN_TAC `n:num` THEN
      USE_THEN "hk1" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
                                      `s:A->A`; `n:num`]) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(ACCEPT_TAC o CONJUNCT2)];
      USE_THEN "ml1" ACCEPT_TAC];
    ALL_TAC])) THEN
  (MP_TAC(BETA_RULE(ISPECL
   [`complex_ring`;
    `\l. if l divides N1 then Cx(&0)
         else qcoefficient (&1) f1 l * qcoefficient (&1) f1 l -
             qcoefficient (&1) f1 (l * l)`;
    `qcoefficient (&1) f1`; `M:num`] FORMAL_HECKE_EIGENSYSTEM_DEPLETE)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; USE_THEN "fe1" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[COMPLEX_RING_CLAUSES]) THEN
  SUBGOAL_THEN
   `(\n. if coprime(n,(M:num)) then qcoefficient (&1) f1 n else Cx(&0)) =
    qcoefficient (&1) g1`
   SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN BETA_TAC THEN
    USE_THEN "qg" (fun th -> REWRITE_TAC[th]);
    DISCH_THEN(LABEL_TAC "fe2")]) THEN
  ((SUBGOAL_THEN
   `!l. prime l /\ ~(l = 3) /\ ~(l divides N1)
        ==> qcoefficient (&1) f1 l * qcoefficient (&1) f1 l -
            qcoefficient (&1) f1 (l * l) =
            (iota:int#int->complex)(chi_neg_three l,&0) /\
            ?x. qcoefficient (&1) f1 l = iota x`
   (LABEL_TAC "good") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:num`] LT_FROBENIUS_EXISTS) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A->bool` (X_CHOOSE_THEN `m:A->bool`
      (X_CHOOSE_THEN `s:A->A` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
      `psi:int^2^2->(int#int)^2^2`; `l:num`; `v:A->bool`; `m:A->bool`;
      `s:A->A`] LT_DET_LIFT_CHI3) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sG") (LABEL_TAC "dchi")) THEN
    MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
      `(rho:(A->A)->int^2^2) s`] LT_LIFTC_TRACE_DET) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "iota" ACCEPT_TAC; USE_THEN "psih" ACCEPT_TAC;
        USE_THEN "rhoh" (MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "sG" ACCEPT_TAC];
      ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tr") (LABEL_TAC "dt")) THEN
    SUBGOAL_THEN `~((l:num) = 0)` ASSUME_TAC THENL
     [MATCH_MP_TAC PRIME_IMP_NZ THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "hk1" (MP_TAC o SPECL [`l:num`; `v:A->bool`; `m:A->bool`;
                                    `s:A->A`; `l:num`]) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "trl") (MP_TAC o
      SIMP_RULE[DIVIDES_REFL; DIV_REFL; ASSUME `~((l:num) = 0)`;
                ASSUME `qcoefficient (&1) f1 1 = Cx(&1)`; COMPLEX_MUL_RID]))
                THEN
    USE_THEN "dt" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "dchi" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(LABEL_TAC "hkl") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(COMPLEX_RING `x + y = z ==> z - x = (y:complex)`) THEN
      USE_THEN "hkl" ACCEPT_TAC;
      EXISTS_TAC `ring_matrix_trace (zsqrtd_ring(--(&2)))
        ((psi:int^2^2->(int#int)^2^2)((rho:(A->A)->int^2^2) s))` THEN
      USE_THEN "trl" SUBST1_TAC THEN USE_THEN "tr" ACCEPT_TAC];
    ALL_TAC])) THEN
  ((SUBGOAL_THEN `(iota:int#int->complex)(&0,&0) = Cx(&0)` (LABEL_TAC "i0")
  THENL
   [USE_THEN "iota" (MP_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    REWRITE_TAC[ZSQRTD_RING; COMPLEX_RING_CLAUSES];
    ALL_TAC])) THEN
  (SUBGOAL_THEN
   `!l. prime l
        ==> (iota:int#int->complex)
             (if l divides (N1:num) * (M:num) then (&0,&0)
              else (chi_neg_three l,&0)) =
            (if l divides M then Cx(&0) else if l divides N1 then Cx(&0)
             else qcoefficient (&1) f1 l * qcoefficient (&1) f1 l -
                  qcoefficient (&1) f1 (l * l)) /\
            ?x. qcoefficient (&1) g1 l = iota x`
   (LABEL_TAC "pf") THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(l:num) divides (N1:num) * (M:num) <=> l divides M \/ l divides N1`
     SUBST1_TAC THENL
     [SIMP_TAC[PRIME_DIVPROD_EQ; ASSUME `prime l`] THEN CONV_TAC TAUT;
      ALL_TAC] THEN
    USE_THEN "qg" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[PRIME_COPRIME_EQ; ASSUME `prime l`] THEN
    ASM_CASES_TAC `(l:num) divides M` THENL
     [REWRITE_TAC[ASSUME `(l:num) divides M`] THEN
      CONJ_TAC THENL
       [USE_THEN "i0" ACCEPT_TAC;
        EXISTS_TAC `(&0:int,&0:int)` THEN USE_THEN "i0" (ACCEPT_TAC o SYM)];
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `~((l:num) divides M)`] THEN
    ASM_CASES_TAC `(l:num) divides N1` THENL
     [REWRITE_TAC[ASSUME `(l:num) divides N1`] THEN
      CONJ_TAC THENL [USE_THEN "i0" ACCEPT_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `(l:num) = 3` THENL
       [REWRITE_TAC[ASSUME `(l:num) = 3`] THEN
        USE_THEN "mc" (DISJ_CASES_THEN2 (ACCEPT_TAC o CONJUNCT2)
         (fun th -> UNDISCH_TAC `~((l:num) divides M)` THEN
                    REWRITE_TAC[th; ASSUME `(l:num) = 3`; DIVIDES_REFL]));
        ALL_TAC] THEN
      EXISTS_TAC `(&0:int,&0:int)` THEN USE_THEN "i0" SUBST1_TAC THEN
      USE_THEN "lvl0" MATCH_MP_TAC THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ASSUME `~((l:num) divides N1)`] THEN
    SUBGOAL_THEN `~((l:num) = 3)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~((l:num) divides N1)` THEN
      REWRITE_TAC[ASSUME `(l:num) = 3`; ASSUME `3 divides (N1:num)`];
      ALL_TAC] THEN
    USE_THEN "good" (MP_TAC o SPEC `l:num`) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) ACCEPT_TAC);
    ALL_TAC]) THEN
  (SUBGOAL_THEN `!n. ?x. qcoefficient (&1) g1 n = (iota:int#int->complex) x`
   (LABEL_TAC "img") THENL
   [X_GEN_TAC `n:num` THEN ASM_CASES_TAC `(n:num) = 0` THENL
     [EXISTS_TAC `(&0:int,&0:int)` THEN USE_THEN "i0" SUBST1_TAC THEN
      REWRITE_TAC[ASSUME `(n:num) = 0`] THEN
      MATCH_MP_TAC CUSP_FORM_GAMMA1_QCOEFF_0 THEN
      MAP_EVERY EXISTS_TAC [`1:num`; `(N1:num) * (M:num)`] THEN
      USE_THEN "cg1" ACCEPT_TAC;
      ALL_TAC] THEN
    USE_THEN "fe2" (fun th -> MP_TAC(ISPECL
      [`iota:int#int->complex`; rand(rator(concl th)); `qcoefficient (&1) g1`]
      LT_HECKE_IOTA_IMAGE)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "iota" ACCEPT_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [USE_THEN "fe2" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `l:num` THEN DISCH_TAC THEN BETA_TAC THEN
      USE_THEN "pf" (MP_TAC o SPEC `l:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> CONJ_TAC THENL
        [EXISTS_TAC (rand(lhand(concl th))) THEN ACCEPT_TAC(SYM th);
         ALL_TAC]) ACCEPT_TAC);
      DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      REWRITE_TAC[ASSUME `~((n:num) = 0)`]];
    ALL_TAC]) THEN
  (USE_THEN "img" (X_CHOOSE_THEN `b:num->int#int` (LABEL_TAC "qbb") o
    REWRITE_RULE[SKOLEM_THM])) THEN
  EXISTS_TAC `b:num->int#int` THEN
  (CONJ_TAC THENL
   [USE_THEN "fe2" (fun fe2 -> MP_TAC(BETA_RULE(ISPECL
      [`iota:int#int->complex`;
       `\l. if l divides (N1:num) * (M:num)
            then (&0:int,&0:int) else (chi_neg_three l,&0:int)`;
       `b:num->int#int`; rand(rator(concl fe2)); `qcoefficient (&1) g1`]
      LT_HECKE_IOTA_TRANSFER))) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "iota" ACCEPT_TAC; USE_THEN "fe2" ACCEPT_TAC;
        USE_THEN "qbb" ACCEPT_TAC;
        X_GEN_TAC `l:num` THEN DISCH_TAC THEN
        USE_THEN "pf" (MP_TAC o SPEC `l:num`) THEN
        ANTS_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC]) THEN
  (CONJ_TAC THENL [USE_THEN "qbb" ACCEPT_TAC; ALL_TAC]) THEN
  (MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `t:A->A`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((p:num) = 3) /\ ~(p divides N1) /\ ~(p divides M)`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN DISCH_TAC THEN
    UNDISCH_TAC `~((p:num) divides 3 * (N1:num) * (M:num))` THEN
    REWRITE_TAC[] THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      REWRITE_TAC[DIVIDES_REFL];
      MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_RMUL THEN
      FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC DIVIDES_LMUL THEN MATCH_MP_TAC DIVIDES_LMUL THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "qbb" (MP_TAC o SPEC `p:num`) THEN
  USE_THEN "qg" (fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[PRIME_COPRIME_EQ; ASSUME `prime p`;
           ASSUME `~((p:num) divides M)`] THEN
  DISCH_THEN(LABEL_TAC "fp") THEN
  MP_TAC(ISPECL [`k:A ring`; `rho:(A->A)->int^2^2`;
    `psi:int^2^2->(int#int)^2^2`; `p:num`; `v:A->bool`; `m:A->bool`;
    `t:A->A`] LT_DET_LIFT_CHI3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "tG" o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`iota:int#int->complex`; `psi:int^2^2->(int#int)^2^2`;
    `(rho:(A->A)->int^2^2) t`] LT_LIFTC_TRACE_DET) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "iota" ACCEPT_TAC; USE_THEN "psih" ACCEPT_TAC;
      USE_THEN "rhoh" (MP_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN MATCH_MP_TAC THEN USE_THEN "tG" ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "trp" o CONJUNCT1)] THEN
  USE_THEN "hk1" (MP_TAC o SPECL [`p:num`; `v:A->bool`; `m:A->bool`;
                                  `t:A->A`; `0:num`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(LABEL_TAC "tp" o CONJUNCT1)] THEN
  MATCH_MP_TAC LT_IOTA_INJECTIVE THEN EXISTS_TAC `iota:int#int->complex` THEN
  CONJ_TAC THENL [USE_THEN "iota" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "fp" (SUBST1_TAC o SYM) THEN USE_THEN "tp" SUBST1_TAC THEN
  USE_THEN "trp" ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* The data from their parts, at the level N1 M with M = 1 or 3.             *)
(* ------------------------------------------------------------------------- *)

let MGSL_LT_DATA_ASSEMBLE = prove
 (`!(k:A ring) (w:int#int#int#int#int)
    (rb:(A->A)->int^2^2) (psi:int^2^2->(int#int)^2^2)
    (iota:int#int->complex) (N1:num) (f1:complex->complex)
    (M:num) (h:complex->complex) (b:num->int#int) (cf:num->complex).
        qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
        ec_semistable_model w /\ ec_mod_rep_irreducible k w 3 /\
        residual_galois_rep (subfield_generated k {},k) I
          (integer_mod_ring 3) rb /\
        IMAGE rb (group_carrier(galois_group(subfield_generated k {},k) I)) =
        group_carrier(general_linear_group(integer_mod_ring 3)) /\
        (!sg. sg IN group_carrier(galois_group(subfield_generated k {},k) I)
              ==> ring_matrix_det (integer_mod_ring 3) (rb sg) =
                  cyclotomic_character k 3 sg) /\
        (!l v m sg.
            prime l /\ ec_good_prime_for w l /\ ~(l = 3) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l sg
            ==> ring_matrix_trace (integer_mod_ring 3) (rb sg) =
                ring_of_int (integer_mod_ring 3) (ec_ap w l)) /\
        group_homomorphism (general_linear_group(integer_mod_ring 3),
                            general_linear_group(zsqrtd_ring(--(&2)))) psi /\
        (!y. y IN group_carrier(general_linear_group(integer_mod_ring 3))
             ==> ring_matrix_map lt_red (psi y) = y) /\
        ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
        ~(N1 = 0) /\ 3 divides N1 /\
        f1 IN hecke_newforms (&1) N1 /\
        f1 IN cusp_forms_character (&1) N1 (mgs_chi3 N1) /\
        (!p v m sg.
            prime p /\ ~(p divides N1) /\ valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p sg
            ==> qcoefficient (&1) f1 p =
                ring_matrix_trace complex_ring
                  (ring_matrix_map iota (psi(rb sg)))) /\
        (!q. prime q /\ ~(q = 3)
             ==> (q divides N1 <=>
                  ~galois_rep_unramified_at (subfield_generated k {},k) I
                     (general_linear_group (integer_mod_ring 3)) rb q) /\
                 (q divides N1
                  ==> q EXP 2 divides N1 /\ ~(q EXP 3 divides N1))) /\
        ~(M = 0) /\ (!q. prime q /\ q divides M ==> q = 3) /\
        formal_hecke_eigensystem (zsqrtd_ring(--(&2)))
          (\l. if l divides N1 * M then (&0,&0) else (chi_neg_three l,&0))
          b /\
        cusp_form 1 (congruence_subgroup_1 (N1 * M)) h /\
        (!j. qcoefficient (&1) h j = iota(b j)) /\
        (!z. z IN upper_halfplane
             ==> h z = vsum {d | d divides M}
                            (\d. cf d * f1(Cx(&d) * z))) /\
        (!p v m sg.
            prime p /\ ~(p divides 3 * N1 * M) /\
            valuation_lies_over k (v,m) p /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) p sg
            ==> b p = ring_matrix_trace (zsqrtd_ring(--(&2))) (psi(rb sg))) /\
        (3 EXP 2 divides N1 * M ==> ec_no_inertia_fixed_torsion k w 3)
        ==> mgs_lt_data k w rb psi iota N1 f1 (N1 * M) b h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[mgs_lt_data] THEN
  ASM_SIMP_TAC[DIV_MULT; MULT_EQ_0] THEN
  CONJ_TAC THENL [CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  EXISTS_TAC `cf:num->complex` THEN ASM_REWRITE_TAC[]);;

the_interface := mg_s_ltdata_saved_interface;;
type_invention_error := mg_s_ltdata_saved_tie;;
