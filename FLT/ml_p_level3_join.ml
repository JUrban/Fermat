(* ========================================================================= *)
(* Modularity lifting, at p = 3: THE LEVEL OF A RESIDUALLY MODULAR           *)
(* SEMISTABLE CURVE CAN BE LOWERED FROM 3^e M' (e >= 2, 3 NOT DIVIDING M')   *)
(* TO 3 M' WHEN NO INERTIA GROUP AT 3 FIXES A NONZERO 3-TORSION POINT.       *)
(*                                                                           *)
(*   ML_ATP_LEVEL3   k a Q-bar, w a semistable integral model with nonzero   *)
(*     discriminant and irreducible 3-torsion, no nonzero 3-torsion point    *)
(*     fixed by an inertia group at 3, residually modular at 3 of a level M  *)
(*     > 0 divisible by 9. Then M = 3^e M' with 3 not dividing M', and w is  *)
(*     residually modular at 3 of level 3 M'.                                *)
(*   ML_ATP_TWIST3   w semistable with irreducible 3-torsion and the same    *)
(*     inertia clause, 3 not dividing M', Sp a finite set that contains 3,   *)
(*     the primes of M' and the bad primes of w. Then no normalized          *)
(*     eigenform h of weight 2 for Gamma0(3 M') has a_l(h) = l a_l(w)        *)
(*     modulo a maximal ideal over 3 of the ring of algebraic integers for   *)
(*     all primes l outside Sp (the last step of FLT/ml_p_level3.ml;         *)
(*     its lemma MLL3_TWIST3_OLD, the case of a newform of level prime to    *)
(*     3, rests on the flatness at 3 of the Galois representations of        *)
(*     eigenforms when 3 does not divide the level: MG_PA_FLAT3 of           *)
(*     FLT/mg_pa_flat.ml, a file that loads FLT/ml_p_level3.ml).             *)
(*                                                                           *)
(* The proof. Let Sp be the set of the primes that are bad for w, equal to   *)
(* 3, or divide M': a finite set. The dictionary between eigenforms and      *)
(* eigenclasses (ML_AUT_DICT_UP of FLT/ml_aut_dict.ml) turns the             *)
(* residual modularity of level M into a nonzero class of                    *)
(* Hom(Gamma0(3^e M'),Z/3) that is an eigenvector of the T_l, l a prime      *)
(* outside Sp, with the eigenvalues a_l(w) mod 3. The devissage of the level *)
(* (ML_DEV3 of FLT/ml_p_dev3.ml) gives such a class at level 3 M', for       *)
(* the same eigenvalues or for the eigenvalues l a_l(w). The system a_l(w)   *)
(* mod 3 is not Eisenstein (ML_AUT_NE); so the twisted system l a_l(w) is    *)
(* not Eisenstein either: an l = 1 mod 3 m0 with a_l(w) <> l + 1 mod 3 has   *)
(* l a_l(w) = a_l(w). In the first case the dictionary (ML_AUT_DICT_DOWN)    *)
(* gives an eigenform of level 3 M' congruent to w outside Sp, which is the  *)
(* claim, as a prime l outside Sp does not divide 3 M'. In the second case   *)
(* it gives an eigenform h of level 3 M' with a_l(h) = l a_l(w) modulo a     *)
(* maximal ideal over 3 for all primes l outside Sp, which ML_ATP_TWIST3     *)
(* excludes.                                                                 *)
(*                                                                           *)
(* No new constant; nothing is assumed. The file pins the numeral priorities *)
(* after its needs lines and restores the interface at its end.              *)
(* ========================================================================= *)

let ml_p_level3_join_saved_tie = !type_invention_error;;
(* The needs lines, each with one cited theorem or constant of that file:    *)
(*   FLT/ml_p_level3.ml          ML_ATP_TWIST3_GAL, MLL3_TWIST3_NEW          *)
(*   FLT/ml_p_dev3.ml            ML_DEV3                                     *)
(*   FLT/ml_aut_dict.ml          ML_AUT_NE, ML_AUT_DICT_UP,                  *)
(*                                    ML_AUT_DICT_DOWN                       *)
(*   FLT/ml_aut_defs.ml          the constants ml_h1_eigen,                  *)
(*                                    ml_theta_int, ml_non_eisenstein        *)
(*   FLT/ml_aut_modular_defs.ml  the constant ml_res_modular                 *)
(*   FLT/mfnotions.ml            the constant                                *)
(*                                    ec_residually_modular_of_level         *)
(*   FLT/mg_pa_flat.ml           MG_PA_FLAT3                                 *)
(* ml_p_level3.ml comes first. The calls of prioritize give the files that   *)
(* ml_p_dev3.ml then reads and the files that ml_aut_dict.ml then reads the  *)
(* order of the numeral priorities that they have in fresh loads of these    *)
(* two files. The three lines after them read nothing new; the last line     *)
(* reads the one file mg_pa_flat.ml.                                         *)
type_invention_error := false;;
needs "FLT/ml_p_level3.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_p_dev3.ml";;
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
needs "FLT/ml_aut_dict.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_defs.ml";;
type_invention_error := false;;
needs "FLT/ml_aut_modular_defs.ml";;
type_invention_error := false;;
needs "FLT/mfnotions.ml";;
type_invention_error := false;;
needs "FLT/mg_pa_flat.ml";;
type_invention_error := true;;

let ml_p_level3_join_saved_interface = !the_interface;;
prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Arithmetic: the level, congruences, the set of primes.                    *)
(* ------------------------------------------------------------------------- *)

let MLL3_LEVEL_SPLIT = prove
 (`!M. ~(M = 0) /\ 3 EXP 2 divides M
       ==> ?e M'. M = 3 EXP e * M' /\ ~(3 divides M') /\ 1 <= e /\
                  ~(M' = 0)`,
  GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `m:num` MP_TAC
   (SPECL [`M:num`; `3`] INDEX_DECOMPOSITION) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`index 3 M`; `m:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`] THEN DISCH_TAC THEN
    UNDISCH_TAC `3 EXP index 3 M * m = M` THEN
    ASM_REWRITE_TAC[EXP; MULT_CLAUSES] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(3 divides M)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIVIDES_TRANS THEN EXISTS_TAC `3 EXP 2` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[divides] THEN
    EXISTS_TAC `3` THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `3 EXP index 3 M * 0 = M` THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ASM_MESON_TAC[]]);;

let MLL3_CONG_SPLIT = prove
 (`!l m n. (l == 1) (mod (n * m))
           ==> (l == 1) (mod m) /\ (l == 1) (mod n)`,
  NUMBER_TAC);;

let MLL3_PRIME_DIVIDES_3_MUL = prove
 (`!q e M'. prime q /\ q divides 3 EXP e * M'
            ==> q = 3 \/ q divides M'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `3 EXP e`; `M':num`] PRIME_DIVPROD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
  DISJ1_TAC THEN
  MP_TAC(SPECL [`q:num`; `3`] DIVIDES_PRIME_PRIME) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC PRIME_DIVEXP THEN EXISTS_TAC `e:num` THEN
  ASM_REWRITE_TAC[]);;

let MLL3_FINITE_SP = prove
 (`!w M'. ~(ec_disc(integer_ring,w) = &0) /\ ~(M' = 0)
          ==> FINITE {l | prime l /\
                          (~ec_good_prime_for w l \/ l = 3 \/
                           l divides M')}`,
  REWRITE_TAC[FORALL_PAIR_THM; ec_good_prime_for] THEN
  MAP_EVERY X_GEN_TAC
   [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `M':num`] THEN
  STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{d:num | (&d:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)} UNION
    {3} UNION {d | d divides M'}` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_SING; FINITE_NUM_INT_DIVISORS;
               FINITE_DIVISORS] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM; IN_SING] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The system of eigenvalues given by integers, and complex coefficients.    *)
(* ------------------------------------------------------------------------- *)

let MLL3_THETA_INT = prove
 (`!(k:K ring) c l. ml_theta_int k c (INL l) = ring_of_int k (c l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ml_theta_int; OUTL] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MLL3_CX_INT_MUL = prove
 (`!l a. Cx(real_of_int(&l * a)) = Cx(&l) * Cx(real_of_int a)`,
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Residual modularity of a curve and of the system of integers a_l(w): the  *)
(* two notions differ in the set of primes that is left out.                 *)
(* ------------------------------------------------------------------------- *)

let MLL3_RES_MODULAR_UP = prove
 (`!w p M sp.
     ec_residually_modular_of_level w p M /\
     (!l. prime l /\ ~(l IN sp) /\ ~(l divides M)
          ==> ec_good_prime_for w l /\ ~(l = p))
     ==> ml_res_modular p M sp (ec_ap w)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_residually_modular_of_level; ml_res_modular] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:complex->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let MLL3_RES_MODULAR_DOWN = prove
 (`!w p M sp.
     ml_res_modular p M sp (ec_ap w) /\
     (!l. prime l /\ ec_good_prime_for w l /\ ~(l divides M) /\ ~(l = p)
          ==> ~(l IN sp))
     ==> ec_residually_modular_of_level w p M`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ec_residually_modular_of_level; ml_res_modular] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:complex->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The case of a level N0 prime to 3. rho is an adic representation over O   *)
(* with the Frobenius traces of h0 (ML_RESREP_EIGENFORM_ADIC gives one). Its *)
(* reduction is equivalent to r (equal characteristic polynomials at the     *)
(* Frobenius elements, r absolutely irreducible). The theorem MG_PA_FLAT3,   *)
(* at the points of the Hecke algebra of level N0, makes rho flat at 3; so   *)
(* its reduction is flat, and so is r (GALOIS_REP_FLAT_AT_EQUIV), against    *)
(* ML_ATP_TWIST3_GAL.                                                        *)
(* ------------------------------------------------------------------------- *)

let MLL3_TWIST3_OLD = prove
 (`!(k:A ring) A1 A2 A3 A4 A6 P Q N0 (h0:complex->complex) Sp (O:R ring) j
    (s0:complex->bool) (iota:complex->R) (rho:(A->A)->R^2^2)
    (r:(A->A)->(R->bool)^2^2).
        (!q v m t.
            prime q /\ ~(q = 3) /\ ec_good_prime_for (A1,A2,A3,A4,A6) q /\
            valuation_lies_over k (v,m) q /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) q t
            ==> ring_matrix_trace (quotient_ring O j) (r t) =
                ring_of_int (quotient_ring O j)
                            (&q * ec_ap (A1,A2,A3,A4,A6) q) /\
                ring_matrix_det (quotient_ring O j) (r t) =
                ring_of_num (quotient_ring O j) q) /\
        (!sg c. sg IN group_carrier
                       (galois_group(subfield_generated k {},k) I) /\
                (!y. y IN ring_carrier k /\ ring_pow k y 3 = ring_1 k
                     ==> sg y = ring_pow k y c)
                ==> r sg = ring_matrix_mul (quotient_ring O j)
                             (ring_matrix_scalar (quotient_ring O j)
                               (ring_of_num (quotient_ring O j) c))
                             (ring_matrix_map
                               (ring_of_int (quotient_ring O j))
                               (ec_galois_rep
                                 (k,ring_of_int k A1,ring_of_int k A2,
                                  ring_of_int k A3,ring_of_int k A4,
                                  ring_of_int k A6) 3 (P,Q) sg))) /\
        (!l. prime l /\ ~(l IN Sp)
             ==> ring_coset O j (iota (qcoefficient (&1) h0 l)) =
                 ring_of_int (quotient_ring O j)
                             (&l * ec_ap (A1,A2,A3,A4,A6) l)) /\
        (!l v m t.
            prime l /\ ~(l divides N0) /\ ~(l = 3) /\
            valuation_lies_over k (v,m) l /\
            is_frobenius_at (subfield_generated k {},k) I (v,m) l t
            ==> ring_matrix_trace O (rho t) = iota (qcoefficient (&1) h0 l) /\
                ring_matrix_det O (rho t) = ring_of_num O l) /\
        qbar_setting k /\ ~(ec_disc(integer_ring,A1,A2,A3,A4,A6) = &0) /\
        ec_semistable_model (A1,A2,A3,A4,A6) /\
        ec_no_inertia_fixed_torsion k (A1,A2,A3,A4,A6) 3 /\
        ec_torsion_basis (k,ring_of_int k A1,ring_of_int k A2,ring_of_int k A3,
                          ring_of_int k A4,ring_of_int k A6) 3 (P,Q) /\
        ~(N0 = 0) /\ gamma0_normalized_eigenform N0 2 h0 /\
        FINITE Sp /\ 3 IN Sp /\
        (!q. prime q /\ q divides N0 ==> q IN Sp) /\
        (!q. prime q /\ ~(ec_good_prime_for (A1,A2,A3,A4,A6) q)
             ==> q IN Sp) /\
        ~(3 divides N0) /\
        DVR O /\ maximal_ideal O j /\ adically_complete O j /\
        FINITE(ring_carrier(quotient_ring O j)) /\ ring_char O = 0 /\
        ring_of_num O 3 IN j /\
        s0 subring_of complex_ring /\ (!n. qcoefficient (&1) h0 n IN s0) /\
        ring_homomorphism(subring_generated complex_ring s0,O) iota /\
        galois_rep_adic (subfield_generated k {},k) I O j rho /\
        residual_galois_rep (subfield_generated k {},k) I
          (quotient_ring O j) r /\
        galois_rep_absolutely_irreducible (subfield_generated k {},k) I
          (quotient_ring O j) r
        ==> F`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ
    (tryfind (MATCH_MP (INST_TYPE [`:R`,`:P`] MG_PA_FLAT3)) (CONJUNCTS th))
    th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g2")
   (CONJUNCTS_THEN2 (LABEL_TAC "frob")
     (CONJUNCTS_THEN2 (LABEL_TAC "tw")
       (CONJUNCTS_THEN2 (LABEL_TAC "cong")
         (CONJUNCTS_THEN2 (LABEL_TAC "rhotr") STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MAXIMAL_IMP_RING_IDEAL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `O:R ring`; `j:R->bool`; `s0:complex->bool`;
    `iota:complex->R`; `rho:(A->A)->R^2^2`;
    `qcoefficient (&1) (h0:complex->complex)`; `N0:num`; `3`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MLL3_PRIME_3]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rbtr")))))) THEN
  ABBREV_TAC `kf = quotient_ring (O:R ring) j` THEN
  ABBREV_TAC
   `rbar = \t:A->A. ring_matrix_map (ring_coset (O:R ring) j)
                                    ((rho:(A->A)->R^2^2) t)` THEN
  SUBGOAL_THEN
   `group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group kf) (r:(A->A)->(R->bool)^2^2) /\
    galois_rep_finite_level (subfield_generated (k:A ring) {},k) I
      (general_linear_group kf) (r:(A->A)->(R->bool)^2^2) /\
    group_homomorphism
     (galois_group(subfield_generated (k:A ring) {},k) I,
      general_linear_group kf) (rbar:(A->A)->(R->bool)^2^2) /\
    galois_rep_finite_level (subfield_generated (k:A ring) {},k) I
      (general_linear_group kf) (rbar:(A->A)->(R->bool)^2^2)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[residual_galois_rep]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_equiv (subfield_generated (k:A ring) {},k) I kf
      (r:(A->A)->(R->bool)^2^2) rbar`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_EQUIV_OF_CHARPOLY_FROBENIUS_UNCOND THEN
    EXISTS_TAC `Sp UNION {l:num | l divides N0}` THEN
    ASM_REWRITE_TAC[FINITE_UNION] THEN ASM_SIMP_TAC[FINITE_DIVISORS] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ec_good_prime_for (A1,A2,A3,A4,A6) p` ASSUME_TAC THENL
     [UNDISCH_TAC
       `!q. prime q /\ ~(ec_good_prime_for (A1,A2,A3,A4,A6) q)
            ==> q IN Sp` THEN
      DISCH_THEN(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(p = 3)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(3 IN (Sp:num->bool))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(f:A->A) IN
      group_carrier(galois_group(subfield_generated (k:A ring) {},k) I)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `is_frobenius_at (subfield_generated (k:A ring) {},k) I
          ((v:A->bool),(m:A->bool)) p (f:A->A)` THEN
      SIMP_TAC[is_frobenius_at; DECOMPOSITION_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`kf:(R->bool)ring`; `(r:(A->A)->(R->bool)^2^2) f`;
      `(rbar:(A->A)->(R->bool)^2^2) f`] RING_MATRIX_CHARPOLY_EQ_2) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    mll3_use_tac "frob" [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    EXPAND_TAC "rbar" THEN REWRITE_TAC[] THEN
    mll3_use_tac "rbtr" [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    USE_THEN "cong" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_absolutely_irreducible (subfield_generated (k:A ring) {},k) I
      kf (rbar:(A->A)->(R->bool)^2^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_ABSOLUTELY_IRREDUCIBLE_EQUIV THEN
    EXISTS_TAC `r:(A->A)->(R->bool)^2^2` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N0:num`; `N0:num`; `Sp:num->bool`; `O:R ring`; `h0:complex->complex`;
    `iota:complex->R`] MLPT_POINT_OF_NEWFORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIVIDES_REFL] THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_SUBRING_GENERATED_RESTRICT THEN
    EXISTS_TAC `s0:complex->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_GSPEC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `chi:((complex->complex)->complex->complex)->R`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chi"))) THEN
  mll3_use_tac "g2" [`N0:num`; `Sp:num->bool`] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`O:R ring`; `j:R->bool`;
    `\p:num. (chi:((complex->complex)->complex->complex)->R)
             (heckerest N0 (hecke p 2))`;
    `chi:((complex->complex)->complex->complex)->R`]) THEN
  BETA_TAC THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `rho:(A->A)->R^2^2`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 3)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(3 IN (Sp:num->bool))` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    mll3_use_tac "rhotr" [`p:num`; `v:A->bool`; `m:A->bool`; `f:A->A`] THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN USE_THEN "chi" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [galois_rep_adic]) THEN
  MP_TAC(ISPECL [`k:A ring`; `3`] RAT_LOCALIZED_AT_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `galois_rep_flat_at (subfield_generated (k:A ring) {},k) I kf {ring_0 kf}
      (rbar:(A->A)->(R->bool)^2^2) 3`
  ASSUME_TAC THENL
   [EXPAND_TAC "rbar" THEN
    MATCH_MP_TAC GALOIS_REP_FLAT_AT_BASE_CHANGE THEN
    MAP_EVERY EXISTS_TAC [`O:R ring`; `j:R->bool`] THEN
    ASM_REWRITE_TAC[MLL3_PRIME_3] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "kf" THEN MATCH_MP_TAC RING_HOMOMORPHISM_RING_COSET THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[QUOTIENT_RING; RING_IDEAL_0; SIMPLE_IMAGE] THEN
      MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `g:A->A` THEN DISCH_TAC THEN
      MATCH_MP_TAC GENERAL_LINEAR_GROUP_HOMOMORPHISM_RING_MATRIX THEN
      EXISTS_TAC `galois_group(subfield_generated (k:A ring) {},k) I` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_rep_flat_at (subfield_generated (k:A ring) {},k) I kf {ring_0 kf}
      (r:(A->A)->(R->bool)^2^2) 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GALOIS_REP_FLAT_AT_EQUIV THEN
    EXISTS_TAC `rbar:(A->A)->(R->bool)^2^2` THEN
    ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
    MATCH_MP_TAC GALOIS_REP_EQUIV_SYM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&3:int) divides ec_disc(integer_ring,A1,A2,A3,A4,A6)
    ==> ~((&3:int) divides ec_c4(integer_ring,A1,A2,A3,A4,A6))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ec_semistable_model (A1,A2,A3,A4,A6)` THEN
    REWRITE_TAC[ec_semistable_model] THEN
    DISCH_THEN(MP_TAC o SPEC `3`) THEN REWRITE_TAC[MLL3_PRIME_3];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL
   [`k:A ring`; `kf:(R->bool)ring`; `ring_of_int (kf:(R->bool)ring)`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `P:(A#A)option`;
    `Q:(A#A)option`; `r:(A->A)->(R->bool)^2^2`] ML_ATP_TWIST3_GAL) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_MOD_RING_OF_INT;
                  DIVIDES_REFL]);;

(* ------------------------------------------------------------------------- *)
(* THE TWIST IS EXCLUDED.                                                    *)
(* ------------------------------------------------------------------------- *)

let ML_ATP_TWIST3 = prove
 (`!(k:A ring) w M' Sp h m.
     qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
     ec_semistable_model w /\
     ec_mod_rep_irreducible k w 3 /\
     ec_no_inertia_fixed_torsion k w 3 /\
     ~(M' = 0) /\ ~(3 divides M') /\ FINITE Sp /\ 3 IN Sp /\
     (!q. prime q /\ q divides M' ==> q IN Sp) /\
     (!q. prime q /\ ~(ec_good_prime_for w q) ==> q IN Sp) /\
     gamma0_normalized_eigenform (3 * M') 2 h /\
     maximal_ideal (ring_of_integers complex_ring) m /\ Cx(&3) IN m /\
     (!l. prime l /\ ~(l IN Sp)
          ==> qcoefficient (&1) h l IN
              ring_carrier(ring_of_integers complex_ring) /\
              ring_sub (ring_of_integers complex_ring) (qcoefficient (&1) h l)
                (Cx(&l) * Cx(real_of_int(ec_ap w l))) IN m)
     ==> F`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `M':num`;
    `Sp:num->bool`; `h:complex->complex`; `m:complex->bool`] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (butlast ths) THEN LABEL_TAC "congh" (last ths)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [qbar_setting]) THEN
  MP_TAC(ISPECL [`3 * M'`; `h:complex->complex`] ML_PT_NEWFORM) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num`
   (X_CHOOSE_THEN `h0:complex->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(N0 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides 3 * M'` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO; MULT_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. prime q /\ q divides N0 ==> q IN Sp` ASSUME_TAC THENL
   [X_GEN_TAC `q:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`q:num`; `N0:num`; `M':num`] MLL3_PRIME_DIVIDES_LEVEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      UNDISCH_TAC `!q. prime q /\ q divides M' ==> q IN Sp` THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN Sp)
        ==> ring_sub (ring_of_integers complex_ring) (qcoefficient (&1) h0 l)
              (Cx(real_of_int(&l * ec_ap (A1,A2,A3,A4,A6) l))) IN m`
  (LABEL_TAC "c0") THENL
   [X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(l divides 3 * M')` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_DIVPROD_EQ; DIVIDES_PRIME_PRIME; MLL3_PRIME_3] THEN
      REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC `~(3 IN (Sp:num->bool))` THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN UNDISCH_TAC `~((l:num) IN Sp)` THEN REWRITE_TAC[] THEN
        UNDISCH_TAC `!q. prime q /\ q divides M' ==> q IN Sp` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `qcoefficient (&1) h0 l =
        qcoefficient (&1) (h:complex->complex) l`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
    mll3_use_tac "congh" [`l:num`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `N0:num`; `h0:complex->complex`; `m:complex->bool`; `3`]
   ML_RESREP_EIGENFORM_ADIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MLL3_PRIME_3]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->bool`
   (X_CHOOSE_THEN `O:(num->num->complex->bool) ring`
    (X_CHOOSE_THEN `j:(num->num->complex->bool)->bool`
     (X_CHOOSE_THEN `iota:complex->num->num->complex->bool`
      (X_CHOOSE_THEN `rho:(A->A)->(num->num->complex->bool)^2^2`
        STRIP_ASSUME_TAC))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `O:(num->num->complex->bool) ring`;
    `j:(num->num->complex->bool)->bool`; `s0:complex->bool`;
    `iota:complex->num->num->complex->bool`;
    `rho:(A->A)->(num->num->complex->bool)^2^2`;
    `qcoefficient (&1) (h0:complex->complex)`; `N0:num`; `3`]
   ML_RESREP_ADIC_RESIDUAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[MLL3_PRIME_3]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (K ALL_TAC))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`; `3`]
   ML_RESREP_BASIS_EXISTS) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(A#A)option` (X_CHOOSE_TAC `Q:(A#A)option`)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `quotient_ring (O:(num->num->complex->bool) ring) j`;
    `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
    `P:(A#A)option`; `Q:(A#A)option`] MLL3_TWISTED_REP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN
   `r:(A->A)->((num->num->complex->bool)->bool)^2^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!l. prime l /\ ~(l IN Sp)
        ==> ring_coset (O:(num->num->complex->bool) ring) j
              ((iota:complex->num->num->complex->bool)
                 (qcoefficient (&1) (h0:complex->complex) l)) =
            ring_of_int (quotient_ring O j)
                        (&l * ec_ap (A1,A2,A3,A4,A6) l)`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`quotient_ring (O:(num->num->complex->bool) ring) j`;
      `s0:complex->bool`;
      `\x:complex. ring_coset (O:(num->num->complex->bool) ring) j
                     ((iota:complex->num->num->complex->bool) x)`;
      `m:complex->bool`; `qcoefficient (&1) (h0:complex->complex) l`;
      `&l * ec_ap (A1,A2,A3,A4,A6) l`] ML_RESREP_CONGRUENCE_HOM) THEN
    ASM_SIMP_TAC[] THEN
    TRY(DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "c0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);
    ALL_TAC] THEN
  ASM_CASES_TAC `3 divides N0` THENL
   [MATCH_MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `P:(A#A)option`; `Q:(A#A)option`; `N0:num`; `h0:complex->complex`;
      `Sp:num->bool`; `O:(num->num->complex->bool) ring`;
      `j:(num->num->complex->bool)->bool`; `s0:complex->bool`;
      `iota:complex->num->num->complex->bool`;
      `r:(A->A)->((num->num->complex->bool)->bool)^2^2`]
     MLL3_TWIST3_NEW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `~(3 divides M')` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MLL3_SQUARE_DIVIDES THEN EXISTS_TAC `N0:num` THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    MATCH_MP_TAC(ISPECL
     [`k:A ring`; `A1:int`; `A2:int`; `A3:int`; `A4:int`; `A6:int`;
      `P:(A#A)option`; `Q:(A#A)option`; `N0:num`; `h0:complex->complex`;
      `Sp:num->bool`; `O:(num->num->complex->bool) ring`;
      `j:(num->num->complex->bool)->bool`; `s0:complex->bool`;
      `iota:complex->num->num->complex->bool`;
      `rho:(A->A)->(num->num->complex->bool)^2^2`;
      `r:(A->A)->((num->num->complex->bool)->bool)^2^2`]
     MLL3_TWIST3_OLD) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* THE LEVEL IS LOWERED TO 3 M'.                                             *)
(* ------------------------------------------------------------------------- *)

let ML_ATP_LEVEL3 = prove
 (`!(k:A ring) w M.
     qbar_setting k /\ ~(ec_disc(integer_ring,w) = &0) /\
     ec_semistable_model w /\
     ec_mod_rep_irreducible k w 3 /\ 0 < M /\
     ec_residually_modular_of_level w 3 M /\ 3 EXP 2 divides M /\
     ec_no_inertia_fixed_torsion k w 3
     ==> ?e M'. M = 3 EXP e * M' /\ ~(3 divides M') /\
                ec_residually_modular_of_level w 3 (3 * M')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `M:num` MLL3_LEVEL_SPLIT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `0 < M` THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `M':num`
   (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`e:num`; `M':num`] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Sp = {l | prime l /\
              (~ec_good_prime_for w l \/ l = 3 \/ l divides M')}` THEN
  SUBGOAL_THEN
   `FINITE(Sp:num->bool) /\ 3 IN Sp /\
    (!q. prime q /\ q divides M' ==> q IN Sp) /\
    (!q. prime q /\ ~(ec_good_prime_for w q) ==> q IN Sp) /\
    (!q. prime q /\ q divides 3 * M' ==> q IN Sp) /\
    (!q. prime q /\ q divides 3 EXP e * M' ==> q IN Sp) /\
    (!l. prime l /\ ~(l IN Sp) ==> ec_good_prime_for w l /\ ~(l = 3)) /\
    (!l. prime l /\ ec_good_prime_for w l /\ ~(l divides 3 * M') /\
         ~(l = 3)
         ==> ~(l IN Sp))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Sp" THEN REWRITE_TAC[IN_ELIM_THM; MLL3_PRIME_3] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MLL3_FINITE_SP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    SMT_TAC[MLL3_PRIME_DIVIDES_LEVEL; MLL3_PRIME_DIVIDES_3_MUL;
              DIVIDES_REFL; DIVIDES_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `field(integer_mod_ring 3) /\ ring_char(integer_mod_ring 3) = 3`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; INTEGER_MOD_RING_CHAR;
                MLL3_PRIME_3];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `3`; `integer_mod_ring 3`;
    `Sp:num->bool`] ML_AUT_NE) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3; ARITH_EQ] THEN
  DISCH_THEN(LABEL_TAC "ne") THEN
  MP_TAC(ISPECL
   [`3`; `3 EXP e * M'`; `Sp:num->bool`; `ec_ap w`; `integer_mod_ring 3`]
   ML_AUT_DICT_UP) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MLL3_RES_MODULAR_UP THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ml_h1_eigen; MLL3_THETA_INT] THEN
  DISCH_THEN(fun th ->
    MP_TAC(ISPECL
     [`integer_mod_ring 3`;
      `\l:num. ring_of_int (integer_mod_ring 3) (ec_ap w l)`;
      `Sp:num->bool`; `e:num`; `M':num`] ML_DEV3) THEN
    ASM_REWRITE_TAC[RING_OF_INT] THEN
    ANTS_TAC THENL
     [MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN
      STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      ALL_TAC]) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
   [MATCH_MP_TAC MLL3_RES_MODULAR_DOWN THEN EXISTS_TAC `Sp:num->bool` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`3`; `3 * M'`; `Sp:num->bool`; `ec_ap w`; `integer_mod_ring 3`]
     ML_AUT_DICT_DOWN) THEN
    ASM_REWRITE_TAC[MLL3_PRIME_3; MULT_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[ml_h1_eigen; MLL3_THETA_INT] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`3`; `3 * M'`; `Sp:num->bool`; `\l:num. &l * ec_ap w l`;
    `integer_mod_ring 3`] ML_AUT_DICT_DOWN) THEN
  ASM_REWRITE_TAC[MLL3_PRIME_3; MULT_EQ_0; ARITH_EQ] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[ml_non_eisenstein; MLL3_THETA_INT] THEN
      X_GEN_TAC `m0:num` THEN DISCH_TAC THEN
      USE_THEN "ne" (MP_TAC o SPEC `3 * m0` o
        REWRITE_RULE[ml_non_eisenstein; MLL3_THETA_INT]) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`l:num`; `m0:num`; `3`] MLL3_CONG_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[RING_OF_INT_MUL; RING_OF_INT_OF_NUM] THEN
      SUBGOAL_THEN
       `ring_of_num (integer_mod_ring 3) l = ring_1 (integer_mod_ring 3)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM RING_OF_NUM_1; RING_OF_NUM_EQ;
                    INTEGER_MOD_RING_CHAR] THEN
        ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[RING_MUL_LID; RING_OF_INT]];
      REWRITE_TAC[ml_h1_eigen; MLL3_THETA_INT; RING_OF_INT_MUL;
                  RING_OF_INT_OF_NUM] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ml_res_modular; MLL3_CX_INT_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
   (X_CHOOSE_THEN `m:complex->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:int#int#int#int#int`; `M':num`; `Sp:num->bool`;
    `f:complex->complex`; `m:complex->bool`] ML_ATP_TWIST3) THEN
  MATCH_MP_TAC(TAUT `a ==> (a ==> F) ==> b`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the flag.                                       *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_p_level3_join_saved_interface;;
type_invention_error := ml_p_level3_join_saved_tie;;
