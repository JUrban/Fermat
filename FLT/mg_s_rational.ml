(* ========================================================================= *)
(* Rationality through weight two. Let q be a prime, n a positive integer    *)
(* that q does not divide, and wt a simple type at q (mgs_simple_type: an    *)
(* irreducible submodule of the complex functions on the pairs of distinct   *)
(* lines modulo q on which the scalar matrices act trivially). If the        *)
(* values of PHI (mgs_phi) of a nonzero cusp form fw of weight 2 on          *)
(* Gamma_0(n q^2) lie in wt and the coefficients of the q-expansion of fw    *)
(* lie in the image of Z[sqrt -2], then the character of wt has rational     *)
(* values (MG_S_PROP_C).                                                     *)
(*                                                                           *)
(* The proof. Let sg be a field automorphism of the complex numbers.         *)
(*  1. PHI is linear in the form and depends only on the values of the       *)
(*     form on the upper half-plane.                                         *)
(*  2. Periods. sg composed with the period homomorphism of a cusp form fv   *)
(*     of weight 2 on Gamma_0(N) is a parabolic homomorphism, so by the      *)
(*     theorem of Eichler and Shimura (GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA) *)
(*     the period homomorphism of a cusp form f1 plus the conjugate of that  *)
(*     of a cusp form f2; where fv is an eigenfunction of a Hecke operator   *)
(*     with the eigenvalue lam, f1 and f2 are eigenfunctions with the        *)
(*     eigenvalues sg lam and its conjugate (MGSR_PERIOD_CONJUGATE).         *)
(*  3. Cocycles. Then sg applied to the values of the cocycle of fv          *)
(*     (mgs_cocycle) is, up to a principal crossed homomorphism, the         *)
(*     cocycle of f1 plus the conjugate of the cocycle of f2. The class of   *)
(*     the cocycle determines PHI (the map of Shapiro's lemma is             *)
(*     injective), so x |-> sg(PHI fv z x) lies in wt when the values of     *)
(*     PHI f1 and of PHI f2 do and wt is stable under complex conjugation    *)
(*     (MGSR_CONJUGATE_STEP).                                                *)
(*  4. Components. The cusp forms whose PHI has its values in wt are         *)
(*     closed under the Hecke operators at the primes not dividing n q; so   *)
(*     with a combination of eigenfunctions they hold its part with any one  *)
(*     system of eigenvalues (MGSR_COMPONENTS, by MGSR_CLASS_SUM).           *)
(*  5. If sg fixes the coefficients of fw, the part of fw with the system    *)
(*     sg o ev has the coefficients sg of those of the part with the system  *)
(*     ev (MGSR_CONJUGATE_COMPONENT).                                        *)
(*  6. The dilates of the newforms of weight 2 of the levels dividing N      *)
(*     are a finite basis of the cusp forms on Gamma_0(N); each is an        *)
(*     eigenfunction of the Hecke operators at the primes not dividing N,    *)
(*     with real eigenvalues, and these determine the newform                *)
(*     (MGSR_BASIS_DATA, MGSR_NEWFORM_REAL, MGSR_NEWFORM_UNIQUE).            *)
(*  7. For a function that is invariant under Gamma_0(n q) in weight 2 the   *)
(*     values of PHI are functions of the second line of a pair, and for     *)
(*     its dilate by q functions of the first line (MGSR_OLD_SECOND,         *)
(*     MGSR_OLD_FIRST).                                                      *)
(*  8. The class of a newform. Let fg be a nonzero combination of dilates    *)
(*     of one newform with the values of PHI fg in wt. Then q^2 divides the  *)
(*     level of the newform: otherwise PHI fg is a sum of a function of      *)
(*     the first line and a function of the second line, which is zero in    *)
(*     a simple type (MGSR_LINE_FUNCTIONS_ZERO), and fg would be zero. So    *)
(*     by MG_S_PROP_A, MG_S_PROP_A_OLD and the irreducibility of wt the PHI  *)
(*     of every dilate of that newform has its values in wt                  *)
(*     (MGSR_CLASS_TYPE).                                                    *)
(*  9. Assembly (MGSR_AUT_INVARIANT): if sg fixes the coefficients of fw,    *)
(*     then ph |-> sg o ph maps wt into itself. Take a basis element h1      *)
(*     for which the part fa of fw with the system of h1 is not zero. By     *)
(*     (5) the part fb with the system sg o ev h1 is not zero; it is the     *)
(*     system of a basis element h2, and by (8) the dilates of the newform   *)
(*     of h2 have their PHI in wt. The forms f1 and f2 of (2) for fa are     *)
(*     eigenfunctions with the system of h2 (it is real), hence              *)
(*     combinations of these dilates; by (3) sg o PHI fa lies in wt. As      *)
(*     PHI fa is not zero and wt is irreducible, the claim follows.          *)
(* 10. The value at s of the character of wt is the trace of the action of   *)
(*     s on wt, and sg of it is the trace on the image of wt under           *)
(*     ph |-> sg o ph (MGSR_TWIST_TRACE). So it is fixed by every sg that    *)
(*     fixes the coefficients of fw. It is real (MGSR_SIMPLE_TYPE_REAL),     *)
(*     and sg maps a square root w of -2 to w or to -w = cnj w; in the       *)
(*     second case cnj o sg fixes the coefficients. Hence every field        *)
(*     automorphism of the complex numbers fixes the value, and such a       *)
(*     number is rational (ALGCLOSED_EXISTS_AUTOMORPHISM_MOVES).             *)
(*                                                                           *)
(* The needs lines read the files in the order of a fresh load, each under   *)
(* the numeral priorities it has there; type_invention_error is off for      *)
(* the needs lines and on for the text of this file, which is read under     *)
(* prioritize_num with every numeral typed; the interface and the flag are   *)
(* restored at the end.                                                      *)
(* ========================================================================= *)

let mg_s_rational_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_class.ml";;
type_invention_error := false;;
needs "FLT/mg_s_ratlib.ml";;
type_invention_error := false;;
needs "FLT/algclosedautomorphism.ml";;
type_invention_error := mg_s_rational_saved_tie;;

let mg_s_rational_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* 1. The map PHI: forms that agree on the upper half-plane, finite sums,    *)
(* linear combinations inside a submodule of the functions.                  *)
(* ------------------------------------------------------------------------- *)

let MGSR_PHI_EQ = prove
 (`!m n k c (xs:P->bool) a x0 f f' z.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\
        (!w. w IN upper_halfplane ==> f' w = f w) /\
        z IN upper_halfplane
        ==> mgs_phi m n k c xs a x0 f' z = mgs_phi m n k c xs a x0 f z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[mgs_phi; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM modular_group] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `x:P`]
     MGSP_LIFT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP MGSC_GAMMA0_II o CONJUNCT1) THEN
    SIMP_TAC[];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC MGSP_DIV_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[]]);;

let MGSR_PHI_VSUM = prove
 (`!m n k c (xs:P->bool) a x0 (s:J->bool) cf (fs:J->complex->complex) z x.
        FINITE s /\ x IN xs
        ==> mgs_phi m n k c xs a x0 (\w. vsum s (\i. cf i * fs i w)) z x =
            vsum s (\i. cf i * mgs_phi m n k c xs a x0 (fs i) z x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MGSC_PHI_AT; modular_slash; complex_div;
               GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_COMPLEX_RMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let MGSR_SUBMODULE_LINEAR = prove
 (`!(xs:P->bool) wt p1 p2 c1 c2.
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        p1 IN wt /\ p2 IN wt
        ==> RESTRICTION xs (\x. c1 * p1 x + c2 * p2 x) IN wt`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBMODULE_GEN; subgroup_of; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION xs (\x:P. c1 * p1 x + c2 * p2 x) =
    group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
     (SND(product_module xs (\x:P. ring_module complex_ring)) c1 p1)
     (SND(product_module xs (\x:P. ring_module complex_ring)) c2 p2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    ASM_SIMP_TAC[]]);;

let MGSR_SUBMODULE_COMBINATION = prove
 (`!(xs:P->bool) wt (fam:J->P->complex) cf s.
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        FINITE s /\ (!i. i IN s ==> fam i IN wt)
        ==> RESTRICTION xs (\x. vsum s (\i. cf i * fam i x)) IN wt`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`xs:P->bool`; `wt:(P->complex)->bool`;
    `\i:J. SND(product_module xs (\x:P. ring_module complex_ring))
              ((cf:J->complex) i) ((fam:J->P->complex) i)`;
    `s:J->bool`] MGSA_SUBMODULE_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `i:J` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SUBMODULE_GEN]) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:P` THEN
    DISCH_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:J` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[MGSA_SMUL_AT]]);;

let MGSR_CUSP_FORM_LINEAR = prove
 (`!k G f f' c1 c2.
        cusp_form k G f /\ cusp_form k G f'
        ==> cusp_form k G (\z. c1 * f z + c2 * f' z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:num`; `G:mat2->bool`; `\z:complex. c1 * (f:complex->complex) z`;
    `\z:complex. c2 * (f':complex->complex) z`] CUSP_FORM_ADD) THEN
  ASM_SIMP_TAC[CUSP_FORM_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* 2. Periods under a ring endomorphism sg of the complex numbers. The       *)
(* composition of sg with the period homomorphism of a cusp form of weight 2 *)
(* is a parabolic homomorphism, so the periods of a cusp form plus the       *)
(* conjugate periods of a second one; if the form is an eigenfunction of a   *)
(* Hecke operator with eigenvalue lam, the two forms are eigenfunctions      *)
(* with the eigenvalues sg lam and its conjugate.                            *)
(* ------------------------------------------------------------------------- *)

let MGSR_PERIOD_HECKE_SUM = prove
 (`!N p f am.
        ~(N = 0) /\ ~(p = 0) /\ coprime(p,N) /\
        cusp_form 2 (congruence_subgroup_0 N) f /\
            am IN congruence_subgroup_0 N
        ==> eperiod (hecke p 2 f) am =
            vsum (hecke_matrices p) (\mm. eperiod f (hcoc N p am mm)) /\
            (!mm. mm IN hecke_matrices p
             ==> hcoc N p am mm IN congruence_subgroup_0 N)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC EPERIOD_HECKE THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`N:num`; `p:num`; `am:mat2`; `mm:mat2`] HCOC) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC HACT_GAMMA0 THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

let MGSR_PERIOD_EIGEN = prove
 (`!N p fv lam am.
        ~(N = 0) /\ ~(p = 0) /\ coprime(p,N) /\
        cusp_form 2 (congruence_subgroup_0 N) fv /\
            am IN congruence_subgroup_0 N /\
        (!z. z IN upper_halfplane ==> hecke p 2 fv z = lam * fv z)
        ==> eperiod (hecke p 2 fv) am = lam * eperiod fv am`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form 2 (congruence_subgroup_0 N) (hecke p 2 fv)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `fv:complex->complex`; `am:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  MP_TAC(SPECL [`N:num`; `hecke p 2 fv`; `am:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`fv:complex->complex`; `fv:complex->complex`; `lam:complex`; `Cx(&0)`;
    `am:mat2`] EPERIOD_LINEAR) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_SIMP_TAC[]);;

let MGSR_PERIOD_CONJUGATE = prove
 (`!N sg fv.
        ~(N = 0) /\
        ring_homomorphism (complex_ring,complex_ring) sg /\
        cusp_form 2 (congruence_subgroup_0 N) fv
        ==> ?f1 f2.
              cusp_form 2 (congruence_subgroup_0 N) f1 /\
                  cusp_form 2 (congruence_subgroup_0 N) f2 /\
              (!am. am IN congruence_subgroup_0 N
                    ==> sg(eperiod fv am) =
                        eperiod f1 am + cnj(eperiod f2 am)) /\
              (!p lam.
                   ~(p = 0) /\ coprime(p,N) /\
                   (!z. z IN upper_halfplane ==> hecke p 2 fv z = lam * fv z)
                   ==>
                   (!z. z IN upper_halfplane
                    ==> hecke p 2 f1 z = sg lam * f1 z) /\
                       (!z. z IN upper_halfplane
                            ==> hecke p 2 f2 z = cnj(sg lam) * f2 z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(MATCH_MP MGSR_HOM th))
   ASSUME_TAC)) THEN
  MP_TAC(SPECL [`N:num`; `\am:mat2. (sg:complex->complex)(eperiod fv am)`]
    GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA) THEN
  ASM_SIMP_TAC[GAMMA0_GENUS_FORMULA_LE_DIM_S2] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`N:num`; `fv:complex->complex`] EPERIOD_PARABOLIC_HOM) THEN
    ASM_REWRITE_TAC[sl2z_parabolic_hom] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `f2:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "per"))))) THEN
  MAP_EVERY EXISTS_TAC [`f1:complex->complex`; `f2:complex->complex`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `lam:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cusp_form 2 (congruence_subgroup_0 N) (hecke p 2 f1) /\
    cusp_form 2 (congruence_subgroup_0 N) (hecke p 2 f2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `congruence_subgroup_0 N`; `hecke p 2 f1`; `f1:complex->complex`;
    `Cx(&1)`;
    `--((sg:complex->complex) lam)`] MGSR_CUSP_FORM_LINEAR) THEN
  MP_TAC(ISPECL
   [`2`; `congruence_subgroup_0 N`; `hecke p 2 f2`; `f2:complex->complex`;
    `Cx(&1)`;
    `--(cnj((sg:complex->complex) lam))`] MGSR_CUSP_FORM_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPECL
   [`N:num`;
    `\z. Cx(&1) * hecke p 2 f1 z + --((sg:complex->complex) lam) * f1 z`;
    `\z. Cx(&1) * hecke p 2 f2 z +
         --(cnj((sg:complex->complex) lam)) * f2 z`]
   EICHLER_SHIMURA_INJECTIVE) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_RING
   `Cx(&1) * x + --c * y = Cx(&0) <=> x = c * y`] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `am:mat2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `eperiod (hecke p 2 f1) am + cnj(eperiod (hecke p 2 f2) am) =
    (sg:complex->complex) lam * (eperiod f1 am + cnj(eperiod f2 am))`
  (LABEL_TAC "K") THENL
   [MP_TAC(SPECL [`N:num`; `p:num`; `fv:complex->complex`; `lam:complex`;
                  `am:mat2`] MGSR_PERIOD_EIGEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`N:num`; `p:num`; `fv:complex->complex`; `am:mat2`]
      MGSR_PERIOD_HECKE_SUM) THEN
    MP_TAC(SPECL [`N:num`; `p:num`; `f2:complex->complex`; `am:mat2`]
      MGSR_PERIOD_HECKE_SUM) THEN
    MP_TAC(SPECL [`N:num`; `p:num`; `f1:complex->complex`; `am:mat2`]
      MGSR_PERIOD_HECKE_SUM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "in")) THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    DISCH_THEN(ASSUME_TAC o SYM o CONJUNCT1) THEN
    USE_THEN "per" (MP_TAC o SPEC `am:mat2`) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN `FINITE(hecke_matrices p)`
     (fun th -> SIMP_TAC[CNJ_VSUM; GSYM VSUM_ADD; th])
    THENL [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum (hecke_matrices p)
        (\mm. (sg:complex->complex)(eperiod fv (hcoc N p am mm)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `mm:mat2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      USE_THEN "per" MATCH_MP_TAC THEN USE_THEN "in" MATCH_MP_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL
       [`sg:complex->complex`; `hecke_matrices p`;
        `\mm:mat2. eperiod fv (hcoc N p am mm)`] MGSR_HOM_VSUM) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; ALL_TAC] THEN
      REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `f1:complex->complex`; `am:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  MP_TAC(SPECL [`N:num`; `f2:complex->complex`; `am:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  MP_TAC(SPECL [`N:num`; `hecke p 2 f1`; `am:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  MP_TAC(SPECL [`N:num`; `hecke p 2 f2`; `am:mat2`]
    CUSP_FORM_GAMMA0_PARTS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`hecke p 2 f2`; `f2:complex->complex`; `Cx(&1)`;
    `--(cnj((sg:complex->complex) lam))`; `am:mat2`] EPERIOD_LINEAR) THEN
  MP_TAC(ISPECL
   [`hecke p 2 f1`; `f1:complex->complex`; `Cx(&1)`;
    `--((sg:complex->complex) lam)`; `am:mat2`] EPERIOD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_NEG; CNJ_CNJ; CNJ_CX] THEN
  USE_THEN "K" MP_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* 3. Cocycles under a ring endomorphism sg of the complex numbers. The      *)
(* composition of a crossed homomorphism with sg on the values is a crossed  *)
(* homomorphism; for the cocycle of a cusp form it is, up to a principal     *)
(* one, the cocycle of f1 plus the conjugate of the cocycle of f2 when the   *)
(* periods are so related (Shapiro's isomorphism is injective).              *)
(* ------------------------------------------------------------------------- *)

let MGSR_TWIST_CROSSED = prove
 (`!sg m n (xs:P->bool) a x0 f.
        mgs_torus_set m xs a x0 /\
        ring_homomorphism (complex_ring,complex_ring) sg /\
        f IN crossed_homomorphisms
              (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h n
                  (group_carrier(unit_group(integer_mod_ring n)))))
              (product_module xs (\x:P. ring_module complex_ring))
              (ml_red_act m (mgs_fun_act m a xs))
        ==> RESTRICTION (congruence_subgroup_0 n)
              (\s. RESTRICTION xs (\x. sg(f s x))) IN
            crossed_homomorphisms
              (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h n
                  (group_carrier(unit_group(integer_mod_ring n)))))
              (product_module xs (\x:P. ring_module complex_ring))
              (ml_red_act m (mgs_fun_act m a xs))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP MGSR_HOM) MP_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  REWRITE_TAC[crossed_homomorphisms; IN_ELIM_THM; MGSC_GAMMA;
              RESTRICTION_IN_EXTENSIONAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (LABEL_TAC "in") (LABEL_TAC "law"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; MGSA_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `t:int^2^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul modular_group s t IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  USE_THEN "law" (MP_TAC o SPECL [`s:int^2^2`; `t:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ml_red_act] THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m))
       (s:int^2^2):int^2^2`;
    `(f:int^2^2->P->complex) t`] MGSR_TWIST_ACT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MLCOEFF_RED_IN_GL THEN REWRITE_TAC[GSYM modular_group] THEN
    ASM_SMT_TAC[MGSC_GAMMA0_II];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
              RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION]);;

let MGSR_CROSSED_COMBINATION = prove
 (`!sg m n (xs:P->bool) a x0 zs f f1 f2.
        mgs_torus_set m xs a x0 /\
        ring_homomorphism (complex_ring,complex_ring) sg /\
        zs = crossed_homomorphisms
              (subgroup_generated (special_linear_group integer_ring)
                (cohcarrier_gamma_h n
                  (group_carrier(unit_group(integer_mod_ring n)))))
              (product_module xs (\x:P. ring_module complex_ring))
              (ml_red_act m (mgs_fun_act m a xs)) /\
        f IN zs /\ f1 IN zs /\ f2 IN zs
        ==> ?t u. t IN zs /\ u IN zs /\
                  (!s x. s IN congruence_subgroup_0 n /\ x IN xs
                         ==> t s x = sg(f s x)) /\
                  (!s x. s IN congruence_subgroup_0 n /\ x IN xs
                         ==> u s x = f1 s x + cnj(f2 s x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN REPEAT DISCH_TAC THEN
  EXISTS_TAC
   `RESTRICTION (congruence_subgroup_0 n)
     (\s:int^2^2. RESTRICTION xs
        (\x:P. (sg:complex->complex)(f s x)))` THEN
  EXISTS_TAC
   `RESTRICTION (congruence_subgroup_0 n)
     (\s:int^2^2.
        group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
          (f1 s)
          (RESTRICTION (congruence_subgroup_0 n)
            (\s:int^2^2. RESTRICTION xs (\x:P. cnj(f2 s x))) s))` THEN
  MP_TAC(ISPECL
   [`cnj`; `m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `f2:int^2^2->P->complex`] MGSR_TWIST_CROSSED) THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `m:num`; `n:num`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:int^2^2->P->complex`]
   MGSR_TWIST_CROSSED) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ] THEN
  DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`;
      `subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n))))`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
       int^2^2->(P->complex)->P->complex`;
      `f1:int^2^2->P->complex`;
      `RESTRICTION (congruence_subgroup_0 n)
        (\s:int^2^2. RESTRICTION xs (\x:P. cnj(f2 s x)))`]
     MLCOEFF_H1PI_MUL) THEN
    ASM_REWRITE_TAC[MGSC_GAMMA] THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
    ASM_REWRITE_TAC[];
    SIMP_TAC[RESTRICTION];
    SIMP_TAC[RESTRICTION; PERMUTATION_MODULE_OPERATIONS;
             COMPLEX_RING_CLAUSES]]);;

let MGSR_COCYCLE_CONJUGATE = prove
 (`!m n (xs:P->bool) a x0 sg fv f1 f2.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        ring_homomorphism (complex_ring,complex_ring) sg /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fv /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f1 /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f2 /\
        (!am. am IN congruence_subgroup_0 (n * m EXP 2)
              ==> sg(eperiod fv am) = eperiod f1 am + cnj(eperiod f2 am))
        ==> ?v. v IN group_carrier
                      (FST(product_module xs
                            (\x:P. ring_module complex_ring))) /\
                !s x. s IN congruence_subgroup_0 n /\ x IN xs
                      ==> sg(mgs_cocycle m n xs a x0 fv s x) =
                          (mgs_cocycle m n xs a x0 f1 s x +
                           cnj(mgs_cocycle m n xs a x0 f2 s x)) +
                          (mgs_fun_act m a xs
                            (ring_matrix_map
                              (ring_of_int (integer_mod_ring m)) s) v x -
                           v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_HOM) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  SUBGOAL_THEN
   `group_module complex_ring
     (subgroup_generated (special_linear_group integer_ring)
       (cohcarrier_gamma_h n
         (group_carrier(unit_group(integer_mod_ring n)))))
     (product_module xs (\x:P. ring_module complex_ring))
     (ml_red_act m (mgs_fun_act m a xs))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCOEFF_GROUP_MODULE THEN REWRITE_TAC[ml_coeff_module] THEN
    MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `f2:complex->complex`] MGSC_COCYCLE_ALL) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `f1:complex->complex`] MGSC_COCYCLE_ALL) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fv:complex->complex`] MGSC_COCYCLE_ALL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `m:num`; `n:num`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`;
    `crossed_homomorphisms
      (subgroup_generated (special_linear_group integer_ring)
        (cohcarrier_gamma_h n
          (group_carrier(unit_group(integer_mod_ring n)))))
      (product_module xs (\x:P. ring_module complex_ring))
      (ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs))`;
    `mgs_cocycle m n (xs:P->bool) a x0 fv`;
    `mgs_cocycle m n (xs:P->bool) a x0 f1`;
    `mgs_cocycle m n (xs:P->bool) a x0 f2`]
   MGSR_CROSSED_COMBINATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:int^2^2->P->complex`
   (X_CHOOSE_THEN `u:int^2^2->P->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "pt") (LABEL_TAC "pu")))))) THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `subgroup_generated (special_linear_group integer_ring)
      (cohcarrier_gamma_h n
        (group_carrier(unit_group(integer_mod_ring n))))`;
    `product_module xs (\x:P. ring_module complex_ring)`;
    `ml_red_act m (mgs_fun_act m (a:int^2^2->P->P) xs):
     int^2^2->(P->complex)->P->complex`;
    `t:int^2^2->P->complex`; `u:int^2^2->P->complex`]
   MLCOEFF_H1PI_EQ) THEN
  ASM_REWRITE_TAC[MGSC_GAMMA] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`n:num`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `complex_ring`] MLSHAP_TORUS_SET_SHAPIRO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN
     `ph:((int^2^2->P->complex)->bool)->int^2^2->complex`
     (CONJUNCTS_THEN2 (LABEL_TAC "iso")
       (CONJUNCTS_THEN2 (LABEL_TAC "map") (K ALL_TAC)))) THEN
    USE_THEN "iso" (MATCH_MP_TAC o last o CONJUNCTS o
      REWRITE_RULE[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[ml_h1_coeff] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLCOEFF_H1PI_IN THEN EXISTS_TAC `complex_ring` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCOEFF_H1PI_IN THEN EXISTS_TAC `complex_ring` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "map" (MP_TAC o SPEC `t:int^2^2->P->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "map" (MP_TAC o SPEC `u:int^2^2->P->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`m:num`; `n:num`; `y:int^2^2`] MGSC_CONJ_LOWER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `f2:complex->complex`; `y:int^2^2`] MG_S_B_SHAPIRO) THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `f1:complex->complex`; `y:int^2^2`] MG_S_B_SHAPIRO) THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `fv:complex->complex`; `y:int^2^2`] MG_S_B_SHAPIRO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(y:int^2^2)` o
     check (fun th ->
       can (find_term (fun t ->
         is_const t && fst(dest_const t) = "eperiod")) (concl th))) THEN
    ASM_REWRITE_TAC[CNJ_MUL; CNJ_CX] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:P->complex` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cob")) THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`s:int^2^2`; `x:P`] THEN STRIP_TAC THEN
    REMOVE_THEN "cob" (MP_TAC o SPEC `s:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:P`) THEN
    ASM_SIMP_TAC[MGSC_DIV_AT; ml_red_act] THEN
    CONV_TAC COMPLEX_RING]);;

(* The conjugate of an equivariant endomorphism e of the functions by a      *)
(* field automorphism of the values is an equivariant endomorphism.          *)
let MGSR_TWIST_HOM = prove
 (`!sg sg' m (xs:P->bool) a e.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e
        ==> group_module_homomorphism complex_ring
              (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module complex_ring),
               product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs,mgs_fun_act m a xs)
              (\ph. RESTRICTION xs
                     (\x. sg'(e (RESTRICTION xs (\y. sg(ph y))) x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS)
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
              GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; MGSA_IN_CARRIER;
              COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (CONJUNCTS_THEN2
   (LABEL_TAC "ein") (LABEL_TAC "eadd")) (LABEL_TAC "esm"))
   (LABEL_TAC "eeq")) THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`ph1:P->complex`; `ph2:P->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION xs
       (\y:P. (sg:complex->complex)
              (group_mul (FST(product_module xs
                 (\x:P. ring_module complex_ring))) ph1 ph2 y)) =
      group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
       (RESTRICTION xs (\y. sg(ph1 y))) (RESTRICTION xs (\y. sg(ph2 y)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                  RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `p:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    USE_THEN "eadd" (MP_TAC o SPECL
     [`RESTRICTION xs (\y:P. (sg:complex->complex)(ph1 y))`;
      `RESTRICTION xs (\y:P. (sg:complex->complex)(ph2 y))`]) THEN
    REWRITE_TAC[MGSA_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `p:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`c:complex`; `ph:P->complex`] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `RESTRICTION xs
       (\y:P. (sg:complex->complex)
              (SND(product_module xs
                 (\x:P. ring_module complex_ring)) c ph y)) =
      SND(product_module xs (\x:P. ring_module complex_ring))
       (sg c) (RESTRICTION xs (\y. sg(ph y)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                  RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `p:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
      ALL_TAC] THEN
    USE_THEN "esm" (MP_TAC o SPECL
     [`(sg:complex->complex) c`;
      `RESTRICTION xs (\y:P. (sg:complex->complex)(ph y))`]) THEN
    REWRITE_TAC[MGSA_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `p:P` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:int^2^2`; `ph:P->complex`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
    `s:int^2^2`; `ph:P->complex`] MGSR_TWIST_ACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  USE_THEN "eeq" (MP_TAC o SPECL
   [`s:int^2^2`; `RESTRICTION xs (\y:P. (sg:complex->complex)(ph y))`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MGSA_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`sg':complex->complex`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
    `s:int^2^2`;
    `(e:(P->complex)->P->complex)
      (RESTRICTION xs (\y:P. (sg:complex->complex)(ph y)))`]
   MGSR_TWIST_ACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* The step: if the periods of fv composed with sg are the periods of f1     *)
(* plus the conjugate periods of f2, and the values of PHI of f1 and of f2   *)
(* lie in a submodule wt that is stable under complex conjugation, then sg   *)
(* carries the values of PHI of fv into wt.                                  *)
let MGSR_CONJUGATE_STEP = prove
 (`!m n (xs:P->bool) a x0 sg sg' wt fv f1 f2.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        (!ph. ph IN wt ==> RESTRICTION xs (\x. cnj(ph x)) IN wt) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fv /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f1 /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f2 /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 f1 z IN wt) /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 f2 z IN wt) /\
        (!am. am IN congruence_subgroup_0 (n * m EXP 2)
              ==> sg(eperiod fv am) = eperiod f1 am + cnj(eperiod f2 am))
        ==> !z. z IN upper_halfplane
                ==> RESTRICTION xs
                     (\x. sg(mgs_phi m n (&2) (chi_0 n) xs a x0 fv z x)) IN
                    wt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!ph:P->complex. ph IN wt ==> RESTRICTION xs (\x. cnj(ph x)) IN wt`
  (LABEL_TAC "cj") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `wt:(P->complex)->bool`] MGSC_KILL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:(P->complex)->P->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "ehom")
     (CONJUNCTS_THEN2 (LABEL_TAC "ekill") (LABEL_TAC "eker")))) THEN
  USE_THEN "ehom" (STRIP_ASSUME_TAC o REWRITE_RULE
   [group_module_homomorphism; MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
    SUBSET; FORALL_IN_IMAGE; COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `sg':complex->complex`; `m:num`; `xs:P->bool`;
    `a:int^2^2->P->P`; `e:(P->complex)->P->complex`] MGSR_TWIST_HOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `sg:complex->complex`; `fv:complex->complex`; `f1:complex->complex`;
    `f2:complex->complex`] MGSR_COCYCLE_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:P->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cob"))) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "eker" MATCH_MP_TAC THEN REWRITE_TAC[MGSA_IN_CARRIER] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `fv:complex->complex`;
    `\ph:P->complex.
        RESTRICTION xs
         (\x:P. (sg':complex->complex)
                ((e:(P->complex)->P->complex)
                  (RESTRICTION xs (\y:P. (sg:complex->complex)(ph y))) x))`;
    `RESTRICTION xs
      (\x:P. (sg':complex->complex)((e:(P->complex)->P->complex) v x))`]
   MGSC_PHI_ZERO) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPECL [`z:complex`; `x:P`]) THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    DISCH_THEN(MP_TAC o AP_TERM `sg:complex->complex`) THEN
    ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_map (ring_of_int (integer_mod_ring m)) (s:int^2^2) IN
    group_carrier(general_linear_group (integer_mod_ring m))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCOEFF_RED_IN_GL THEN REWRITE_TAC[GSYM modular_group] THEN
    ASM_SMT_TAC[MGSC_GAMMA0_II];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_cocycle m n (xs:P->bool) a x0 f1 s IN wt /\
    mgs_cocycle m n (xs:P->bool) a x0 f2 s IN wt`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC MGSC_COCYCLE_IN THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[MGSC_FORM];
    ALL_TAC] THEN
  USE_THEN "cj" (MP_TAC o SPEC `mgs_cocycle m n (xs:P->bool) a x0 f2 s`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `mgs_cocycle m n (xs:P->bool) a x0 f1 s IN
    group_carrier(FST(product_module xs (\x:P. ring_module complex_ring))) /\
    mgs_fun_act m a xs
     (ring_matrix_map (ring_of_int (integer_mod_ring m)) s)
     (v:P->complex) IN
    group_carrier(FST(product_module xs (\x:P. ring_module complex_ring)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MGSC_COCYCLE_IN_CARRIER] THEN
    REWRITE_TAC[mgs_fun_act; MGSA_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    PERMUTATION_MODULE_EQ) THEN
  REWRITE_TAC[MGSA_IN_CARRIER] THEN CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_DIV THEN
    REWRITE_TAC[ml_red_act; mgs_fun_act; MGSA_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `p:P` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION; MGSC_DIV_AT; ml_red_act] THEN
  MP_TAC(ISPECL
   [`sg':complex->complex`; `m:num`; `xs:P->bool`; `a:int^2^2->P->P`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m))
       (s:int^2^2):int^2^2`;
    `(e:(P->complex)->P->complex) v`] MGSR_TWIST_ACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  SUBGOAL_THEN
   `group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
     (RESTRICTION xs
       (\y:P. (sg:complex->complex)(mgs_cocycle m n xs a x0 fv s y))) v =
    group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
     (group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
       (mgs_cocycle m n xs a x0 f1 s)
       (RESTRICTION xs (\x:P. cnj(mgs_cocycle m n xs a x0 f2 s x))))
     (mgs_fun_act m a xs
       (ring_matrix_map (ring_of_int (integer_mod_ring m)) s) v)`
  MP_TAC THENL
   [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `y:P` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `e:(P->complex)->P->complex`) THEN
  ASM_SIMP_TAC[MGSA_IN_CARRIER; GROUP_MUL] THEN
  DISCH_THEN(MP_TAC o C AP_THM `p:P`) THEN
  ASM_SIMP_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
               RESTRICTION] THEN
  DISCH_THEN(MP_TAC o AP_TERM `sg':complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* 4. Components. The cusp forms of weight 2 whose PHI has all its values in *)
(* a submodule wt are closed under linear combinations, under the Hecke      *)
(* operators at the good primes and under equality on the upper half-plane.  *)
(* If such a form is a combination of eigenfunctions, so is its part with    *)
(* any one system of eigenvalues.                                            *)
(* ------------------------------------------------------------------------- *)

let MGSR_PHI_LINEAR_IN = prove
 (`!m n k c (xs:P->bool) a x0 wt f f' c1 c2 z.
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        mgs_phi m n k c xs a x0 f z IN wt /\
        mgs_phi m n k c xs a x0 f' z IN wt
        ==> mgs_phi m n k c xs a x0 (\w. c1 * f w + c2 * f' w) z IN wt`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mgs_phi m n k c (xs:P->bool) a x0 (\w. c1 * f w + c2 * f' w) z =
    RESTRICTION xs
     (\x. c1 * mgs_phi m n k c xs a x0 f z x +
          c2 * mgs_phi m n k c xs a x0 f' z x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
      PERMUTATION_MODULE_EQ) THEN
    REWRITE_TAC[MGSA_PHI_IN_CARRIER; MGSA_IN_CARRIER] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; MGSC_PHI_LINEAR];
    MP_TAC(ISPECL
     [`xs:P->bool`; `wt:(P->complex)->bool`;
      `mgs_phi m n k c (xs:P->bool) a x0 f z`;
      `mgs_phi m n k c (xs:P->bool) a x0 f' z`; `c1:complex`;
      `c2:complex`] MGSR_SUBMODULE_LINEAR) THEN
    ASM_REWRITE_TAC[]]);;

let MGSR_FORM_EQ = prove
 (`!m n (xs:P->bool) a x0 wt f f'.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 f z IN wt) /\
        (!z. z IN upper_halfplane ==> f' z = f z)
        ==> cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f' /\
            (!z. z IN upper_halfplane
                 ==> mgs_phi m n (&2) (chi_0 n) xs a x0 f' z IN wt)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`2`; `congruence_subgroup_0 (n * m EXP 2)`; `f':complex->complex`;
      `f:complex->complex`] CUSP_FORM_EQ) THEN
    ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z];
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `&2:int`; `chi_0 n`; `xs:P->bool`;
      `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
      `f':complex->complex`; `z:complex`] MGSR_PHI_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let MGSR_GOOD_PRIME = prove
 (`!n m p.
        ~(m = 0) /\ ~(n = 0) /\ prime p /\ ~(p divides n * m)
        ==> ~(p = 0) /\ ~(n * m EXP 2 = 0) /\
            ~(p divides n * m EXP 2) /\ coprime(p,n * m EXP 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `p:num`] MLCOEFF_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p divides n * m EXP 2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ; MULT_EQ_0; EXP_EQ_0]);;

let MGSR_FORM_HECKE = prove
 (`!m n (xs:P->bool) a x0 wt f p.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 f z IN wt) /\
        prime p /\ ~(p divides n * m)
        ==> cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) (hecke p 2 f) /\
            (!z. z IN upper_halfplane
                 ==> mgs_phi m n (&2) (chi_0 n) xs a x0 (hecke p 2 f) z IN
                     wt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`; `p:num`] MGSR_GOOD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MGSC_HECKE_PHI THEN ASM_REWRITE_TAC[]]);;

(* A set W of functions that is closed under equality on the upper           *)
(* half-plane and under the Hecke operators at the indices in ps holds, with *)
(* a combination fw of eigenfunctions h, every combination with the          *)
(* coefficients multiplied by products of eigenvalues along a list.          *)
let MGSR_HECKE_LIST = prove
 (`!(W:(complex->complex)->bool) bs ev cf fw ps.
        FINITE bs /\ (!p. p IN ps ==> ~(p = 0)) /\
        (!h p z. h IN bs /\ p IN ps /\ z IN upper_halfplane
                 ==> hecke p 2 h z = ev h p * h z) /\
        fw IN W /\
        (!z. z IN upper_halfplane ==> fw z = vsum bs (\h. cf h * h z)) /\
        (!f f'. f IN W /\ (!z. z IN upper_halfplane ==> f' z = f z)
                ==> f' IN W) /\
        (!f p. f IN W /\ p IN ps ==> hecke p 2 f IN W)
        ==> !l. ALL (\p. p IN ps) l
                ==> (\z. vsum bs
                          (\h. ITLIST (\p t. ev h p * t) l (Cx(&1)) *
                               cf h * h z)) IN W`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eig") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "exp") (CONJUNCTS_THEN2 (LABEL_TAC "eq")
       (LABEL_TAC "hk"))))))) THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ALL; ITLIST] THEN CONJ_TAC THENL
   [USE_THEN "eq" MATCH_MP_TAC THEN EXISTS_TAC `fw:complex->complex` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `l:num list`] THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  USE_THEN "eq" MATCH_MP_TAC THEN
  EXISTS_TAC
   `hecke p 2
     (\z:complex. vsum bs
       (\h:complex->complex.
          ITLIST (\p t. (ev:(complex->complex)->num->complex) h p * t) l
                 (Cx(&1)) * cf h * h z))` THEN
  CONJ_TAC THENL
   [USE_THEN "hk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:num`; `2`;
    `\(h:complex->complex) (z:complex).
        (cf:(complex->complex)->complex) h * h z`;
    `\h:complex->complex.
        ITLIST (\p t. (ev:(complex->complex)->num->complex) h p * t) l
               (Cx(&1))`;
    `bs:(complex->complex)->bool`] HECKE_VSUM) THEN
  ASM_SIMP_TAC[HECKE_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let MGSR_COMPONENTS = prove
 (`!m n (xs:P->bool) a x0 wt bs ev cf fw ps.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        FINITE bs /\
        (!p. p IN ps ==> prime p /\ ~(p divides n * m)) /\
        (!h p z. h IN bs /\ p IN ps /\ z IN upper_halfplane
                 ==> hecke p 2 h z = ev h p * h z) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt) /\
        (!z. z IN upper_halfplane ==> fw z = vsum bs (\h. cf h * h z))
        ==> !h1. h1 IN bs
                 ==> cusp_form 2 (congruence_subgroup_0 (n * m EXP 2))
                       (\z. vsum bs
                             (\h. if !p. p IN ps ==> ev h p = ev h1 p
                                  then cf h * h z else Cx(&0))) /\
                     (!z. z IN upper_halfplane
                          ==> mgs_phi m n (&2) (chi_0 n) xs a x0
                                (\z. vsum bs
                                  (\h. if !p. p IN ps ==> ev h p = ev h1 p
                                       then cf h * h z else Cx(&0))) z IN
                              wt)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  MP_TAC(ISPECL
   [`{f | cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f /\
          !z. z IN upper_halfplane
              ==> mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 f z IN wt}`;
    `bs:(complex->complex)->bool`; `ev:(complex->complex)->num->complex`;
    `cf:(complex->complex)->complex`; `fw:complex->complex`;
    `ps:num->bool`] MGSR_HECKE_LIST) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[PRIME_0];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MGSR_FORM_EQ THEN
      EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC MGSR_FORM_HECKE THEN
      ASM_SIMP_TAC[]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`{f | cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f /\
          !z. z IN upper_halfplane
              ==> mgs_phi m n (&2) (chi_0 n) (xs:P->bool) a x0 f z IN wt}`;
    `ps:num->bool`]
   (INST_TYPE [`:complex->complex`,`:J`] MGSR_CLASS_SUM)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC MGSR_CUSP_FORM_LINEAR THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MGSR_PHI_LINEAR_IN THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`CARD(bs:(complex->complex)->bool)`; `bs:(complex->complex)->bool`;
    `ev:(complex->complex)->num->complex`;
    `\(h:complex->complex) (z:complex).
        (cf:(complex->complex)->complex) h * h z`]) THEN
  ASM_REWRITE_TAC[HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* 5. The conjugate component. If sg fixes the coefficients of the           *)
(* q-expansion of fw, the part of fw with the system of eigenvalues sg o ev  *)
(* has the coefficients sg of those of the part with the system ev.          *)
(* ------------------------------------------------------------------------- *)

let MGSR_ITLIST_HOM = prove
 (`!sg (ev:num->complex) l.
        ring_homomorphism (complex_ring,complex_ring) sg
        ==> ITLIST (\p t. sg(ev p) * t) l (Cx(&1)) =
            sg(ITLIST (\p t. ev p * t) l (Cx(&1)))`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MGSR_HOM) THEN
  SPEC_TAC(`l:num list`,`l:num list`) THEN
  MATCH_MP_TAC list_INDUCT THEN ASM_REWRITE_TAC[ITLIST] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MGSR_HECKECOEFF_HOM = prove
 (`!sg n k c j.
        ring_homomorphism (complex_ring,complex_ring) sg /\ ~(n = 0)
        ==> sg(heckecoeff n k c j) = heckecoeff n k (\i. sg(c i)) j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_HOM) THEN
  REWRITE_TAC[heckecoeff] THEN
  SUBGOAL_THEN `FINITE {a | a divides n /\ a divides j}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a | a divides n}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `{a | a divides n /\ a divides j}`;
    `\a. Cx(&a) pow (k - 1) *
         (c:num->complex)((n DIV a) * (j DIV a))`] MGSR_HOM_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM CX_POW; REAL_OF_NUM_POW]);;

let MGSR_FIXED_LIST = prove
 (`!N sg bs ev cf fw ps.
        ~(N = 0) /\ ring_homomorphism (complex_ring,complex_ring) sg /\
        FINITE bs /\
        (!p. p IN ps ==> ~(p = 0) /\ coprime(p,N)) /\
        (!h p z. h IN bs /\ p IN ps /\ z IN upper_halfplane
                 ==> hecke p 2 h z = ev h p * h z) /\
        cusp_form 2 (congruence_subgroup_0 N) fw /\
        (!z. z IN upper_halfplane ==> fw z = vsum bs (\h. cf h * h z)) /\
        (!j. sg(qcoefficient (&1) fw j) = qcoefficient (&1) fw j)
        ==> !l. ALL (\p. p IN ps) l
                ==> cusp_form 2 (congruence_subgroup_0 N)
                      (\z. vsum bs
                            (\h. ITLIST (\p t. ev h p * t) l (Cx(&1)) *
                                 cf h * h z)) /\
                    (!j. sg(qcoefficient (&1)
                             (\z. vsum bs
                               (\h. ITLIST (\p t. ev h p * t) l (Cx(&1)) *
                                    cf h * h z)) j) =
                         qcoefficient (&1)
                           (\z. vsum bs
                             (\h. ITLIST (\p t. ev h p * t) l (Cx(&1)) *
                                  cf h * h z)) j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{f | cusp_form 2 (congruence_subgroup_0 N) f /\
          !j. (sg:complex->complex)(qcoefficient (&1) f j) =
              qcoefficient (&1) f j}`;
    `bs:(complex->complex)->bool`; `ev:(complex->complex)->num->complex`;
    `cf:(complex->complex)->complex`; `fw:complex->complex`;
    `ps:num->bool`] MGSR_HECKE_LIST) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `qcoefficient (&1) (f':complex->complex) =
        qcoefficient (&1) f`
    SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`2`; `congruence_subgroup_0 N`; `f':complex->complex`;
      `f:complex->complex`]
     CUSP_FORM_EQ) THEN
    ASM_REWRITE_TAC[GAMMA0_SUBSET_SL2Z];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(p = 0) /\ coprime(p,N)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_CUSP_FORM_GAMMA0 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`N:num`; `p:num`; `2`; `f:complex->complex`]
      HECKE_QCOEFF_GAMMA0) THEN
    ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM; ARITH] THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL
     [`sg:complex->complex`; `p:num`; `2`;
      `qcoefficient (&1) (f:complex->complex)`; `j:num`]
     MGSR_HECKECOEFF_HOM) THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

let MGSR_LIST_QCOEFF = prove
 (`!N bs (cv:(complex->complex)->complex) cf j.
        FINITE bs /\ (!h. h IN bs ==> cusp_form 2 (congruence_subgroup_0 N) h)
        ==> qcoefficient (&1) (\z. vsum bs (\h. cv h * cf h * h z)) j =
            vsum bs (\h. cv h * cf h * qcoefficient (&1) h j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. vsum bs (\h:complex->complex. cv h * cf h * h z)) =
    qcoefficient (&1) (\z. vsum bs (\h:complex->complex. (cv h * cf h) * h z))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `N:num`; `\h:complex->complex. h`;
    `\h:complex->complex. (cv:(complex->complex)->complex) h * cf h`;
    `bs:(complex->complex)->bool`] QCOEFF_VSUM_GAMMA0) THEN
  ASM_SIMP_TAC[CUSP_FORM_IMP_MODULAR_FORM] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

let MGSR_CONJUGATE_COMPONENT = prove
 (`!N sg sg' bs ev cf fw ps.
        ~(N = 0) /\
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        FINITE bs /\
        (!h. h IN bs ==> cusp_form 2 (congruence_subgroup_0 N) h) /\
        (!p. p IN ps ==> ~(p = 0) /\ coprime(p,N)) /\
        (!h p z. h IN bs /\ p IN ps /\ z IN upper_halfplane
                 ==> hecke p 2 h z = ev h p * h z) /\
        cusp_form 2 (congruence_subgroup_0 N) fw /\
        (!z. z IN upper_halfplane ==> fw z = vsum bs (\h. cf h * h z)) /\
        (!j. sg(qcoefficient (&1) fw j) = qcoefficient (&1) fw j)
        ==> !h1 j. h1 IN bs
                   ==> vsum bs (\h. if !p. p IN ps ==> ev h p = sg(ev h1 p)
                                    then cf h * qcoefficient (&1) h j
                                    else Cx(&0)) =
                       sg(vsum bs (\h. if !p. p IN ps ==> ev h p = ev h1 p
                                       then cf h * qcoefficient (&1) h j
                                       else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
  SUBGOAL_THEN `!x y. (sg:complex->complex) x = sg y <=> x = y`
  (LABEL_TAC "inj") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`N:num`; `sg:complex->complex`; `bs:(complex->complex)->bool`;
    `ev:(complex->complex)->num->complex`;
    `cf:(complex->complex)->complex`; `fw:complex->complex`;
    `ps:num->bool`] MGSR_FIXED_LIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "fl") THEN
  MP_TAC(ISPECL
   [`{f:num->complex | !j. f j = Cx(&0)}`; `ps:num->bool`]
   (INST_TYPE [`:(complex->complex)#bool`,`:J`] MGSR_CLASS_SUM)) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`CARD((bs:(complex->complex)->bool) CROSS (:bool))`;
    `(bs:(complex->complex)->bool) CROSS (:bool)`;
    `\(i:(complex->complex)#bool) (p:num).
        if SND i then (sg:complex->complex)(ev (FST i) p)
        else ev (FST i) p`;
    `\(i:(complex->complex)#bool) (j:num).
        if SND i
        then
            --((sg:complex->complex)(cf (FST i) * qcoefficient (&1) (FST i) j))
        else cf (FST i) * qcoefficient (&1) (FST i) j`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[HAS_SIZE; FINITE_CROSS; FINITE_BOOL]; ALL_TAC] THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN
    ASM_SIMP_TAC[VSUM_CROSS; FINITE_BOOL; VSUM_UNIV_BOOL] THEN
    SUBGOAL_THEN
     `vsum bs
       (\h. (sg:complex->complex)
              (ITLIST (\p t. ev h p * t) (l:num list) (Cx(&1))) *
            sg(cf h) * sg(qcoefficient (&1) h j)) =
      vsum bs
       (\h. ITLIST (\p t. ev h p * t) l (Cx(&1)) *
            cf h * qcoefficient (&1) h j)`
    MP_TAC THENL
     [USE_THEN "fl" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `j:num` o CONJUNCT2) THEN
      MP_TAC(ISPECL
       [`N:num`; `bs:(complex->complex)->bool`;
        `\h:complex->complex.
            ITLIST (\p t. (ev:(complex->complex)->num->complex) h p * t)
                   l (Cx(&1))`;
        `cf:(complex->complex)->complex`; `j:num`] MGSR_LIST_QCOEFF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`sg:complex->complex`; `bs:(complex->complex)->bool`;
        `\h:complex->complex.
            ITLIST (\p t. (ev:(complex->complex)->num->complex) h p * t)
                   l (Cx(&1)) * cf h * qcoefficient (&1) h j`]
       MGSR_HOM_VSUM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `s = y - x ==> x = y ==> s = Cx(&0)`) THEN
    ASM_SIMP_TAC[GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`sg:complex->complex`; `(ev:(complex->complex)->num->complex) h`;
      `l:num list`] MGSR_ITLIST_HOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cs") THEN
  MAP_EVERY X_GEN_TAC [`h1:complex->complex`; `j:num`] THEN DISCH_TAC THEN
  REMOVE_THEN "cs" (MP_TAC o SPEC `(h1:complex->complex,T)`) THEN
  ASM_REWRITE_TAC[IN_CROSS; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num`) THEN
  ASM_SIMP_TAC[VSUM_CROSS; FINITE_BOOL; VSUM_UNIV_BOOL] THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `bs:(complex->complex)->bool`;
    `\h:complex->complex.
        if !p. p IN ps
               ==> (ev:(complex->complex)->num->complex) h p = ev h1 p
        then cf h * qcoefficient (&1) h j else Cx(&0)`] MGSR_HOM_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `s = y - x ==> s = Cx(&0) ==> y = x`) THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* 6. Dilated newforms of weight 2 as cusp forms of the level N: they are    *)
(* eigenfunctions of the Hecke operators at the indices prime to N, with     *)
(* real eigenvalues that determine the newform; the finite set of all of     *)
(* them spans the cusp forms and is linearly independent.                    *)
(* ------------------------------------------------------------------------- *)

let MGSR_DILATE_FORM = prove
 (`!N l d gg h.
        ~(N = 0) /\ l * d divides N /\ gg IN hecke_newforms (&2) l /\
        gg IN cusp_forms (&2) (congruence_subgroup_0 l) /\
        (!z. z IN upper_halfplane ==> h z = gg(Cx(&d) * z))
        ==> cusp_form 2 (congruence_subgroup_0 N) h /\
            (!p z. ~(p = 0) /\ coprime(p,N) /\ z IN upper_halfplane
                   ==> hecke p 2 h z = qcoefficient (&1) gg p * h z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `h IN cusp_forms (&2) (congruence_subgroup_0 N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC `\z. (gg:complex->complex)(Cx(&d) * z)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_OF_IMP_SUBSET];
      MP_TAC(ISPECL
       [`&2:int`; `N:num`; `l:num`; `d:num`; `gg:complex->complex`]
       HECKE_NEWFORMS_DILATION_CUSP_FORMS_CONGRUENCE_SUBGROUP_0) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `p:num`; `2`; `h:complex->complex`; `z:complex`]
   MF_BRIDGE_HECKE_GAMMA0) THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS; ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `p:num`; `&2:int`; `\z. (gg:complex->complex)(Cx(&d) * z)`;
    `h:complex->complex`; `z:complex`] HECKE_OPERATOR_LEVEL_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`N:num`; `l:num`; `d:num`; `p:num`; `&2:int`; `gg:complex->complex`;
    `z:complex`] HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS_DILATION) THEN
  ASM_SIMP_TAC[]);;

let MGSR_NEWFORM_REAL = prove
 (`!N l gg p.
        ~(N = 0) /\ l divides N /\ gg IN hecke_newforms (&2) l /\
        gg IN cusp_forms (&2) (congruence_subgroup_0 l) /\ coprime(p,N)
        ==> cnj(qcoefficient (&1) gg p) = qcoefficient (&1) gg p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ coprime(p,l)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[DIVIDES_ZERO];
      ASM_MESON_TAC[NUMBER_RULE
       `!p n l. coprime(p,n) /\ l divides n ==> coprime(p,l)`]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:num`; `&2:int`; `chi_0 l`; `gg:complex->complex`; `p:num`]
   HECKE_NEWFORMS_QCOEFFICIENT_CNJ) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0;
               CUSP_FORMS_IMP_MODULAR_FORMS; chi_0; CNJ_CX;
               COMPLEX_MUL_LID]);;

let MGSR_NEWFORM_UNIQUE = prove
 (`!N l l' gg gg'.
        ~(N = 0) /\ l divides N /\ l' divides N /\
        gg IN hecke_newforms (&2) l /\
        gg IN cusp_forms (&2) (congruence_subgroup_0 l) /\
        gg' IN hecke_newforms (&2) l' /\
        gg' IN cusp_forms (&2) (congruence_subgroup_0 l') /\
        (!p. prime p /\ ~(p divides N)
             ==> qcoefficient (&1) gg p = qcoefficient (&1) gg' p)
        ==> l = l' /\ !z. z IN upper_halfplane ==> gg z = gg' z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l = 0) /\ ~(l' = 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_ZERO]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&2:int`; `l:num`; `l':num`; `N:num`; `chi_0 l`; `chi_0 l'`;
    `gg:complex->complex`; `gg':complex->complex`]
   HECKE_NEWFORMS_STRONG_MULTIPLICITY_ONE_PRIMES) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_CHI_0; MODULAR_FORMS_CHARACTER_CHI_0;
               CUSP_FORMS_IMP_MODULAR_FORMS] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[chi_0] THEN
  SUBGOAL_THEN `coprime(p,l) /\ coprime(p,l')`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_TRANS]);;

let MGSR_BASIS_DATA = prove
 (`!N. ~(N = 0)
       ==> ?bs gn dv lv.
              FINITE bs /\
              (!h. h IN bs
                   ==> lv h * dv h divides N /\
                       gn h IN hecke_newforms (&2) (lv h) /\
                       gn h IN
                       cusp_forms (&2) (congruence_subgroup_0 (lv h)) /\
                       (!z. z IN upper_halfplane
                            ==> h z = gn h (Cx(&(dv h)) * z))) /\
              (!f. cusp_form 2 (congruence_subgroup_0 N) f
                   ==> ?cf. !z. z IN upper_halfplane
                                ==> f z = vsum bs (\h. cf h * h z)) /\
              (!cf. (!z. z IN upper_halfplane
                         ==> vsum bs (\h. cf h * h z) = Cx(&0))
                    ==> !h. h IN bs ==> cf h = Cx(&0))`,
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  ABBREV_TAC
   `bs = {RESTRICTION upper_halfplane (\z. gg(Cx(&d) * z)) |
          ?l. l * d divides N /\ gg IN hecke_newforms (&2) l /\
              gg IN cusp_forms (&2) (congruence_subgroup_0 l)}` THEN
  SUBGOAL_THEN
   `!h. h IN bs
        ==> ?gg d l.
               l * d divides N /\ gg IN hecke_newforms (&2) l /\
               gg IN cusp_forms (&2) (congruence_subgroup_0 l) /\
               (!z. z IN upper_halfplane ==> h z = gg(Cx(&d) * z))`
  MP_TAC THENL
   [EXPAND_TAC "bs" THEN REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`gg:complex->complex`; `d:num`; `l:num`] THEN
    ASM_SIMP_TAC[RESTRICTION];
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
     [RIGHT_IMP_EXISTS_THM; SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `gn:(complex->complex)->complex->complex`
   (X_CHOOSE_THEN `dv:(complex->complex)->num`
     (X_CHOOSE_THEN `lv:(complex->complex)->num` (LABEL_TAC "dat")))) THEN
  MAP_EVERY EXISTS_TAC
   [`bs:(complex->complex)->bool`;
    `gn:(complex->complex)->complex->complex`;
    `dv:(complex->complex)->num`; `lv:(complex->complex)->num`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{RESTRICTION upper_halfplane (\z. gg(Cx(&d) * z)) |
       ?l. l * d divides N /\ gg IN hecke_newforms (&2) l}` THEN
    ASM_SIMP_TAC[FINITE_HECKE_NEWFORMS_DILATIONS] THEN EXPAND_TAC "bs" THEN
    REWRITE_TAC[SUBSET; FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    USE_THEN "dat" ACCEPT_TAC;
    X_GEN_TAC `f:complex->complex` THEN
    REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `&2:int`; `f:complex->complex`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_EXPANSION) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `cf:(complex->complex)->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`N:num`; `&2:int`; `cf:(complex->complex)->complex`]
      CUSP_FORMS_CONGRUENCE_SUBGROUP_0_HECKE_NEWFORMS_DILATIONS_INDEPENDENT)
    THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 7. Forms that are old at q. For a function fa that is invariant under     *)
(* Gamma_0(n q) in weight 2, the values of PHI of fa depend only on the      *)
(* second line of a pair of lines modulo q, and the values of PHI of the     *)
(* dilate z |-> fa(q z) only on the first line.                              *)
(* ------------------------------------------------------------------------- *)

let MGSR_SLASH_UPPER = prove
 (`!q n k fa a1 b1 c1 d1 t.
        ~(q = 0) /\
        (!y w. y IN congruence_subgroup_0 (n * q) /\ w IN upper_halfplane
               ==> modular_slash k y fa w = fa w) /\
        ring_mat2 a1 b1 c1 d1 IN congruence_subgroup_0 n /\
        &q divides b1 /\ t IN upper_halfplane
        ==> modular_slash k (ring_mat2 a1 b1 c1 d1) (\w. fa(w / Cx(&q))) t =
            fa(t / Cx(&q))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "law")
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "det") (LABEL_TAC "nc"))
     (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:int` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `t / Cx(&q) IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC MGSP_DIV_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "law" (MP_TAC o SPECL
   [`ring_mat2 a1 b2 (&q * c1) d1:int^2^2`; `t / Cx(&q)`]) THEN
  ASM_REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "det" MP_TAC THEN CONV_TAC INT_RING;
      REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN USE_THEN "nc" MP_TAC THEN
      CONV_TAC INTEGER_RULE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `~(Cx(&q) = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(real_of_int c1) * t + Cx(real_of_int d1) = Cx(&0))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`ring_mat2 a1 (&q * b2) c1 d1:int^2^2`; `t:complex`]
      AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
    ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; AUTOMORPHY_FACTOR_MAT2];
    ALL_TAC] THEN
  REWRITE_TAC[modular_slash; FRACTIONAL_LINEAR_MAT2;
              AUTOMORPHY_FACTOR_MAT2] THEN
  REWRITE_TAC[int_mul_th; int_of_num_th; CX_MUL] THEN
  BINOP_TAC THENL [AP_TERM_TAC; AP_THM_TAC THEN AP_TERM_TAC] THEN
  UNDISCH_TAC `~(Cx(&q) = Cx(&0))` THEN
  UNDISCH_TAC `~(Cx(real_of_int c1) * t + Cx(real_of_int d1) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let MGSR_LIFT_LINES = prove
 (`!q n x x'.
        prime q /\ ~(q divides n) /\
        x IN ml_line_pairs q /\ x' IN ml_line_pairs q
        ==> ?s u. s IN congruence_subgroup_0 n /\
                  u IN congruence_subgroup_0 n /\
                  mgs_lift q n (mgs_pairs_act q) (ml_line_pairs_base q) x =
                  s /\
                  mgs_lift q n (mgs_pairs_act q) (ml_line_pairs_base q) x' =
                  group_mul modular_group s u /\
                  (FST x = FST x' ==> &q divides u$2$1) /\
                  (SND x = SND x' ==> &q divides u$1$2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`; `ml_line_pairs_base q`]
   MGSP_RED_ACTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "r2")
   (CONJUNCTS_THEN2 (LABEL_TAC "r3") (CONJUNCTS_THEN2 (K ALL_TAC)
     ASSUME_TAC)))) THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `x':(int^2->bool)#(int^2->bool)`]
   MGSP_LIFT) THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `x:(int^2->bool)#(int^2->bool)`]
   MGSP_LIFT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = mgs_lift q n (mgs_pairs_act q) (ml_line_pairs_base q) x` THEN
  ABBREV_TAC
   `s' = mgs_lift q n (mgs_pairs_act q) (ml_line_pairs_base q) x'` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sx")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tx")) THEN
  MP_TAC(SPECL [`n:num`; `s:int^2^2`] MGSC_GAMMA0_II) THEN
  MP_TAC(SPECL [`n:num`; `s':int^2^2`] MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC `s:int^2^2` THEN
  EXISTS_TAC
   `group_mul modular_group (group_inv modular_group s) (s':int^2^2)` THEN
  SUBGOAL_THEN
   `group_mul modular_group (group_inv modular_group s) (s':int^2^2) IN
    congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul modular_group (group_inv modular_group s) (s':int^2^2) IN
    group_carrier(special_linear_group integer_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM modular_group] THEN ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (group_mul modular_group (group_inv modular_group s) (s':int^2^2)))
      (ml_line_pairs_base q) =
    mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (group_inv modular_group s)) x' /\
    mgs_pairs_act q
      (ring_matrix_map (ring_of_int (integer_mod_ring q))
        (group_inv modular_group s)) x =
    ml_line_pairs_base q`
  (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e0")) THENL
   [CONJ_TAC THENL
     [USE_THEN "r2" (MP_TAC o SPECL
       [`group_inv modular_group (s:int^2^2)`; `s':int^2^2`;
        `ml_line_pairs_base q`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "tx" (fun th -> REWRITE_TAC[th]);
      USE_THEN "r3" (MP_TAC o SPECL
       [`s:int^2^2`; `ml_line_pairs_base q`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1) THEN
      USE_THEN "sx" (fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [MP_TAC(SPECL
     [`q:num`;
      `group_mul modular_group (group_inv modular_group s) (s':int^2^2)`]
     MLSHAP_LINE1_FIX_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "e1" (MP_TAC o AP_TERM
     `FST:(int^2->bool)#(int^2->bool)->int^2->bool`) THEN
    REMOVE_THEN "e0" (MP_TAC o AP_TERM
     `FST:(int^2->bool)#(int^2->bool)->int^2->bool`) THEN
    ASM_REWRITE_TAC[mgs_pairs_act; ml_line_pairs_base] THEN MESON_TAC[];
    MP_TAC(SPECL
     [`q:num`;
      `group_mul modular_group (group_inv modular_group s) (s':int^2^2)`]
     MLSHAP_LINE2_FIX_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REMOVE_THEN "e1" (MP_TAC o AP_TERM
     `SND:(int^2->bool)#(int^2->bool)->int^2->bool`) THEN
    REMOVE_THEN "e0" (MP_TAC o AP_TERM
     `SND:(int^2->bool)#(int^2->bool)->int^2->bool`) THEN
    ASM_REWRITE_TAC[mgs_pairs_act; ml_line_pairs_base] THEN MESON_TAC[]]);;

let MGSR_PHI_SAME = prove
 (`!q n fd x x' z s u.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\
        x IN ml_line_pairs q /\ x' IN ml_line_pairs q /\
        z IN upper_halfplane /\
        s IN congruence_subgroup_0 n /\ u IN congruence_subgroup_0 n /\
        mgs_lift q n (mgs_pairs_act q) (ml_line_pairs_base q) x = s /\
        mgs_lift q n (mgs_pairs_act q) (ml_line_pairs_base q) x' =
        group_mul modular_group s u /\
        (!t. t IN upper_halfplane
             ==> modular_slash (&2) (group_inv modular_group u)
                   (\t. fd(t / Cx(&q))) t = fd(t / Cx(&q)))
        ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) fd z x =
            mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) fd z x'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `group_mul modular_group s u IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `s:int^2^2`] MGSC_GAMMA0_II) THEN
  MP_TAC(SPECL [`n:num`; `u:int^2^2`] MGSC_GAMMA0_II) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_SIMP_TAC[MGSC_PHI_AT; ZCHAR_CHI_0_GAMMA0; COMPLEX_MUL_LID] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`&2:int`; `\t. (fd:complex->complex)(t / Cx(&q))`; `Cx(&1)`;
    `s:int^2^2`; `u:int^2^2`; `z:complex`] MGSP_SLASH_COSET) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID]);;

let MGSR_OLD_FIRST = prove
 (`!q n fa x x' z.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\
        (!y t. y IN congruence_subgroup_0 (n * q) /\ t IN upper_halfplane
               ==> modular_slash (&2) y fa t = fa t) /\
        x IN ml_line_pairs q /\ x' IN ml_line_pairs q /\
        FST x = FST x' /\ z IN upper_halfplane
        ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) (\w. fa(Cx(&q) * w)) z x =
            mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) (\w. fa(Cx(&q) * w)) z x'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL
   [`q:num`; `n:num`; `x:(int^2->bool)#(int^2->bool)`;
    `x':(int^2->bool)#(int^2->bool)`] MGSR_LIFT_LINES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` (X_CHOOSE_THEN `u:int^2^2`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC MGSR_PHI_SAME THEN
  MAP_EVERY EXISTS_TAC [`s:int^2^2`; `u:int^2^2`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!t. Cx(&q) * t / Cx(&q) = t`
   (fun th -> REWRITE_TAC[th; ETA_AX]) THENL
   [SUBGOAL_THEN `~(Cx(&q) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_MESON_TAC[PRIME_0];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  USE_THEN "inv" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC IN_SUBGROUP_INV THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
  UNDISCH_TAC `u IN congruence_subgroup_0 n` THEN
  REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; GSYM INT_OF_NUM_MUL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `coprime(&q:int,&n)` MP_TAC THENL
   [REWRITE_TAC[GSYM num_coprime] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    ALL_TAC] THEN
  UNDISCH_TAC `&n divides (u:int^2^2)$2$1` THEN
  UNDISCH_TAC `&q divides (u:int^2^2)$2$1` THEN
  CONV_TAC INTEGER_RULE);;

let MGSR_OLD_SECOND = prove
 (`!q n fa x x' z.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\
        (!y t. y IN congruence_subgroup_0 (n * q) /\ t IN upper_halfplane
               ==> modular_slash (&2) y fa t = fa t) /\
        x IN ml_line_pairs q /\ x' IN ml_line_pairs q /\
        SND x = SND x' /\ z IN upper_halfplane
        ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) fa z x =
            mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) fa z x'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "inv")
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL
   [`q:num`; `n:num`; `x:(int^2->bool)#(int^2->bool)`;
    `x':(int^2->bool)#(int^2->bool)`] MGSR_LIFT_LINES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2` (X_CHOOSE_THEN `u:int^2^2`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC MGSR_PHI_SAME THEN
  MAP_EVERY EXISTS_TAC [`s:int^2^2`; `u:int^2^2`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `&2:int`; `fa:complex->complex`;
    `(group_inv modular_group u:int^2^2)$1$1`;
    `(group_inv modular_group u:int^2^2)$1$2`;
    `(group_inv modular_group u:int^2^2)$2$1`;
    `(group_inv modular_group u:int^2^2)$2$2`; `t:complex`]
   MGSR_SLASH_UPPER) THEN
  REWRITE_TAC[GSYM RING_MAT2_EXPAND] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[PRIME_0];
    MATCH_MP_TAC IN_SUBGROUP_INV THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    MP_TAC(SPEC `u:int^2^2` MODULAR_GROUP_INV_COMPONENT) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[MGSC_GAMMA0_II];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    ASM_REWRITE_TAC[INT_DIVIDES_RNEG]]);;

(* ------------------------------------------------------------------------- *)
(* 8. The class of a newform. A dilate of a newform whose level is not       *)
(* divisible by q^2 is old at q, so its PHI is a function of one line; a     *)
(* dilate of a newform gg of a level n' q^2 has its PHI in the type of gg.   *)
(* ------------------------------------------------------------------------- *)

let MGSR_LINES_SPLIT = prove
 (`!(xs:A#B->bool) (p1:A#B->complex) p2.
        (!x x'. x IN xs /\ x' IN xs /\ FST x = FST x' ==> p1 x = p1 x') /\
        (!x x'. x IN xs /\ x' IN xs /\ SND x = SND x' ==> p2 x = p2 x')
        ==> ?u v. !x. x IN xs ==> p1 x + p2 x = u(FST x) + v(SND x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\l:A. (p1:A#B->complex)(@y. y IN xs /\ l = FST y)` THEN
  EXISTS_TAC `\l:B. (p2:A#B->complex)(@y. y IN xs /\ l = SND y)` THEN
  X_GEN_TAC `x:A#B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN BINOP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SELECT_CONV THEN EXISTS_TAC `x:A#B` THEN ASM_REWRITE_TAC[]);;

let MGSR_NT_OLD = prove
 (`!q n l d.
        prime q /\ l * d divides n * q EXP 2 /\ ~(q EXP 2 divides l) /\
        ~(q divides d)
        ==> l * d divides n * q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,d)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_MESON_TAC[PRIME_0]; ALL_TAC] THEN
  ASM_CASES_TAC `q divides l` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `l1:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    SUBGOAL_THEN `coprime(q,l1)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
      UNDISCH_TAC `~(q EXP 2 divides q * l1)` THEN REWRITE_TAC[EXP_2] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    SUBGOAL_THEN `l1 * d divides n * q` MP_TAC THENL
     [MP_TAC(SPECL [`l1 * d`; `n * q`; `q:num`] DIVIDES_LMUL2_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `(q * l1) * d divides n * q EXP 2` THEN
      REWRITE_TAC[EXP_2; MULT_AC];
      ALL_TAC] THEN
    UNDISCH_TAC `coprime(q,l1)` THEN UNDISCH_TAC `coprime(q,d)` THEN
    CONV_TAC NUMBER_RULE;
    SUBGOAL_THEN `coprime(q,l)` MP_TAC THENL
     [ASM_SIMP_TAC[PRIME_COPRIME_EQ]; ALL_TAC] THEN
    UNDISCH_TAC `coprime(q,d)` THEN
    UNDISCH_TAC `l * d divides n * q EXP 2` THEN REWRITE_TAC[EXP_2] THEN
    CONV_TAC NUMBER_RULE]);;

let MGSR_OLD_ELEMENT = prove
 (`!q n l d gg h.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\
        l * d divides n * q EXP 2 /\ ~(q EXP 2 divides l) /\
        gg IN hecke_newforms (&2) l /\
        gg IN cusp_forms (&2) (congruence_subgroup_0 l) /\
        (!w. w IN upper_halfplane ==> h w = gg(Cx(&d) * w))
        ==> (!z x x'. z IN upper_halfplane /\ x IN ml_line_pairs q /\
                      x' IN ml_line_pairs q /\ FST x = FST x'
                      ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                            (mgs_pairs_act q) (ml_line_pairs_base q) h z x =
                          mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                            (mgs_pairs_act q) (ml_line_pairs_base q) h z
                            x') \/
            (!z x x'. z IN upper_halfplane /\ x IN ml_line_pairs q /\
                      x' IN ml_line_pairs q /\ SND x = SND x'
                      ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                            (mgs_pairs_act q) (ml_line_pairs_base q) h z x =
                          mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                            (mgs_pairs_act q) (ml_line_pairs_base q) h z
                            x')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(n * q = 0) /\ coprime(q,n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ; MULT_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_CASES_TAC `q divides d` THENL
   [DISJ1_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d1:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    SUBGOAL_THEN `l * d1 divides n * q` ASSUME_TAC THENL
     [MP_TAC(SPECL [`l * d1`; `n * q`; `q:num`] DIVIDES_LMUL2_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      UNDISCH_TAC `l * q * d1 divides n * q EXP 2` THEN
      REWRITE_TAC[EXP_2; MULT_AC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y t. y IN congruence_subgroup_0 (n * q) /\ t IN upper_halfplane
            ==> modular_slash (&2) y
                  (\w. (gg:complex->complex)(Cx(&d1) * w)) t =
                gg(Cx(&d1) * t)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`n * q`; `l:num`; `d1:num`; `gg:complex->complex`;
        `\w. (gg:complex->complex)(Cx(&d1) * w)`] MGSR_DILATE_FORM) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP MGSC_FORM o CONJUNCT1) THEN
      REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC
     [`z:complex`; `x:(int^2->bool)#(int^2->bool)`;
      `x':(int^2->bool)#(int^2->bool)`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL
     [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
      `mgs_pairs_act q`; `ml_line_pairs_base q`;
      `\w. (gg:complex->complex)(Cx(&d1) * Cx(&q) * w)`;
      `h:complex->complex`; `z:complex`] MGSR_PHI_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
      CONV_TAC COMPLEX_RING;
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`q:num`; `n:num`; `\w. (gg:complex->complex)(Cx(&d1) * w)`;
      `x:(int^2->bool)#(int^2->bool)`; `x':(int^2->bool)#(int^2->bool)`;
      `z:complex`] MGSR_OLD_FIRST) THEN
    ASM_REWRITE_TAC[];
    DISJ2_TAC THEN
    SUBGOAL_THEN `l * d divides n * q` ASSUME_TAC THENL
     [MATCH_MP_TAC MGSR_NT_OLD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n * q`; `l:num`; `d:num`; `gg:complex->complex`;
      `h:complex->complex`] MGSR_DILATE_FORM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2 o MATCH_MP MGSC_FORM o CONJUNCT1) THEN
    MAP_EVERY X_GEN_TAC
     [`z:complex`; `x:(int^2->bool)#(int^2->bool)`;
      `x':(int^2->bool)#(int^2->bool)`] THEN
    STRIP_TAC THEN MATCH_MP_TAC MGSR_OLD_SECOND THEN ASM_REWRITE_TAC[]]);;

let MGSR_VSUM_DELTA_MUL = prove
 (`!s (a:num) (fn:num->complex).
        a IN s
        ==> vsum s (\e. (if e = a then Cx(&1) else Cx(&0)) * fn e) = fn a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\e. (if e = a then Cx(&1) else Cx(&0)) * (fn:num->complex) e) =
    (\e. if e = a then fn a else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0] THEN GEN_TAC THEN
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

let MGSR_NEW_ELEMENT = prove
 (`!q n1 D d gg h.
        prime q /\ ~(n1 * D = 0) /\ ~(q divides n1 * D) /\
        gg IN hecke_newforms (&2) (n1 * q EXP 2) /\
        gg IN cusp_forms (&2) (congruence_subgroup_0 (n1 * q EXP 2)) /\
        d divides D /\
        (!w. w IN upper_halfplane ==> h w = gg(Cx(&d) * w))
        ==> !z. z IN upper_halfplane
                ==> mgs_phi q (n1 * D) (&2) (chi_0 (n1 * D))
                      (ml_line_pairs q) (mgs_pairs_act q)
                      (ml_line_pairs_base q) h z IN
                    mgs_type q n1 (&2) (chi_0 n1) (ml_line_pairs q)
                      (mgs_pairs_act q) (ml_line_pairs_base q) gg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(n1 = 0) /\ ~(D = 0) /\ ~(q divides n1) /\ ~(q divides D)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ASM_MESON_TAC[MULT_CLAUSES];
      ASM_MESON_TAC[DIVIDES_RMUL]; ASM_MESON_TAC[DIVIDES_LMUL]];
    ALL_TAC] THEN
  MATCH_MP_TAC MG_S_PROP_A_OLD THEN
  EXISTS_TAC `\e:num. if e = d then Cx(&1) else Cx(&0)` THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN REPEAT CONJ_TAC THENL
   [INT_ARITH_TAC;
    MATCH_MP_TAC MGSC_FORM_LAW THEN
    ASM_REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0];
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ];
    X_GEN_TAC `j:num` THEN REWRITE_TAC[chi_0; COPRIME_RMUL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`{e | e divides D}`; `d:num`;
      `\e:num. (gg:complex->complex)(Cx(&e) * z)`]
     MGSR_VSUM_DELTA_MUL) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[]]);;

let MGSR_PHI_NONZERO = prove
 (`!m n (xs:P->bool) a x0 f.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) f /\
        ~(!z. z IN upper_halfplane ==> f z = Cx(&0))
        ==> ?z. z IN upper_halfplane /\
                ~(mgs_phi m n (&2) (chi_0 n) xs a x0 f z x0 = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `Cx(&m) * z1` THEN
  SUBGOAL_THEN `Cx(&m) * z1 IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `&2:int`; `chi_0 n`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`; `Cx(&m) * z1`]
   MGSA_PHI_BASE) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN ANTS_TAC THENL
   [MATCH_MP_TAC MGSC_FORM_LAW THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(Cx(&m) * z1) / Cx(&m) = z1`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `~(Cx(&m) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let MGSR_PHI_SUM_IN = prove
 (`!m n k c (xs:P->bool) a x0 wt (s:J->bool) cf
    (fs:J->complex->complex) z.
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        FINITE s /\
        (!i. i IN s ==> mgs_phi m n k c xs a x0 (fs i) z IN wt)
        ==> mgs_phi m n k c xs a x0 (\w. vsum s (\i. cf i * fs i w)) z IN
            wt`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mgs_phi m n k c (xs:P->bool) a x0
      (\w. vsum s (\i:J. cf i * fs i w)) z =
    RESTRICTION xs
     (\x. vsum s (\i. cf i * mgs_phi m n k c xs a x0 (fs i) z x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
      PERMUTATION_MODULE_EQ) THEN
    REWRITE_TAC[MGSA_PHI_IN_CARRIER; MGSA_IN_CARRIER] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; MGSR_PHI_VSUM];
    MP_TAC(ISPECL
     [`xs:P->bool`; `wt:(P->complex)->bool`;
      `\i:J. mgs_phi m n k c (xs:P->bool) a x0
               ((fs:J->complex->complex) i) z`;
      `cf:J->complex`; `s:J->bool`] MGSR_SUBMODULE_COMBINATION) THEN
    ASM_REWRITE_TAC[]]);;

let MGSR_DISJ_CHOICE = prove
 (`!(cs:A->bool) P Q.
        (!h. h IN cs ==> P h \/ Q h)
        ==> ?kp. !h. h IN cs ==> (kp h ==> P h) /\ (~kp h ==> Q h)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `P:A->bool` THEN ASM_MESON_TAC[]);;

(* A combination of forms that are old at q whose PHI has its values in a    *)
(* simple type is zero.                                                      *)
let MGSR_CLASS_OLD = prove
 (`!q n wt cs cf fg.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\ mgs_simple_type q wt /\
        FINITE cs /\
        (!h. h IN cs
             ==> (!z x x'. z IN upper_halfplane /\ x IN ml_line_pairs q /\
                           x' IN ml_line_pairs q /\ FST x = FST x'
                           ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                                 (mgs_pairs_act q) (ml_line_pairs_base q)
                                 h z x =
                               mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                                 (mgs_pairs_act q) (ml_line_pairs_base q)
                                 h z x') \/
                 (!z x x'. z IN upper_halfplane /\ x IN ml_line_pairs q /\
                           x' IN ml_line_pairs q /\ SND x = SND x'
                           ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                                 (mgs_pairs_act q) (ml_line_pairs_base q)
                                 h z x =
                               mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                                 (mgs_pairs_act q) (ml_line_pairs_base q)
                                 h z x')) /\
        cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) fg /\
        (!z. z IN upper_halfplane
             ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) fg z IN wt) /\
        (!z. z IN upper_halfplane ==> fg z = vsum cs (\h. cf h * h z))
        ==> !z. z IN upper_halfplane ==> fg z = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `kp:(complex->complex)->bool` (LABEL_TAC "kp") o
        MATCH_MP MGSR_DISJ_CHOICE)
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "in")
         (LABEL_TAC "exp"))))))))) THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  SUBGOAL_THEN
   `!z x. z IN upper_halfplane /\ x IN ml_line_pairs q
          ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                (mgs_pairs_act q) (ml_line_pairs_base q) fg z x = Cx(&0)`
  (LABEL_TAC "zero") THENL
   [ALL_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `Cx(&q) * z IN upper_halfplane /\ (Cx(&q) * z) / Cx(&q) = z`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE] THEN
      SUBGOAL_THEN `~(Cx(&q) = Cx(&0))` MP_TAC THENL
       [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
      `mgs_pairs_act q`; `ml_line_pairs_base q`; `fg:complex->complex`;
      `Cx(&q) * z`] MGSA_PHI_BASE) THEN
    ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN ANTS_TAC THENL
     [MATCH_MP_TAC MGSC_FORM_LAW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[]] THEN
  MAP_EVERY X_GEN_TAC [`z:complex`; `x:(int^2->bool)#(int^2->bool)`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ml_line_pairs q`;
    `\x:(int^2->bool)#(int^2->bool).
        vsum {h | h IN cs /\ kp h}
             (\h:complex->complex.
                 cf h *
                 mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) h z x)`;
    `\x:(int^2->bool)#(int^2->bool).
        vsum {h | h IN cs /\ ~kp h}
             (\h:complex->complex.
                 cf h *
                 mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) h z x)`]
   MGSR_LINES_SPLIT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `h:complex->complex` THEN
    STRIP_TAC THEN AP_TERM_TAC THEN
    USE_THEN "kp" (MP_TAC o SPEC `h:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(int^2->bool)->complex`
   (X_CHOOSE_THEN `v:(int^2->bool)->complex` (LABEL_TAC "uv"))) THEN
  MP_TAC(ISPECL
   [`q:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
       (ml_line_pairs_base q) fg z`;
    `u:(int^2->bool)->complex`; `v:(int^2->bool)->complex`]
   MGSR_LINE_FUNCTIONS_ZERO) THEN
  USE_THEN "in" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `y:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
    `mgs_pairs_act q`; `ml_line_pairs_base q`;
    `\w:complex. vsum cs (\h:complex->complex. cf h * h w)`;
    `fg:complex->complex`; `z:complex`] MGSR_PHI_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
    `mgs_pairs_act q`; `ml_line_pairs_base q`;
    `cs:(complex->complex)->bool`; `cf:(complex->complex)->complex`;
    `\h:complex->complex. h`; `z:complex`;
    `y:(int^2->bool)#(int^2->bool)`] MGSR_PHI_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`cs:(complex->complex)->bool`; `kp:(complex->complex)->bool`;
    `\h:complex->complex.
        cf h *
        mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
          (ml_line_pairs_base q) h z y`;
    `\h:complex->complex.
        cf h *
        mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
          (ml_line_pairs_base q) h z y`] VSUM_CASES) THEN
  ASM_REWRITE_TAC[COND_ID] THEN DISCH_THEN SUBST1_TAC THEN
  USE_THEN "uv" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* A nonzero combination of dilates of a newform gg of a level n1 q^2 whose  *)
(* PHI has its values in a submodule wt: the type of gg lies in wt, and so   *)
(* do the values of PHI of every one of the dilates.                         *)
let MGSR_CLASS_NEW = prove
 (`!q n1 D wt cs gg dv cf fg.
        prime q /\ ~(n1 * D = 0) /\ ~(q divides n1 * D) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring q))
          (product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))
          (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) wt /\
        FINITE cs /\
        gg IN hecke_newforms (&2) (n1 * q EXP 2) /\
        gg IN cusp_forms (&2) (congruence_subgroup_0 (n1 * q EXP 2)) /\
        (!h. h IN cs
             ==> dv h divides D /\
                 (!w. w IN upper_halfplane ==> h w = gg(Cx(&(dv h)) * w))) /\
        cusp_form 2 (congruence_subgroup_0 ((n1 * D) * q EXP 2)) fg /\
        (!z. z IN upper_halfplane
             ==> mgs_phi q (n1 * D) (&2) (chi_0 (n1 * D)) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) fg z IN wt) /\
        ~(!z. z IN upper_halfplane ==> fg z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> fg z = vsum cs (\h. cf h * h z))
        ==> !h z. h IN cs /\ z IN upper_halfplane
                  ==> mgs_phi q (n1 * D) (&2) (chi_0 (n1 * D))
                        (ml_line_pairs q) (mgs_pairs_act q)
                        (ml_line_pairs_base q) h z IN wt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(n1 = 0) /\ ~(D = 0) /\ ~(q divides n1) /\ ~(q = 0) /\
    coprime(q,n1 * D)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MULT_CLAUSES]; ASM_SMT_TAC[MULT_CLAUSES];
      ASM_SMT_TAC[DIVIDES_RMUL]; ASM_SMT_TAC[PRIME_0]];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  MP_TAC(ISPECL
   [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`; `ml_line_pairs_base q`]
   MGSA_FUN_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `t0 = mgs_type q n1 (&2) (chi_0 n1) (ml_line_pairs q) (mgs_pairs_act q)
           (ml_line_pairs_base q) gg` THEN
  MP_TAC(ISPECL
   [`q:num`; `n1:num`; `&2:int`; `chi_0 n1`; `gg:complex->complex`]
   MG_S_PROP_A) THEN
  ASM_REWRITE_TAC[DIRICHLET_CHARACTER_CHI_0] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [INT_ARITH_TAC;
      MATCH_MP_TAC MGSC_FORM_LAW THEN
      ASM_REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0]];
    REWRITE_TAC[mgs_simple_type] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tsub")
     (CONJUNCTS_THEN2 (LABEL_TAC "tirr") (K ALL_TAC)))] THEN
  USE_THEN "tsub" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  SUBGOAL_THEN
   `!h z. h IN cs /\ z IN upper_halfplane
          ==> mgs_phi q (n1 * D) (&2) (chi_0 (n1 * D)) (ml_line_pairs q)
                (mgs_pairs_act q) (ml_line_pairs_base q) h z IN t0`
  (LABEL_TAC "elt") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "t0" THEN
    MP_TAC(ISPECL
     [`q:num`; `n1:num`; `D:num`; `(dv:(complex->complex)->num) h`;
      `gg:complex->complex`; `h:complex->complex`] MGSR_NEW_ELEMENT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> mgs_phi q (n1 * D) (&2) (chi_0 (n1 * D)) (ml_line_pairs q)
              (mgs_pairs_act q) (ml_line_pairs_base q) fg z IN t0`
  (LABEL_TAC "fgt") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`q:num`; `n1 * D`; `&2:int`; `chi_0 (n1 * D)`; `ml_line_pairs q`;
      `mgs_pairs_act q`; `ml_line_pairs_base q`;
      `\w:complex. vsum cs (\h:complex->complex. cf h * h w)`;
      `fg:complex->complex`; `z:complex`] MGSR_PHI_EQ) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`q:num`; `n1 * D`; `&2:int`; `chi_0 (n1 * D)`; `ml_line_pairs q`;
      `mgs_pairs_act q`; `ml_line_pairs_base q`;
      `t0:((int^2->bool)#(int^2->bool)->complex)->bool`;
      `cs:(complex->complex)->bool`; `cf:(complex->complex)->complex`;
      `\h:complex->complex. h`; `z:complex`] MGSR_PHI_SUM_IN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `n1 * D`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `fg:complex->complex`] MGSR_PHI_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `mgs_phi q (n1 * D) (&2) (chi_0 (n1 * D)) (ml_line_pairs q)
      (mgs_pairs_act q) (ml_line_pairs_base q) fg z0 IN t0 INTER wt`
  (LABEL_TAC "mem") THENL [ASM_SIMP_TAC[IN_INTER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `product_module (ml_line_pairs q)
       (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`;
    `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
     int^2^2->((int^2->bool)#(int^2->bool)->complex)->
     ((int^2->bool)#(int^2->bool)->complex)`;
    `t0:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGSR_IRREDUCIBLE_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `t0 INTER (wt:((int^2->bool)#(int^2->bool)->complex)->bool)` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUBMODULE_INTER THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTER_SUBSET]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cas")) THENL
   [REMOVE_THEN "mem" MP_TAC THEN ASM_REWRITE_TAC[IN_SING] THEN
    DISCH_THEN(MP_TAC o C AP_THM `ml_line_pairs_base q`) THEN
    ASM_REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                    RESTRICTION];
    MAP_EVERY X_GEN_TAC [`h:complex->complex`; `z:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "elt" (MP_TAC o SPECL [`h:complex->complex`; `z:complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    USE_THEN "cas" (fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    SIMP_TAC[IN_INTER]]);;

let MGSR_NT_NEW0 = prove
 (`!q n1 n d.
        ~(q = 0) /\ (n1 * q EXP 2) * d divides n * q EXP 2
        ==> n1 divides n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n1 * d divides n` MP_TAC THENL
   [MP_TAC(SPECL [`n1 * d`; `n:num`; `q EXP 2`] DIVIDES_LMUL2_EQ) THEN
    ASM_REWRITE_TAC[EXP_EQ_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[MULT_AC];
    CONV_TAC NUMBER_RULE]);;

let MGSR_NT_NEW = prove
 (`!q n1 D d.
        ~(q = 0) /\ ~(n1 = 0) /\
        (n1 * q EXP 2) * d divides (n1 * D) * q EXP 2
        ==> d divides D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `D:num`; `q EXP 2 * n1`] DIVIDES_LMUL2_EQ) THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[MULT_AC]);;

(* The class of a newform: if a nonzero combination of dilates of one        *)
(* newform has its PHI in a simple type wt, then the level of the newform    *)
(* is divisible by q^2 and PHI of every one of the dilates has its values    *)
(* in wt.                                                                    *)
let MGSR_CLASS_TYPE = prove
 (`!q n wt cs gn dv lv cf fg.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\ mgs_simple_type q wt /\
        FINITE cs /\
        (!h. h IN cs
             ==> lv h * dv h divides n * q EXP 2 /\
                 gn h IN hecke_newforms (&2) (lv h) /\
                 gn h IN cusp_forms (&2) (congruence_subgroup_0 (lv h)) /\
                 (!z. z IN upper_halfplane
                      ==> h z = gn h (Cx(&(dv h)) * z))) /\
        (!h h'. h IN cs /\ h' IN cs
                ==> lv h = lv h' /\
                    !z. z IN upper_halfplane ==> gn h z = gn h' z) /\
        cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) fg /\
        (!z. z IN upper_halfplane
             ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) fg z IN wt) /\
        ~(!z. z IN upper_halfplane ==> fg z = Cx(&0)) /\
        (!z. z IN upper_halfplane ==> fg z = vsum cs (\h. cf h * h z))
        ==> !h z. h IN cs /\ z IN upper_halfplane
                  ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                        (mgs_pairs_act q) (ml_line_pairs_base q) h z IN wt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dat")
       (CONJUNCTS_THEN2 (LABEL_TAC "same") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `~(q = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`hc:complex->complex`; `z:complex`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `q EXP 2 divides (lv:(complex->complex)->num) hc` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `n1:num` MP_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [MULT_SYM] THEN
    DISCH_THEN(LABEL_TAC "l0") THEN
    USE_THEN "dat" (MP_TAC o SPEC `hc:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    USE_THEN "l0" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `n1 divides n` MP_TAC THENL
     [MATCH_MP_TAC MGSR_NT_NEW0 THEN
      MAP_EVERY EXISTS_TAC
       [`q:num`; `(dv:(complex->complex)->num) hc`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:num` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `~(n1 = 0)` ASSUME_TAC THENL
     [ASM_SMT_TAC[MULT_CLAUSES]; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`q:num`; `n1:num`; `D:num`;
      `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
      `cs:(complex->complex)->bool`;
      `(gn:(complex->complex)->complex->complex) hc`;
      `dv:(complex->complex)->num`; `cf:(complex->complex)->complex`;
      `fg:complex->complex`] MGSR_CLASS_NEW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `mgs_simple_type q wt` THEN
        REWRITE_TAC[mgs_simple_type] THEN SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
      USE_THEN "same" (MP_TAC o SPECL
       [`h:complex->complex`; `hc:complex->complex`]) THEN
      (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
      USE_THEN "l0" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sg")) THEN
      USE_THEN "dat" (MP_TAC o SPEC `h:complex->complex`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hx")))) THEN
      SUBGOAL_THEN `(dv:(complex->complex)->num) h divides D`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MGSR_NT_NEW THEN
        MAP_EVERY EXISTS_TAC [`q:num`; `n1:num`] THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `~((dv:(complex->complex)->num) h = 0)` ASSUME_TAC THENL
       [ASM_SMT_TAC[DIVIDES_ZERO; MULT_CLAUSES]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      USE_THEN "hx" (MP_TAC o SPEC `w:complex`) THEN
      (ANTS_TAC THENL
        [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
      USE_THEN "sg" MATCH_MP_TAC THEN
      MP_TAC(SPECL [`(dv:(complex->complex)->num) h`; `w:complex`]
        DILATION_IN_UPPER_HALFPLANE) THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL
     [`q:num`; `n:num`;
      `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
      `cs:(complex->complex)->bool`; `cf:(complex->complex)->complex`;
      `fg:complex->complex`] MGSR_CLASS_OLD) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "same" (MP_TAC o SPECL
     [`h:complex->complex`; `hc:complex->complex`]) THEN
    (ANTS_TAC THENL
      [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)]) THEN
    MATCH_MP_TAC MGSR_OLD_ELEMENT THEN
    MAP_EVERY EXISTS_TAC
     [`(lv:(complex->complex)->num) h`; `(dv:(complex->complex)->num) h`;
      `(gn:(complex->complex)->complex->complex) h`] THEN
    USE_THEN "dat" (MP_TAC o SPEC `h:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* 9. Assembly. A cusp form that is an eigenfunction with one system of      *)
(* eigenvalues is a combination of the basis elements with that system; an   *)
(* irreducible submodule that holds a nonzero element ph together with       *)
(* sg o ph is stable under ph |-> sg o ph.                                   *)
(* ------------------------------------------------------------------------- *)

let MGSR_CLASS_EIGEN = prove
 (`!p cs cf lam z.
        ~(p = 0) /\ FINITE cs /\
        (!h. h IN cs ==> hecke p 2 h z = lam * h z)
        ==> hecke p 2 (\z. vsum cs (\h. cf h * h z)) z =
            lam * vsum cs (\h. cf h * h z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `2`; `\h:complex->complex. h`;
    `cf:(complex->complex)->complex`; `cs:(complex->complex)->bool`]
   HECKE_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `FINITE(cs:(complex->complex)->bool)`
   (fun th -> SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; th]) THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let MGSR_INVARIANT_OF_ELEMENT = prove
 (`!sg sg' m (xs:P->bool) a wt ph0 x1.
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        group_action (general_linear_group (integer_mod_ring m)) xs a /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        irreducible_group_module complex_ring
          (general_linear_group (integer_mod_ring m))
          (subgroup_generated
            (FST(product_module xs (\x:P. ring_module complex_ring))) wt,
           SND(product_module xs (\x:P. ring_module complex_ring)))
          (mgs_fun_act m a xs) /\
        ph0 IN wt /\ x1 IN xs /\ ~(ph0 x1 = Cx(&0)) /\
        RESTRICTION xs (\x. sg(ph0 x)) IN wt
        ==> !ph. ph IN wt ==> RESTRICTION xs (\x. sg(ph x)) IN wt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [RING_ISOMORPHISMS_SYM]) THEN
  MP_TAC(ISPECL
   [`sg':complex->complex`; `sg:complex->complex`; `m:num`; `xs:P->bool`;
    `a:int^2^2->P->P`; `wt:(P->complex)->bool`]
   MGSR_TWIST_GROUP_SUBMODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`]
    MGSR_FUN_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `product_module xs (\x:P. ring_module complex_ring)`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->P->complex`;
    `wt:(P->complex)->bool`] MGSR_GSUB_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `(ph0:P->complex) IN
    wt INTER
    IMAGE (\ph:P->complex.
             RESTRICTION xs (\x:P. (sg':complex->complex)(ph x))) wt`
  (LABEL_TAC "mem") THENL
   [ASM_REWRITE_TAC[IN_INTER; IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION xs (\x:P. (sg:complex->complex)(ph0 x))` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`sg:complex->complex`; `sg':complex->complex`; `xs:P->bool`;
      `ph0:P->complex`] MGSR_TWIST_INV) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `product_module xs (\x:P. ring_module complex_ring)`;
    `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->P->complex`;
    `wt:(P->complex)->bool`] MGSR_IRREDUCIBLE_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `wt INTER
    IMAGE (\ph:P->complex.
             RESTRICTION xs (\x:P. (sg':complex->complex)(ph x))) wt` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC GROUP_SUBMODULE_INTER THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTER_SUBSET]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (LABEL_TAC "cas")) THENL
   [REMOVE_THEN "mem" MP_TAC THEN ASM_REWRITE_TAC[IN_SING] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x1:P`) THEN
    ASM_REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                    RESTRICTION];
    X_GEN_TAC `ph:P->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(ph:P->complex) IN
      wt INTER
      IMAGE (\ph:P->complex.
               RESTRICTION xs (\x:P. (sg':complex->complex)(ph x))) wt`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INTER; IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `pt:P->complex`
     (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) o CONJUNCT2) THEN
    MP_TAC(ISPECL
     [`sg:complex->complex`; `sg':complex->complex`; `xs:P->bool`;
      `pt:P->complex`] MGSR_TWIST_INV) THEN
    ASM_SIMP_TAC[]]);;

let MGSR_EIGEN_EXPANSION = prove
 (`!N bs ev ps lam f.
        FINITE bs /\
        (!p. p IN ps ==> ~(p = 0)) /\
        (!h p z. h IN bs /\ p IN ps /\ z IN upper_halfplane
                 ==> hecke p 2 h z = ev h p * h z) /\
        (!f. cusp_form 2 (congruence_subgroup_0 N) f
             ==> ?cf. !z. z IN upper_halfplane
                          ==> f z = vsum bs (\h. cf h * h z)) /\
        (!cf. (!z. z IN upper_halfplane
                   ==> vsum bs (\h. cf h * h z) = Cx(&0))
              ==> !h. h IN bs ==> cf h = Cx(&0)) /\
        cusp_form 2 (congruence_subgroup_0 N) f /\
        (!p z. p IN ps /\ z IN upper_halfplane
               ==> hecke p 2 f z = lam p * f z)
        ==> ?bf. !z. z IN upper_halfplane
                     ==> f z =
                         vsum {h | h IN bs /\
                                   !p. p IN ps ==> ev h p = lam p}
                              (\h. bf h * h z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nz")
   (CONJUNCTS_THEN2 (LABEL_TAC "eig") (CONJUNCTS_THEN2 (LABEL_TAC "expd")
     (CONJUNCTS_THEN2 (LABEL_TAC "ind") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "feig"))))))) THEN
  USE_THEN "expd" (MP_TAC o SPEC `f:complex->complex`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `bf:(complex->complex)->complex` THEN
  DISCH_THEN(LABEL_TAC "fx") THEN
  SUBGOAL_THEN
   `!h p. h IN bs /\ p IN ps /\
          ~((bf:(complex->complex)->complex) h = Cx(&0))
          ==> (ev:(complex->complex)->num->complex) h p = lam p`
  (LABEL_TAC "cls") THENL
   [MAP_EVERY X_GEN_TAC [`h1:complex->complex`; `p:num`] THEN STRIP_TAC THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\h:complex->complex.
         bf h * ((ev:(complex->complex)->num->complex) h p - lam p)`) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ALL_TAC;
      DISCH_THEN(MP_TAC o SPEC `h1:complex->complex`) THEN
      ASM_REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_SUB_0]] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
     [USE_THEN "nz" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "feig" (MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    USE_THEN "fx" (MP_TAC o SPEC `z:complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
    MP_TAC(ISPECL
     [`p:num`; `2`; `f:complex->complex`;
      `\z:complex. vsum bs (\h:complex->complex. bf h * h z)`;
      `z:complex`] HECKE_UHP_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`p:num`; `2`; `\h:complex->complex. h`;
      `bf:(complex->complex)->complex`; `bs:(complex->complex)->bool`]
     HECKE_VSUM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(COMPLEX_RING
     `s = a - b ==> a = b ==> s = Cx(&0)`) THEN
    SUBGOAL_THEN `FINITE(bs:(complex->complex)->bool)`
     (fun th -> SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_SUB; th]) THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `h:complex->complex` THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "eig" (MP_TAC o SPECL
     [`h:complex->complex`; `p:num`; `z:complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  USE_THEN "fx" (MP_TAC o SPEC `z:complex`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
  REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  ASM_CASES_TAC `(bf:(complex->complex)->complex) h = Cx(&0)` THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
  UNDISCH_TAC
   `~(!p. p IN ps
          ==> (ev:(complex->complex)->num->complex) h p = lam p)` THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN X_GEN_TAC `p:num` THEN
  DISCH_TAC THEN USE_THEN "cls" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The dilated newforms of the level n q^2 with their systems of             *)
(* eigenvalues at the primes not dividing n q.                               *)
let MGSR_BASIS_PACKAGE = prove
 (`!q n. prime q /\ ~(n = 0)
         ==> ?bs ev ps gn dv lv.
               FINITE bs /\
               (!p. p IN ps ==> prime p /\ ~(p divides n * q)) /\
               (!h. h IN bs
                    ==> lv h * dv h divides n * q EXP 2 /\
                        gn h IN hecke_newforms (&2) (lv h) /\
                        gn h IN
                        cusp_forms (&2) (congruence_subgroup_0 (lv h)) /\
                        (!z. z IN upper_halfplane
                             ==> h z = gn h (Cx(&(dv h)) * z))) /\
               (!h. h IN bs
                ==> cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) h) /\
               (!h p z. h IN bs /\ p IN ps /\ z IN upper_halfplane
                        ==> hecke p 2 h z = ev h p * h z) /\
               (!h p. h IN bs /\ p IN ps ==> cnj(ev h p) = ev h p) /\
               (!h h'. h IN bs /\ h' IN bs /\
                       (!p. p IN ps ==> ev h p = ev h' p)
                       ==> lv h = lv h' /\
                           !z. z IN upper_halfplane ==> gn h z = gn h' z) /\
               (!f. cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) f
                    ==> ?cf. !z. z IN upper_halfplane
                                 ==> f z = vsum bs (\h. cf h * h z)) /\
               (!cf. (!z. z IN upper_halfplane
                          ==> vsum bs (\h. cf h * h z) = Cx(&0))
                     ==> !h. h IN bs ==> cf h = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(n * q EXP 2 = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `n * q EXP 2` MGSR_BASIS_DATA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(complex->complex)->bool`
   (X_CHOOSE_THEN `gn:(complex->complex)->complex->complex`
     (X_CHOOSE_THEN `dv:(complex->complex)->num`
       (X_CHOOSE_THEN `lv:(complex->complex)->num`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dat")
           (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`bs:(complex->complex)->bool`;
    `\(h:complex->complex) (p:num).
        qcoefficient (&1)
          ((gn:(complex->complex)->complex->complex) h) p`;
    `{p | prime p /\ ~(p divides n * q)}`;
    `gn:(complex->complex)->complex->complex`;
    `dv:(complex->complex)->num`; `lv:(complex->complex)->num`] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!p. prime p /\ ~(p divides n * q)
        ==> ~(p = 0) /\ coprime(p,n * q EXP 2) /\
            ~(p divides n * q EXP 2)`
  (LABEL_TAC "pg") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `q:num`; `p:num`] MGSR_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "dat" (MP_TAC o SPEC `h:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    MP_TAC(ISPECL
     [`n * q EXP 2`; `(lv:(complex->complex)->num) h`;
      `(dv:(complex->complex)->num) h`;
      `(gn:(complex->complex)->complex->complex) h`;
      `h:complex->complex`] MGSR_DILATE_FORM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`h:complex->complex`; `p:num`; `z:complex`] THEN
    STRIP_TAC THEN
    USE_THEN "dat" (MP_TAC o SPEC `h:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    USE_THEN "pg" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    MP_TAC(ISPECL
     [`n * q EXP 2`; `(lv:(complex->complex)->num) h`;
      `(dv:(complex->complex)->num) h`;
      `(gn:(complex->complex)->complex->complex) h`;
      `h:complex->complex`] MGSR_DILATE_FORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`h:complex->complex`; `p:num`] THEN STRIP_TAC THEN
    USE_THEN "dat" (MP_TAC o SPEC `h:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    USE_THEN "pg" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
    MATCH_MP_TAC MGSR_NEWFORM_REAL THEN
    MAP_EVERY EXISTS_TAC
     [`n * q EXP 2`; `(lv:(complex->complex)->num) h`] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `(lv:(complex->complex)->num) h * dv h divides n * q EXP 2` THEN
    CONV_TAC NUMBER_RULE;
    MAP_EVERY X_GEN_TAC [`h:complex->complex`; `h':complex->complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "sys"))) THEN
    USE_THEN "dat" (MP_TAC o SPEC `h:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    USE_THEN "dat" (MP_TAC o SPEC `h':complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    MATCH_MP_TAC MGSR_NEWFORM_UNIQUE THEN EXISTS_TAC `n * q EXP 2` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC
       `(lv:(complex->complex)->num) h * dv h divides n * q EXP 2` THEN
      CONV_TAC NUMBER_RULE;
      UNDISCH_TAC
       `(lv:(complex->complex)->num) h' * dv h' divides n * q EXP 2` THEN
      CONV_TAC NUMBER_RULE;
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      USE_THEN "sys" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(p divides n * q EXP 2)` THEN
      REWRITE_TAC[CONTRAPOS_THM; EXP_2] THEN CONV_TAC NUMBER_RULE]]);;

let MGSR_SYS_EQ = prove
 (`!(ps:num->bool) (ea:num->complex) eb ec.
        (!p. p IN ps ==> eb p = ec p)
        ==> ((!p. p IN ps ==> ea p = eb p) <=>
             (!p. p IN ps ==> ea p = ec p))`,
  MESON_TAC[]);;

let MGSR_SYS_TRANS = prove
 (`!(ps:num->bool) (ea:num->complex) eb ec.
        (!p. p IN ps ==> ea p = ec p) /\ (!p. p IN ps ==> eb p = ec p)
        ==> !p. p IN ps ==> ea p = eb p`,
  MESON_TAC[]);;

let MGSR_CLASS_QCOEFF = prove
 (`!N bs cf (pc:(complex->complex)->bool) fa j.
        FINITE bs /\
            (!h. h IN bs ==> cusp_form 2 (congruence_subgroup_0 N) h) /\
        (!z. z IN upper_halfplane
             ==> fa z = vsum {h | h IN bs /\ pc h} (\h. cf h * h z))
        ==> qcoefficient (&1) fa j =
            vsum bs
                (\h. if pc h then cf h * qcoefficient (&1) h j else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (fa:complex->complex) =
    qcoefficient (&1)
     (\z. vsum {h | h IN bs /\ pc h} (\h:complex->complex. cf h * h z))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`2`; `N:num`; `\h:complex->complex. h`;
    `cf:(complex->complex)->complex`;
    `{h:complex->complex | h IN bs /\ pc h}`] QCOEFF_VSUM_GAMMA0) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM; CUSP_FORM_IMP_MODULAR_FORM] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VSUM_RESTRICT_SET; COMPLEX_VEC_0]);;

let MGSR_COMPONENT_SET = prove
 (`!m n (xs:P->bool) a x0 wt bs ev cf fw ps.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        FINITE bs /\
        (!p. p IN ps ==> prime p /\ ~(p divides n * m)) /\
        (!h p z. h IN bs /\ p IN ps /\ z IN upper_halfplane
                 ==> hecke p 2 h z = ev h p * h z) /\
        cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fw /\
        (!z. z IN upper_halfplane
             ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fw z IN wt) /\
        (!z. z IN upper_halfplane ==> fw z = vsum bs (\h. cf h * h z))
        ==> !h1. h1 IN bs
                 ==> ?fa. cusp_form 2 (congruence_subgroup_0 (n * m EXP 2)) fa
                     /\
                          (!z. z IN upper_halfplane
                               ==> mgs_phi m n (&2) (chi_0 n) xs a x0 fa z
                                   IN wt) /\
                          (!z. z IN upper_halfplane
                               ==> fa z =
                                   vsum {h | h IN bs /\
                                             !p. p IN ps
                                                 ==> ev h p = ev h1 p}
                                        (\h. cf h * h z))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP MGSR_COMPONENTS) THEN
  X_GEN_TAC `h1:complex->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `h1:complex->complex`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  EXISTS_TAC
   `\z:complex. vsum bs
      (\h:complex->complex.
         if !p. p IN ps
                ==> (ev:(complex->complex)->num->complex) h p = ev h1 p
         then cf h * h z else Cx(&0))` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[VSUM_RESTRICT_SET; COMPLEX_VEC_0]);;

(* The main step: a field automorphism sg of the complex numbers that fixes  *)
(* the coefficients of the q-expansion of fw carries the simple type wt      *)
(* into itself.                                                              *)
let MGSR_AUT_INVARIANT = prove
 (`!q n wt fw sg sg'.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\ mgs_simple_type q wt /\
        cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) fw /\
        ~(!z. z IN upper_halfplane ==> fw z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) fw z IN wt) /\
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        (!j. sg(qcoefficient (&1) fw j) = qcoefficient (&1) fw j)
        ==> !ph. ph IN wt
                 ==> RESTRICTION (ml_line_pairs q) (\x. sg(ph x)) IN wt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,n) /\ ~(n * q EXP 2 = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ; MULT_EQ_0; EXP_EQ_0] THEN
    ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
  MP_TAC(SPECL
   [`q:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGSR_SIMPLE_TYPE_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cj" o CONJUNCT1) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mgs_simple_type]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wsub")
   (CONJUNCTS_THEN2 (LABEL_TAC "wirr") (K ALL_TAC))) THEN
  USE_THEN "wsub" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  MP_TAC(SPECL [`q:num`; `n:num`] MGSR_BASIS_PACKAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `bs:(complex->complex)->bool`
   (X_CHOOSE_THEN `ev:(complex->complex)->num->complex`
     (X_CHOOSE_THEN `ps:num->bool`
       (X_CHOOSE_THEN `gn:(complex->complex)->complex->complex`
         (X_CHOOSE_THEN `dv:(complex->complex)->num`
           (X_CHOOSE_THEN `lv:(complex->complex)->num`
             (CONJUNCTS_THEN2 ASSUME_TAC
               (CONJUNCTS_THEN2 (LABEL_TAC "psd")
                 (CONJUNCTS_THEN2 (LABEL_TAC "dat")
                   (CONJUNCTS_THEN2 (LABEL_TAC "cusp")
                     (CONJUNCTS_THEN2 (LABEL_TAC "eig")
                       (CONJUNCTS_THEN2 (LABEL_TAC "real")
                         (CONJUNCTS_THEN2 (LABEL_TAC "same")
                           (CONJUNCTS_THEN2 (LABEL_TAC "expd")
                             (LABEL_TAC "ind"))))))))))))))) THEN
  SUBGOAL_THEN `!p. p IN ps ==> ~(p = 0) /\ coprime(p,n * q EXP 2)`
  (LABEL_TAC "pg") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    USE_THEN "psd" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    MP_TAC(SPECL [`n:num`; `q:num`; `p:num`] MGSR_GOOD_PRIME) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p IN ps ==> ~(p = 0)` (LABEL_TAC "pnz") THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    USE_THEN "pg" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  USE_THEN "expd" (MP_TAC o SPEC `fw:complex->complex`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `cf:(complex->complex)->complex`
    (LABEL_TAC "fwx")) THEN
  SUBGOAL_THEN `?h1:complex->complex. h1 IN bs /\ ~(cf h1 = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "allz" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ ~b) <=> a ==> b`]) THEN
    UNDISCH_TAC `~(!z. z IN upper_halfplane ==> fw z = Cx(&0))` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "fwx" (MP_TAC o SPEC `z:complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN
    USE_THEN "allz" (MP_TAC o SPEC `h:complex->complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `bs:(complex->complex)->bool`; `ev:(complex->complex)->num->complex`;
    `cf:(complex->complex)->complex`; `fw:complex->complex`;
    `ps:num->bool`] MGSR_COMPONENT_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "comp") THEN
  USE_THEN "comp" (MP_TAC o SPEC `h1:complex->complex`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fa:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fain")
     (LABEL_TAC "fax")))) THEN
  SUBGOAL_THEN
   `~(!z. z IN upper_halfplane ==> (fa:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_THEN(LABEL_TAC "faz0") THEN
    USE_THEN "ind" (MP_TAC o SPEC
     `\h:complex->complex.
         if !p. p IN ps
                ==> (ev:(complex->complex)->num->complex) h p = ev h1 p
         then (cf:(complex->complex)->complex) h else Cx(&0)`) THEN
    REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      USE_THEN "faz0" (MP_TAC o SPEC `z:complex`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      USE_THEN "fax" (MP_TAC o SPEC `z:complex`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
      REWRITE_TAC[VSUM_RESTRICT_SET; COMPLEX_VEC_0; COND_RAND; COND_RATOR;
                  COMPLEX_MUL_LZERO];
      DISCH_THEN(MP_TAC o SPEC `h1:complex->complex`) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {h | h IN bs /\
                !p. p IN ps
                    ==> (ev:(complex->complex)->num->complex) h p = ev h1 p}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p z. p IN ps /\ z IN upper_halfplane
          ==> hecke p 2 fa z =
              (ev:(complex->complex)->num->complex) h1 p * fa z`
  (LABEL_TAC "faeig") THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "pnz" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC]) THEN
    MP_TAC(ISPECL
     [`p:num`; `2`; `fa:complex->complex`;
      `\z:complex.
          vsum {h | h IN bs /\
                    !p. p IN ps
                        ==> (ev:(complex->complex)->num->complex) h p =
                            ev h1 p}
               (\h:complex->complex. cf h * h z)`;
      `z:complex`] HECKE_UHP_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "fax" (MP_TAC o SPEC `z:complex`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]) THEN
    MATCH_MP_TAC MGSR_CLASS_EIGEN THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
    USE_THEN "eig" (MP_TAC o SPECL
     [`h:complex->complex`; `p:num`; `z:complex`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n * q EXP 2`; `sg:complex->complex`; `sg':complex->complex`;
    `bs:(complex->complex)->bool`; `ev:(complex->complex)->num->complex`;
    `cf:(complex->complex)->complex`; `fw:complex->complex`;
    `ps:num->bool`] MGSR_CONJUGATE_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "cc") THEN
  SUBGOAL_THEN
   `!j. vsum bs
         (\h. if !p. p IN ps
                     ==> (ev:(complex->complex)->num->complex) h p = ev h1 p
              then cf h * qcoefficient (&1) h j else Cx(&0)) =
        qcoefficient (&1) (fa:complex->complex) j`
  (LABEL_TAC "faq") THENL
   [X_GEN_TAC `j:num` THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL
     [`n * q EXP 2`; `bs:(complex->complex)->bool`;
      `cf:(complex->complex)->complex`;
      `\h:complex->complex.
          !p. p IN ps
              ==> (ev:(complex->complex)->num->complex) h p = ev h1 p`;
      `fa:complex->complex`; `j:num`] MGSR_CLASS_QCOEFF) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `modular_form 2 (congruence_subgroup_0 (n * q EXP 2)) fa`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_IMP_MODULAR_FORM THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`2`; `n * q EXP 2`; `fa:complex->complex`]
    QCOEFF_ZERO_GAMMA0) THEN
  ASM_REWRITE_TAC[NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `j0:num`) THEN
  SUBGOAL_THEN
   `?h2:complex->complex.
        h2 IN bs /\
        !p. p IN ps
            ==> (ev:(complex->complex)->num->complex) h2 p =
                sg(ev (h1:complex->complex) p)`
  (X_CHOOSE_THEN `h2:complex->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h2sys"))) THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "none" o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
    USE_THEN "cc" (MP_TAC o SPECL [`h1:complex->complex`; `j0:num`]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `vsum bs
       (\h. if !p. p IN ps
                   ==> (ev:(complex->complex)->num->complex) h p =
                       sg(ev (h1:complex->complex) p)
            then cf h * qcoefficient (&1) h j0 else Cx(&0)) = Cx(&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "none" (MP_TAC o SPEC `h:complex->complex`) THEN
      (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `sg':complex->complex` o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {h | h IN bs /\
                !p. p IN ps
                    ==> (ev:(complex->complex)->num->complex) h p = ev h2 p}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_RESTRICT THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "comp" (MP_TAC o SPEC `h2:complex->complex`) THEN
  (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `fb:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fbin")
     (LABEL_TAC "fbx")))) THEN
  SUBGOAL_THEN
   `~(!z. z IN upper_halfplane ==> (fb:complex->complex) z = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_THEN(LABEL_TAC "fbz0") THEN
    SUBGOAL_THEN `qcoefficient (&1) (fb:complex->complex) j0 = Cx(&0)`
    ASSUME_TAC THENL
     [TRANS_TAC EQ_TRANS `qcoefficient (&1) (\z:complex. Cx(&0)) j0` THEN
      CONJ_TAC THENL
       [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL
         [`n * q EXP 2`; `bs:(complex->complex)->bool`;
          `\h:complex->complex. Cx(&0)`;
          `cf:(complex->complex)->complex`; `j0:num`]
         MGSR_LIST_QCOEFF) THEN
        ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`n * q EXP 2`; `bs:(complex->complex)->bool`;
      `cf:(complex->complex)->complex`;
      `\h:complex->complex.
          !p. p IN ps
              ==> (ev:(complex->complex)->num->complex) h p = ev h2 p`;
      `fb:complex->complex`; `j0:num`] MGSR_CLASS_QCOEFF) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `!h:complex->complex.
          (!p. p IN ps
               ==> (ev:(complex->complex)->num->complex) h p = ev h2 p) <=>
          (!p. p IN ps
               ==> ev h p = sg(ev (h1:complex->complex) p))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL
       [`ps:num->bool`; `(ev:(complex->complex)->num->complex) h`;
        `(ev:(complex->complex)->num->complex) h2`;
        `\p:num. (sg:complex->complex)
                 ((ev:(complex->complex)->num->complex) h1 p)`]
       MGSR_SYS_EQ) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    USE_THEN "cc" (MP_TAC o SPECL [`h1:complex->complex`; `j0:num`]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `sg':complex->complex` o SYM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `{h | h IN bs /\
          !p. p IN ps
              ==> (ev:(complex->complex)->num->complex) h p = ev h2 p}`;
    `gn:(complex->complex)->complex->complex`;
    `dv:(complex->complex)->num`; `lv:(complex->complex)->num`;
    `cf:(complex->complex)->complex`; `fb:complex->complex`]
   MGSR_CLASS_TYPE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
      USE_THEN "dat" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`h:complex->complex`; `h':complex->complex`] THEN
      STRIP_TAC THEN USE_THEN "same" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`ps:num->bool`; `(ev:(complex->complex)->num->complex) h`;
        `(ev:(complex->complex)->num->complex) h'`;
        `(ev:(complex->complex)->num->complex) h2`] MGSR_SYS_TRANS) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(LABEL_TAC "cls2")] THEN
  MP_TAC(ISPECL
   [`n * q EXP 2`; `sg:complex->complex`; `fa:complex->complex`]
   MGSR_PERIOD_CONJUGATE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex`
   (X_CHOOSE_THEN `f2:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "per") (LABEL_TAC "tr")))))) THEN
  SUBGOAL_THEN
   `!p z. p IN ps /\ z IN upper_halfplane
          ==> hecke p 2 f1 z =
              (ev:(complex->complex)->num->complex) h2 p * f1 z /\
              hecke p 2 f2 z = ev h2 p * f2 z`
  (LABEL_TAC "feig") THENL
   [MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN STRIP_TAC THEN
    USE_THEN "pg" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC]) THEN
    USE_THEN "tr" (MP_TAC o SPECL
     [`p:num`; `(ev:(complex->complex)->num->complex) h1 p`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:complex` THEN
      DISCH_TAC THEN USE_THEN "faeig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    USE_THEN "h2sys" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
    USE_THEN "real" (MP_TAC o SPECL [`h2:complex->complex`; `p:num`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    STRIP_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p z. p IN ps /\ z IN upper_halfplane
           ==> hecke p 2 f1 z =
               (ev:(complex->complex)->num->complex) h2 p * f1 z) /\
    (!p z. p IN ps /\ z IN upper_halfplane
           ==> hecke p 2 f2 z =
               (ev:(complex->complex)->num->complex) h2 p * f2 z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "feig" (MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
    (ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n * q EXP 2`; `bs:(complex->complex)->bool`;
    `ev:(complex->complex)->num->complex`; `ps:num->bool`;
    `(ev:(complex->complex)->num->complex) h2`; `f2:complex->complex`]
   MGSR_EIGEN_EXPANSION) THEN
  MP_TAC(ISPECL
   [`n * q EXP 2`; `bs:(complex->complex)->bool`;
    `ev:(complex->complex)->num->complex`; `ps:num->bool`;
    `(ev:(complex->complex)->num->complex) h2`; `f1:complex->complex`]
   MGSR_EIGEN_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(complex->complex)->complex`
    (LABEL_TAC "f1x")) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:(complex->complex)->complex`
    (LABEL_TAC "f2x")) THEN
  SUBGOAL_THEN
   `(!z. z IN upper_halfplane
         ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
               (ml_line_pairs_base q) f1 z IN wt) /\
    (!z. z IN upper_halfplane
         ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
               (ml_line_pairs_base q) f2 z IN wt)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [MP_TAC(ISPECL
       [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
        `mgs_pairs_act q`; `ml_line_pairs_base q`;
        `\w:complex.
            vsum {h | h IN bs /\
                      !p. p IN ps
                          ==> (ev:(complex->complex)->num->complex) h p =
                              ev h2 p}
                 (\h:complex->complex. b1 h * h w)`;
        `f1:complex->complex`; `z:complex`] MGSR_PHI_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
        `mgs_pairs_act q`; `ml_line_pairs_base q`;
        `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
        `{h | h IN bs /\
              !p. p IN ps
                  ==> (ev:(complex->complex)->num->complex) h p = ev h2 p}`;
        `b1:(complex->complex)->complex`; `\h:complex->complex. h`;
        `z:complex`] MGSR_PHI_SUM_IN);
      MP_TAC(ISPECL
       [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
        `mgs_pairs_act q`; `ml_line_pairs_base q`;
        `\w:complex.
            vsum {h | h IN bs /\
                      !p. p IN ps
                          ==> (ev:(complex->complex)->num->complex) h p =
                              ev h2 p}
                 (\h:complex->complex. b2 h * h w)`;
        `f2:complex->complex`; `z:complex`] MGSR_PHI_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`q:num`; `n:num`; `&2:int`; `chi_0 n`; `ml_line_pairs q`;
        `mgs_pairs_act q`; `ml_line_pairs_base q`;
        `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
        `{h | h IN bs /\
              !p. p IN ps
                  ==> (ev:(complex->complex)->num->complex) h p = ev h2 p}`;
        `b2:(complex->complex)->complex`; `\h:complex->complex. h`;
        `z:complex`] MGSR_PHI_SUM_IN)] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
    USE_THEN "cls2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `sg:complex->complex`; `sg':complex->complex`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `fa:complex->complex`; `f1:complex->complex`; `f2:complex->complex`]
   MGSR_CONJUGATE_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "stp") THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `fa:complex->complex`] MGSR_PHI_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`sg:complex->complex`; `sg':complex->complex`; `q:num`;
    `ml_line_pairs q`; `mgs_pairs_act q`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
       (ml_line_pairs_base q) fa z0`;
    `ml_line_pairs_base q`] MGSR_INVARIANT_OF_ELEMENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [USE_THEN "fain" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "stp" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* 10. The character of the simple type. It is fixed by every field          *)
(* automorphism of the complex numbers that fixes the coefficients of fw;    *)
(* it is real; an automorphism moves a square root of -2 to itself or to     *)
(* its negative, which is its complex conjugate. So every automorphism       *)
(* fixes the character values, and they are rational.                        *)
(* ------------------------------------------------------------------------- *)

let MGSR_SQRT_IMAGE = prove
 (`!sg w. ring_homomorphism (complex_ring,complex_ring) sg /\
          w * w = Cx(-- &2)
          ==> sg w = w \/ sg w = --w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP MGSR_HOM)
    MP_TAC) THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `sg:complex->complex` th) THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let MGSR_SQRT_CNJ = prove
 (`!w. w * w = Cx(-- &2) ==> cnj w = --w`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`cnj`; `w:complex`] MGSR_SQRT_IMAGE) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_CNJ] THEN
  MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
  REWRITE_TAC[GSYM REAL_CNJ; REAL] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  UNDISCH_TAC `w * w = Cx(-- &2)` THEN POP_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; CX_INJ] THEN
  MP_TAC(SPEC `Re w` REAL_LE_SQUARE) THEN REAL_ARITH_TAC);;

let MGSR_CHARACTER_FIXED = prove
 (`!q n wt fw sg sg' s.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\ mgs_simple_type q wt /\
        cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) fw /\
        ~(!z. z IN upper_halfplane ==> fw z = Cx(&0)) /\
        (!z. z IN upper_halfplane
             ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q)
                   (mgs_pairs_act q) (ml_line_pairs_base q) fw z IN wt) /\
        ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
        (!j. sg(qcoefficient (&1) fw j) = qcoefficient (&1) fw j) /\
        s IN group_carrier(general_linear_group (integer_mod_ring q))
        ==> sg(group_character complex_ring
                 (general_linear_group (integer_mod_ring q))
                 (subgroup_generated
                   (FST(product_module (ml_line_pairs q)
                         (\pr:(int^2->bool)#(int^2->bool).
                              ring_module complex_ring))) wt,
                  SND(product_module (ml_line_pairs q)
                        (\pr:(int^2->bool)#(int^2->bool).
                             ring_module complex_ring)))
                 (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) s) =
            group_character complex_ring
              (general_linear_group (integer_mod_ring q))
              (subgroup_generated
                (FST(product_module (ml_line_pairs q)
                      (\pr:(int^2->bool)#(int^2->bool).
                           ring_module complex_ring))) wt,
               SND(product_module (ml_line_pairs q)
                     (\pr:(int^2->bool)#(int^2->bool).
                          ring_module complex_ring)))
              (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. (sg:complex->complex)(qcoefficient (&1) fw j) = qcoefficient (&1) fw j`
  (LABEL_TAC "fix") THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `fw:complex->complex`; `sg:complex->complex`; `sg':complex->complex`]
   MGSR_AUT_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `fw:complex->complex`; `sg':complex->complex`; `sg:complex->complex`]
   MGSR_AUT_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ONCE_REWRITE_TAC[RING_ISOMORPHISMS_SYM] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `j:num` THEN
      USE_THEN "fix" (fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM th]) THEN
      FIRST_ASSUM MATCH_ACCEPT_TAC];
    DISCH_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSC_TORUS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [mgs_simple_type]) THEN
  DISCH_THEN(LABEL_TAC "wsub" o CONJUNCT1) THEN
  USE_THEN "wsub" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [group_submodule]) THEN
  MP_TAC(ISPECL [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`]
    MGSR_FUN_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `general_linear_group (integer_mod_ring q):(int^2^2)group`;
    `product_module (ml_line_pairs q)
       (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)`;
    `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q):
     int^2^2->((int^2->bool)#(int^2->bool)->complex)->
     ((int^2->bool)#(int^2->bool)->complex)`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   GROUP_SUBMODULE_IMP_GROUP_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o last o CONJUNCTS o
    GEN_REWRITE_RULE I [group_module]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[group_character] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MGSR_TWIST_TRACE THEN EXISTS_TAC `sg':complex->complex` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `ph:(int^2->bool)#(int^2->bool)->complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC MGSR_TWIST_ACT THEN ASM_REWRITE_TAC[]);;

(* Proposition C: rationality through weight two. A simple type at a prime   *)
(* q that holds the PHI of a nonzero cusp form of weight 2 on                *)
(* Gamma_0(n q^2) with coefficients in the image of Z[sqrt -2] has a         *)
(* character with rational values.                                           *)
let MG_S_PROP_C = prove
 (`!q n wt fw iota.
     prime q /\ ~(n = 0) /\ ~(q divides n) /\ mgs_simple_type q wt /\
     cusp_form 2 (congruence_subgroup_0 (n * q EXP 2)) fw /\
     ~(!z. z IN upper_halfplane ==> fw z = Cx(&0)) /\
     (!z. z IN upper_halfplane
          ==> mgs_phi q n (&2) (chi_0 n) (ml_line_pairs q) (mgs_pairs_act q)
            (ml_line_pairs_base q) fw z IN wt) /\
     ring_homomorphism(zsqrtd_ring(--(&2)),complex_ring) iota /\
     (!j. ?x. qcoefficient (&1) fw j = iota x)
     ==> !s. s IN group_carrier(general_linear_group (integer_mod_ring q))
             ==> ?r. rational r /\
                     group_character complex_ring (general_linear_group
                       (integer_mod_ring q)) (subgroup_generated
                       (FST(product_module (ml_line_pairs q)
                       (\pr:(int^2->bool)#(int^2->bool). ring_module
                       complex_ring))) wt,SND(product_module (ml_line_pairs q)
                       (\pr:(int^2->bool)#(int^2->bool). ring_module
                       complex_ring)))
                       (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) s =
                         Cx r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`q:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`]
   MGSR_SIMPLE_TYPE_REAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `chi = group_character complex_ring
           (general_linear_group (integer_mod_ring q))
           (subgroup_generated
             (FST(product_module (ml_line_pairs q)
                   (\pr:(int^2->bool)#(int^2->bool).
                        ring_module complex_ring))) wt,
            SND(product_module (ml_line_pairs q)
                  (\pr:(int^2->bool)#(int^2->bool).
                       ring_module complex_ring)))
           (mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)) s` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(CONJUNCTS_THEN2 (LABEL_TAC "iadd")
   (CONJUNCTS_THEN2 (LABEL_TAC "imul") (LABEL_TAC "iint")) o
   MATCH_MP LT_IOTA_PAIR_CLAUSES) THEN
  SUBGOAL_THEN
   `(iota:int#int->complex)(&0,&1) * iota(&0,&1) = Cx(-- &2)`
  MP_TAC THENL
   [USE_THEN "imul" (MP_TAC o SPECL
     [`&0:int`; `&1:int`; `&0:int`; `&1:int`]) THEN
    CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    USE_THEN "iint" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[int_neg_th; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. (iota:int#int->complex)(a,b) =
          Cx(real_of_int a) + Cx(real_of_int b) * iota(&0,&1)`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN
    USE_THEN "iadd" (MP_TAC o SPECL
     [`a:int`; `&0:int`; `&0:int`; `b:int`]) THEN
    USE_THEN "imul" (MP_TAC o SPECL
     [`b:int`; `&0:int`; `&0:int`; `&1:int`]) THEN
    REWRITE_TAC[INT_ADD_LID; INT_ADD_RID; INT_MUL_LZERO; INT_MUL_RZERO;
                INT_MUL_RID] THEN
    USE_THEN "iint" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = (iota:int#int->complex)(&0,&1)` THEN
  DISCH_THEN(LABEL_TAC "io") THEN DISCH_THEN(LABEL_TAC "w2") THEN
  USE_THEN "w2" (ASSUME_TAC o MATCH_MP MGSR_SQRT_CNJ) THEN
  SUBGOAL_THEN
   `!sg sg'. ring_isomorphisms (complex_ring,complex_ring) (sg,sg') /\
             sg w = w
             ==> sg(chi:complex) = chi`
  (LABEL_TAC "key") THENL
   [MAP_EVERY X_GEN_TAC [`sg:complex->complex`; `sg':complex->complex`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
    MP_TAC(ISPECL
     [`q:num`; `n:num`; `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
      `fw:complex->complex`; `sg:complex->complex`; `sg':complex->complex`;
      `s:int^2^2`] MGSR_CHARACTER_FIXED) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `x:int#int` SUBST1_TAC o SPEC `j:num`) THEN
    SPEC_TAC(`x:int#int`,`x:int#int`) THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int`; `b:int`] THEN
    USE_THEN "io" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_INT (ASSUME
     `ring_homomorphism (complex_ring,complex_ring)
        (sg:complex->complex)`)) THEN
    REWRITE_TAC[COMPLEX_RING_OF_INT] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `field_extension (rational_field,complex_ring) Cx`
  ASSUME_TAC THENL
   [REWRITE_TAC[field_extension; FIELD_RATIONAL_FIELD; FIELD_COMPLEX_RING;
                ring_monomorphism; ring_homomorphism; RATIONAL_FIELD_CLAUSES;
                COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_UNIV; CX_ADD; CX_MUL;
                CX_NEG; CX_INJ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`; `chi:complex`]
    ALGCLOSED_EXISTS_AUTOMORPHISM_MOVES) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  COMPLEX_RING_CLAUSES; IN_UNIV; NOT_IMP] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`rational_field`; `complex_ring`; `Cx`]
      RING_CHAR_MONOMORPHIC_IMAGE) THEN
    REWRITE_TAC[RING_CHAR_COMPLEX_RING] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [field_extension]);
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[IN_IMAGE; RATIONAL_FIELD_CLAUSES; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:complex->complex` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `s1:complex->complex` ASSUME_TAC o
    REWRITE_RULE[ring_automorphism; ring_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MGSR_ISO_FACTS) THEN
  MP_TAC(SPECL [`s0:complex->complex`; `w:complex`] MGSR_SQRT_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN DISJ_CASES_TAC THENL
   [REMOVE_THEN "key" (MP_TAC o SPECL
     [`s0:complex->complex`; `s1:complex->complex`]) THEN
    ASM_REWRITE_TAC[];
    REMOVE_THEN "key" (MP_TAC o SPECL
     [`cnj o (s0:complex->complex)`; `(s1:complex->complex) o cnj`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC RING_ISOMORPHISMS_COMPOSE THEN
        EXISTS_TAC `complex_ring` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[ring_isomorphisms; RING_HOMOMORPHISM_CNJ; CNJ_CNJ];
        ASM_REWRITE_TAC[o_THM; CNJ_NEG; COMPLEX_NEG_NEG]];
      REWRITE_TAC[o_THM] THEN DISCH_THEN(MP_TAC o AP_TERM `cnj`) THEN
      ASM_REWRITE_TAC[CNJ_CNJ]]]);;

the_interface := mg_s_rational_saved_interface;;
type_invention_error := mg_s_rational_saved_tie;;
