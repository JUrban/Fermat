(* ========================================================================= *)
(* Langlands-Tunnell at 3: the two "lines" (two statements on one            *)
(* adelic realization over the rationals, of weight 1 or -1 and of weight    *)
(* 0), and with them the classical pair of weight one forms from the output  *)
(* of the two cyclic descents (joining of theorems of the tree and of the    *)
(* library).                                                                 *)
(*                                                                           *)
(* Notation of this header: QQ = rational_field, OQ = ring_of_integers QQ,   *)
(* (p) = ideal_generated OQ {&p}, G = group_carrier(general_linear_group     *)
(* (adele_ring QQ)), CC = centre_cut_siegel_set QQ (&1 / &2) (&1) (&1 / &2)  *)
(* (&2), chi3 = \n. Cx(real_of_int(chi_neg_three n)).                        *)
(*                                                                           *)
(* REALW(wt), "one adelic realization of weight wt", stands for the          *)
(* hypotheses of LTDW_AUTOMORPHIC_OF_REALIZATION (FLT/ltdescentweight.ml)    *)
(* as they stand there, for variables m d z u gen n N a b f xi s w D omega:  *)
(*   production_pins QQ CC (m,d,z,u,gen,n);                                  *)
(*   smooth_cusp_realization_at QQ (m,d,z,u,gen,n) (N,a,b) (f,xi,s), so that *)
(*     (N,a,b) is the RAW eigensystem of the realization: f is an            *)
(*     eigenfunction of the Hecke operator at P with eigenvalue a P and of   *)
(*     the scalar det(hecke_generator QQ P) with eigenvalue b P;             *)
(*   N is a nonzero ideal of OQ; f is continuous on GL2 of the adeles;       *)
(*   w is a real place of QQ and f has weight wt there                       *)
(*     (has_arch_character_at0 QQ w (arch_weight_char_real wt) f);           *)
(*   the scalar law: f(g * incl(t I)) = t * f(g) for t > 0, incl =           *)
(*     arch_gl_incl_at QQ w;                                                 *)
(*   the central character xi is omega times the idele norm, omega a         *)
(*     Dirichlet character modulo D, D not 0 (dirichlet_idele_char);         *)
(* together with                                                             *)
(*   arch_smooth_at QQ w f, and the Casimir eigenvalue 1/4:                  *)
(*     arch_casimir_real QQ w f g = Cx(&1 / &4) * f g for all g in G.        *)
(* In both statements these thirteen conjuncts come first, in this order;    *)
(* the first eleven are the antecedent of LTDW_AUTOMORPHIC_OF_REALIZATION.   *)
(*                                                                           *)
(* LT_WEIGHT_ONE_LINE                                                        *)
(*     For one continuous adelic realization over the rationals (production  *)
(*     pins of the centre-cut Siegel set, raw eigensystem (N,a,b), the       *)
(*     scalar law, central character omega times the idele norm with omega   *)
(*     a Dirichlet character modulo D) of weight 1 or -1 at a real place w,  *)
(*     smooth there with Casimir eigenvalue 1/4, and with omega p =          *)
(*     chi_-3(p) at almost all primes p: there are a level M divisible by    *)
(*     3, a function h with cusp_form_char 1 M chi_-3 h that is not          *)
(*     identically zero on the upper half-plane, and a finite set B such     *)
(*     that at the primes p outside B that do not divide M                   *)
(*       qcoefficient (&1) h (p * n) +                                       *)
(*       chi_-3(p) * qcoefficient (&1) h (n DIV p) =                         *)
(*       a (p) * qcoefficient (&1) h n   (second term only if p divides n);  *)
(*     (p) = ideal_generated (ring_of_integers rational_field) {&p}. These   *)
(*     are the hypotheses of W1_ENGINE (FLT/mf_weightone.ml) for the         *)
(*     eigenvalues \p. a (p).                                                *)
(* LT_WEIGHT_ZERO_LINE                                                       *)
(*     For one such realization of weight 0 with omega p = 1 at almost all   *)
(*     primes and norm(a (p)) <= C at almost all primes: Rankin's estimate,  *)
(*     for some C and some finite set s' the sum over the primes p outside   *)
(*     s' of norm(a (p)) pow 2 * &p rpow (--x) exists and is at most         *)
(*     log(&1 / (x - &1)) + C for all 1 < x < 2 (the hypothesis (P4) of      *)
(*     LT_CENTRAL_CHARACTER_OF_RANKIN, FLT/ltcentralchar.ml).                *)
(* LT_CENTRAL_CHARACTER_OF_DESCENT_STAR                                      *)
(*     For L, e as in the pinning theorem and (N,a,b) with the body of       *)
(*     lt_descent_star L e (FLT/ltlines.ml): b(lt_rat_prime L p) =           *)
(*     chi_-3(p) at almost all primes p.                                     *)
(* LT_WEIGHT_ONE_FORM_PAIR_OF_DESCENT_STAR                                   *)
(*     For L, e as in the pinning theorem: lt_descent_star L e ==>           *)
(*     lt_weight_one_form_pair L e (FLT/ltweightoneform.ml).                 *)
(*                                                                           *)
(* The route. FLT/ltclassicalform.ml (theorems LTCF_x) turns the             *)
(* realization f into functions on the upper half-plane, in the notions of   *)
(* the library of modular forms: the classical function Phi =                *)
(* arch_classical_function rational_field w f, Phi(z) = f(incl(iw z)) /      *)
(* sqrt(Im z), is a Maass cusp form of weight wt for congruence_subgroup_1 M *)
(* with the eigenvalue 1/4 and the character omega                           *)
(* (LTCF_PHI_MAASS_CUSP_FORM), and for the weight one F(z) = f(incl(iw z)) / *)
(* Im z is a holomorphic cusp form (LTCF_WEIGHT_ONE_CUSP_FORM; for the       *)
(* weight -1 the reflected function z |-> F(--cnj z),                        *)
(* LTCF_REFLECTED_WEIGHT_ONE_CUSP_FORM); iw z = iwasawa_section_gl z and     *)
(* incl = arch_gl_incl_at rational_field w.                                  *)
(*                                                                           *)
(* Line one. F (the reflected F for weight -1) is in cusp_forms_character    *)
(* (&1) M c for every nonzero common multiple M of the norm of N and of D    *)
(* and every function c that agrees with omega at the numbers coprime to M,  *)
(* is not identically zero, and satisfies the Hecke relations                *)
(*   a (p) * F z = omega p * F(Cx(&p) * z) +                                 *)
(*                 vsum {k | k < p} (\k. F((z + Cx(&k)) / Cx(&p))) / Cx(&p)  *)
(* at the primes p outside a finite set (LTCF_WEIGHT_ONE_CUSP_FORM,          *)
(* LTCF_PHI_HECKE, LTCF_EXCEPTIONAL_PRIMES_FINITE and the theorems           *)
(* LTCF_REFLECTED_x). Put M = 3 * (norm of N) * D and let c0 be chi_-3 at    *)
(* the numbers coprime to M and zero elsewhere, a Dirichlet character modulo *)
(* M (DIRICHLET_CHARACTER_LIFT, FLT/mf_eisspace.ml; LTWF_CHI3_DIRICHLET,     *)
(* FLT/ltweightoneform.ml). omega and chi_-3 agree at almost all primes,     *)
(* hence at all numbers coprime to 3 * D, by Dirichlet's theorem on primes   *)
(* in arithmetic progressions (DIRICHLET, 100/dirichlet.ml;                  *)
(* LTST_DIRICHLET_CHARACTERS_EQ_COPRIME, FLT/ltstar.ml); so F is in          *)
(* cusp_forms_character (&1) M c0, and h = F itself is the form of the line  *)
(* (no passage to a shadow: a square integrable harmonic function of weight  *)
(* one is holomorphic, Modular/maass_holomorphic.ml). By the definition      *)
(* cusp_form_char (FLT/mf_forms.ml) F has cusp_form_char 1 M c0, hence       *)
(* cusp_form_char 1 M chi_-3                                                 *)
(* (LTWF_CUSP_FORM_CHAR_CONG, FLT/ltweightoneform.ml); the right-hand side   *)
(* of the Hecke relation of F at a prime p is heckew c0 p 1 F z              *)
(* (HECKEW_PRIME_WEIGHT_ONE, FLT/cuspheckedescent.ml), and                   *)
(* QCOEFF_HECKEW_EIGEN_REL (same file) gives the relation of the             *)
(* q-coefficients. B is the set of the primes that divide the norm of N or D *)
(* or have (p) in the exceptional set s of the realization (omega p =        *)
(* chi_-3(p) = c0 p at every prime p that does not divide M).                *)
(*                                                                           *)
(* Line zero. Phi is a Maass cusp form with the eigenvalue 1/4 for           *)
(* congruence_subgroup_1 M, M = (norm of N) * D, so it is twice continuously *)
(* differentiable, an eigenfunction of the hyperbolic Laplacian of weight    *)
(* wt, bounded on the upper half-plane (MAASS_CUSP_FORMS_BOUNDED,            *)
(* Modular/maass_forms.ml; LTLP_PHI_BOUNDED below) and without constant term *)
(* (MAASS_CUSP_FORMS_CONSTANT_TERM below); it has the period 1 by the law of *)
(* the character (MAASS_SLASH_CHARACTER_T), is not identically zero, and     *)
(* satisfies the Hecke relations                                             *)
(*   a (p) * Phi z = (omega p * Phi(Cx(&p) * z) +                            *)
(*                    vsum {k | k < p} (\k. Phi((z + Cx(&k)) / Cx(&p)))) /   *)
(*                   Cx(sqrt(&p))                                            *)
(* at the primes outside a finite set (LTCF_PHI_HECKE). RANKIN_ESTIMATE_     *)
(* CUSPIDAL (Modular/hecke_mean_square.ml) then gives the estimate for the   *)
(* eigenvalues \p. a (p) outside the exceptional primes of the realization   *)
(* (LTLP_RANKIN_OF_REALIZATION below). The weight, the hypothesis on omega   *)
(* and the bound for the eigenvalues are not used: the estimate holds for a  *)
(* realization of any weight wt with Casimir eigenvalue 1/4, and             *)
(* norm(omega p) <= &1 for every Dirichlet character.                        *)
(*                                                                           *)
(* The theorems, in the order of the file:                                   *)
(*   LTLP_IDEAL_NORM_NONZERO, MAASS_CUSP_FORMS_CONSTANT_TERM (general        *)
(*       lemmas);                                                            *)
(*   LTLP_QCOEFF_HECKE_OF_POINTWISE (a pointwise Hecke relation of a form of *)
(*       weight one in the sense of modular_form_char gives the relation of  *)
(*       the q-coefficients);                                                *)
(*   LTLP_WEIGHT_ONE_LINE_CLASSICAL (the classical half of line one, for a   *)
(*       function on the upper half-plane), LTLP_WEIGHT_ONE_LINE_PLUS,       *)
(*       LTLP_WEIGHT_ONE_LINE_MINUS (weight 1, weight -1),                   *)
(*       LT_WEIGHT_ONE_LINE;                                                 *)
(*   LTLP_PHI_BOUNDED, LTLP_RANKIN_OF_REALIZATION, LT_WEIGHT_ZERO_LINE;      *)
(*   LT_CENTRAL_CHARACTER_OF_DESCENT_STAR,                                   *)
(*   LT_WEIGHT_ONE_FORM_PAIR_OF_DESCENT_STAR.                                *)
(*                                                                           *)
(* Loading. FLT/ltstar.ml comes first: its needs lines load                  *)
(* FLT/ltweightoneform.ml (LTWF_CHI3_DIRICHLET, LTWF_CUSP_FORM_CHAR_CONG;    *)
(* with it the files of FLT/lthltreduction.ml, among them                    *)
(* FLT/cuspdescent.ml, FLT/cuspheckedescent.ml and FLT/cuspweightone.ml,     *)
(* in the order in which they have been checked; FLT/lthlt.ml loads          *)
(* FLT/ltwiringfam.ml and with it FLT/dstamefam.ml), FLT/ltheckechar.ml,     *)
(* FLT/ltdescentweight.ml, FLT/lte3rep.ml and FLT/ltlines.ml                 *)
(* (lt_descent_star). Then FLT/ltclassicalform.ml, which loads the bridge    *)
(* and the library of modular forms after its other files, as the header of  *)
(* FLT/mf_modular_bridge.ml asks; Modular/hecke_mean_square.ml comes last.   *)
(* Of FLT/ltstar.ml itself LTST_DIRICHLET_CHARACTERS_EQ_COPRIME is used for  *)
(* the lines, and its theorems T1 to T5 for the last two theorems.           *)
(* type_invention_error is switched off before every needs line (some files  *)
(* leave it on, and library files that invent type variables then fail to    *)
(* load) and put back after the last one. The file sets the numeral          *)
(* priorities num, real, complex (complex on top) after its needs lines and  *)
(* restores the interface at the end; the types are annotated wherever the   *)
(* reading of a quoted term could depend on the priorities.                  *)
(* ========================================================================= *)

let ltlinesproof_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ltstar.ml";;
type_invention_error := false;;
needs "FLT/ltclassicalform.ml";;
type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := ltlinesproof_saved_tie;;

let ltlinesproof_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* General lemmas.                                                           *)
(*                                                                           *)
(* Ideal norms: the norm of a nonzero ideal of the ring of integers of a     *)
(* number field is not zero.                                                 *)
(*                                                                           *)
(* Maass cusp forms: the constant term of a Maass cusp form of period 1      *)
(* vanishes (the clause of the definition for the identity matrix and the    *)
(* period 1).                                                                *)
(*                                                                           *)
(* The other general fact that the weight one line needs, that two Dirichlet *)
(* characters which agree at almost all primes agree at every number coprime *)
(* to both moduli (Dirichlet's theorem on primes in arithmetic               *)
(* progressions), is LTST_DIRICHLET_CHARACTERS_EQ_COPRIME of FLT/ltstar.ml   *)
(* and is not proved again here.                                             *)
(* ------------------------------------------------------------------------- *)

let LTLP_IDEAL_NORM_NONZERO = prove
 (`!(k:A ring) j.
        number_field k /\ ring_ideal (ring_of_integers k) j /\
        ~(j = {ring_0 k})
        ==> ~(ideal_norm (ring_of_integers k) j = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
  MATCH_MP_TAC IDEAL_NORM_POS THEN
  MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC[]);;

let MAASS_CUSP_FORMS_CONSTANT_TERM = prove
 (`!k G lam f y.
        f IN maass_cusp_forms k G lam /\
        (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z) /\ &0 < y
        ==> horocycle_coefficient f (&0) y = Cx(&0)`,
  REWRITE_TAC[IN_MAASS_CUSP_FORMS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_matrix_1 integer_ring:int^2^2`; `&1:real`; `y:real`]) THEN
  ASM_REWRITE_TAC[MAASS_SLASH_ID; REAL_LT_01; COMPLEX_MUL_LID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[GSYM MODULAR_GROUP_ID; GROUP_ID]);;

(* ------------------------------------------------------------------------- *)
(* From a pointwise Hecke relation at a prime p to the relation of the       *)
(* q-coefficients, for a form of weight one with character in the sense of   *)
(* modular_form_char: the right-hand side of the pointwise relation is       *)
(* heckew chi p 1 f z (HECKEW_PRIME_WEIGHT_ONE of                            *)
(* FLT/cuspheckedescent.ml), and QCOEFF_HECKEW_EIGEN_REL of the same file    *)
(* gives the coefficients.                                                   *)
(* ------------------------------------------------------------------------- *)

let LTLP_QCOEFF_HECKE_OF_POINTWISE = prove
 (`!N (chi:num->complex) (f:complex->complex) (lam:complex) p.
        ~(N = 0) /\ dirichlet_character N chi /\ prime p /\
        modular_form_char 1 N chi f /\
        (!z. z IN upper_halfplane
             ==> lam * f z =
                 chi p * f(Cx(&p) * z) +
                 vsum {b | b < p} (\b. f((z + Cx(&b)) / Cx(&p))) / Cx(&p))
        ==> !m. qcoefficient (&1) f (p * m) +
                chi p * (if p divides m then qcoefficient (&1) f (m DIV p)
                         else Cx(&0)) =
                lam * qcoefficient (&1) f m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `N:num`; `chi:num->complex`; `f:complex->complex`;
                `lam:complex`; `p:num`] QCOEFF_HECKEW_EIGEN_REL) THEN
  ASM_REWRITE_TAC[LE_REFL; SUB_REFL; complex_pow; COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`chi:num->complex`; `p:num`; `f:complex->complex`;
                  `z:complex`] HECKEW_PRIME_WEIGHT_ONE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIRICHLET_CHARACTER_EQ_1 THEN
      EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN
    SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[complex_div] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> X_GEN_TAC `m:num` THEN MP_TAC(SPEC `m:num` th)) THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* The classical half of the weight one line: a function ff on the upper     *)
(* half-plane with the properties that FLT/ltclassicalform.ml proves for     *)
(* F(z) = f(incl(iw z)) / Im z (and for the reflected function if the weight *)
(* is -1), namely ff is in cusp_forms_character (&1) M c for every nonzero   *)
(* common multiple M of N0 and D and every function c that agrees with omega *)
(* at the numbers coprime to M, ff is not identically zero, and ff satisfies *)
(* the Hecke relations with eigenvalues a0 p and the character omega outside *)
(* a finite set e, gives the conclusion of LT_WEIGHT_ONE_LINE for the        *)
(* eigenvalues a0 with h = ff, if omega p is chi_-3(p) at almost all primes. *)
(* The level is M = 3 * N0 * D and the character is c0, the lift of chi_-3   *)
(* to the modulus M (DIRICHLET_CHARACTER_LIFT, FLT/mf_eisspace.ml, with      *)
(* LTWF_CHI3_DIRICHLET, FLT/ltweightoneform.ml); c0 agrees with omega at     *)
(* the numbers coprime to M by LTST_DIRICHLET_CHARACTERS_EQ_COPRIME          *)
(* (FLT/ltstar.ml; so at every prime that does not divide M, and B = e will  *)
(* do), and cusp_form_char 1 M c0 ff is cusp_form_char 1 M chi_-3 ff by      *)
(* LTWF_CUSP_FORM_CHAR_CONG.                                                 *)
(* ------------------------------------------------------------------------- *)

let LTLP_WEIGHT_ONE_LINE_CLASSICAL = prove
 (`!(a0:num->complex) (omega:num->complex) D N0 (t:num->bool)
    (e:num->bool) (ff:complex->complex).
        ~(D = 0) /\ dirichlet_character D omega /\ ~(N0 = 0) /\
        FINITE t /\
        (!p. prime p /\ ~(p IN t)
             ==> omega p = Cx(real_of_int(chi_neg_three p))) /\
        FINITE e /\
        (!M (c:num->complex).
             ~(M = 0) /\ N0 divides M /\ D divides M /\
             (!j. coprime(j,M) ==> c j = omega j)
             ==> ff IN cusp_forms_character (&1) M c) /\
        ~(!z. z IN upper_halfplane ==> ff z = Cx(&0)) /\
        (!p z. prime p /\ ~(p IN e) /\ z IN upper_halfplane
               ==> a0 p * ff z =
                   omega p * ff(Cx(&p) * z) +
                   vsum {k | k < p} (\k. ff((z + Cx(&k)) / Cx(&p))) /
                   Cx(&p))
        ==> ?M h B.
                ~(M = 0) /\ 3 divides M /\
                cusp_form_char 1 M
                  (\n. Cx(real_of_int(chi_neg_three n))) h /\
                ~(!z. z IN upper_halfplane ==> h z = Cx(&0)) /\ FINITE B /\
                !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                      ==> qcoefficient (&1) h (p * n) +
                          Cx(real_of_int(chi_neg_three p)) *
                          (if p divides n then qcoefficient (&1) h (n DIV p)
                           else Cx(&0)) =
                          a0 p * qcoefficient (&1) h n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MAP_EVERY ASSUME_TAC (fst(chop_list 6 l)) THEN
    LABEL_TAC "cf" (el 6 l) THEN LABEL_TAC "nz" (el 7 l) THEN
    LABEL_TAC "hk" (el 8 l)) THEN
  SUBGOAL_THEN
   `~(3 * N0 * D = 0) /\ 3 divides 3 * N0 * D /\
    N0 divides 3 * N0 * D /\ D divides 3 * N0 * D`
  MP_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; ARITH_EQ] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  ABBREV_TAC `M1 = 3 * N0 * D` THEN STRIP_TAC THEN
  ABBREV_TAC
   `c0 = \j. if coprime(j,M1) then Cx(real_of_int(chi_neg_three j))
             else Cx(&0)` THEN
  SUBGOAL_THEN `dirichlet_character M1 c0` ASSUME_TAC THENL
   [EXPAND_TAC "c0" THEN MATCH_MP_TAC DIRICHLET_CHARACTER_LIFT THEN
    EXISTS_TAC `3` THEN ASM_REWRITE_TAC[LTWF_CHI3_DIRICHLET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. coprime(j,M1) ==> (c0:num->complex) j = omega j`
  (LABEL_TAC "agree") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN EXPAND_TAC "c0" THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`D:num`; `3`; `omega:num->complex`;
                  `\n. Cx(real_of_int(chi_neg_three n))`; `t:num->bool`]
      LTST_DIRICHLET_CHARACTERS_EQ_COPRIME) THEN
    ASM_REWRITE_TAC[LTWF_CHI3_DIRICHLET] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `coprime(j:num,M1)` THEN EXPAND_TAC "M1" THEN
      CONV_TAC NUMBER_RULE;
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form_char 1 M1 c0 ff` ASSUME_TAC THENL
   [REWRITE_TAC[cusp_form_char] THEN
    USE_THEN "cf" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`M1:num`; `ff:complex->complex`; `e:num->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LTWF_CUSP_FORM_CHAR_CONG THEN
    EXISTS_TAC `c0:num->complex` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "c0" THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `coprime(p:num,M1)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`p:num`; `M1:num`] PRIME_COPRIME_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c0:num->complex) p = Cx(real_of_int(chi_neg_three p))`
  (SUBST1_TAC o SYM) THENL
   [EXPAND_TAC "c0" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC LTLP_QCOEFF_HECKE_OF_POINTWISE THEN
  EXISTS_TAC `M1:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_IMP_MODULAR_FORM_CHAR THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(c0:num->complex) p = omega p` SUBST1_TAC THENL
   [USE_THEN "agree" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  USE_THEN "hk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The weight one line. For weight 1 the function is F(z) = f(incl(iw z)) /  *)
(* Im z, for weight -1 the reflected function z |-> f(incl(iw(--cnj z))) /   *)
(* Im z; LTCF_WEIGHT_ONE_CUSP_FORM and LTCF_PHI_HECKE (and their reflected   *)
(* versions) of FLT/ltclassicalform.ml are the hypotheses of                 *)
(* LTLP_WEIGHT_ONE_LINE_CLASSICAL with N0 the norm of the level N of the     *)
(* realization and e the set of LTCF_EXCEPTIONAL_PRIMES_FINITE (the primes   *)
(* that divide the norm of N or D or have (p) in s).                         *)
(* ------------------------------------------------------------------------- *)

let LTLP_WEIGHT_ONE_LINE_PLUS = prove
 (`!m d zs u gen nu (N:real->bool)
    (a:(real->bool)->complex) (b:(real->bool)->complex)
    f xi s (w:real->real) (D:num) (omega:num->complex).
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))
       (m,d,zs,u,gen,nu) /\
     smooth_cusp_realization_at rational_field (m,d,zs,u,gen,nu) (N,a,b)
       (f,xi,s) /\
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     continuous_map (general_linear_topology (adele_ring rational_field)
                       (adele_topology rational_field),euclidean) f /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real (&1))
       f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     arch_smooth_at rational_field w f /\
     (!g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field))
          ==> arch_casimir_real rational_field w f g = Cx(&1 / &4) * f g) /\
     (?t. FINITE t /\
          !p. prime p /\ ~(p IN t)
              ==> omega p = Cx(real_of_int(chi_neg_three p)))
     ==> ?M h B.
           ~(M = 0) /\ 3 divides M /\
           cusp_form_char 1 M (\n. Cx(real_of_int(chi_neg_three n))) h /\
           ~(!z. z IN upper_halfplane ==> h z = Cx(&0)) /\ FINITE B /\
           !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                 ==> qcoefficient (&1) h (p * n) +
                     Cx(real_of_int(chi_neg_three p)) *
                     (if p divides n then qcoefficient (&1) h (n DIV p)
                      else Cx(&0)) =
                     a(ideal_generated (ring_of_integers rational_field)
                         {&p:real}) *
                     qcoefficient (&1) h n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let set = end_itlist CONJ (fst(chop_list 11 l)) in
    let seteig = end_itlist CONJ (fst(chop_list 13 l)) in
    X_CHOOSE_THEN `t:num->bool` STRIP_ASSUME_TAC (el 13 l) THEN
    MP_TAC(MATCH_MP LTCF_WEIGHT_ONE_CUSP_FORM seteig) THEN
    MP_TAC(MATCH_MP LTCF_PHI_HECKE set) THEN
    MP_TAC(MATCH_MP LTCF_EXCEPTIONAL_PRIMES_FINITE set) THEN
    MAP_EVERY ASSUME_TAC [el 2 l; el 3 l; el 8 l; el 9 l]) THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  DISCH_THEN(LABEL_TAC "hk") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "nz")) THEN
  SUBGOAL_THEN
   `~(ideal_norm (ring_of_integers rational_field) (N:real->bool) = 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LTLP_IDEAL_NORM_NONZERO THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  USE_THEN "fin" (fun th ->
    ABBREV_TAC(mk_eq(`e:num->bool`,rand(concl th)))) THEN
  USE_THEN "cf" (fun cf ->
    MP_TAC(ISPECL
     [`\p:num. (a:(real->bool)->complex)
                (ideal_generated (ring_of_integers rational_field) {&p})`;
      `omega:num->complex`; `D:num`;
      `ideal_norm (ring_of_integers rational_field) (N:real->bool)`;
      `t:num->bool`; `e:num->bool`;
      lhand(snd(dest_imp(snd(strip_forall(concl cf)))))]
     LTLP_WEIGHT_ONE_LINE_CLASSICAL)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN
  EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    USE_THEN "hk" (MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
    MP_TAC th) THEN
  CONV_TAC TAUT);;

let LTLP_WEIGHT_ONE_LINE_MINUS = prove
 (`!m d zs u gen nu (N:real->bool)
    (a:(real->bool)->complex) (b:(real->bool)->complex)
    f xi s (w:real->real) (D:num) (omega:num->complex).
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))
       (m,d,zs,u,gen,nu) /\
     smooth_cusp_realization_at rational_field (m,d,zs,u,gen,nu) (N,a,b)
       (f,xi,s) /\
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     continuous_map (general_linear_topology (adele_ring rational_field)
                       (adele_topology rational_field),euclidean) f /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real (-- &1))
       f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     arch_smooth_at rational_field w f /\
     (!g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field))
          ==> arch_casimir_real rational_field w f g = Cx(&1 / &4) * f g) /\
     (?t. FINITE t /\
          !p. prime p /\ ~(p IN t)
              ==> omega p = Cx(real_of_int(chi_neg_three p)))
     ==> ?M h B.
           ~(M = 0) /\ 3 divides M /\
           cusp_form_char 1 M (\n. Cx(real_of_int(chi_neg_three n))) h /\
           ~(!z. z IN upper_halfplane ==> h z = Cx(&0)) /\ FINITE B /\
           !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                 ==> qcoefficient (&1) h (p * n) +
                     Cx(real_of_int(chi_neg_three p)) *
                     (if p divides n then qcoefficient (&1) h (n DIV p)
                      else Cx(&0)) =
                     a(ideal_generated (ring_of_integers rational_field)
                         {&p:real}) *
                     qcoefficient (&1) h n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let set = end_itlist CONJ (fst(chop_list 11 l)) in
    let seteig = end_itlist CONJ (fst(chop_list 13 l)) in
    X_CHOOSE_THEN `t:num->bool` STRIP_ASSUME_TAC (el 13 l) THEN
    MP_TAC(MATCH_MP LTCF_REFLECTED_WEIGHT_ONE_CUSP_FORM seteig) THEN
    MP_TAC(MATCH_MP LTCF_REFLECTED_PHI_HECKE set) THEN
    MP_TAC(MATCH_MP LTCF_EXCEPTIONAL_PRIMES_FINITE set) THEN
    MAP_EVERY ASSUME_TAC [el 2 l; el 3 l; el 8 l; el 9 l]) THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  DISCH_THEN(LABEL_TAC "hk") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "nz")) THEN
  SUBGOAL_THEN
   `~(ideal_norm (ring_of_integers rational_field) (N:real->bool) = 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LTLP_IDEAL_NORM_NONZERO THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  USE_THEN "fin" (fun th ->
    ABBREV_TAC(mk_eq(`e:num->bool`,rand(concl th)))) THEN
  USE_THEN "cf" (fun cf ->
    MP_TAC(ISPECL
     [`\p:num. (a:(real->bool)->complex)
                (ideal_generated (ring_of_integers rational_field) {&p})`;
      `omega:num->complex`; `D:num`;
      `ideal_norm (ring_of_integers rational_field) (N:real->bool)`;
      `t:num->bool`; `e:num->bool`;
      lhand(snd(dest_imp(snd(strip_forall(concl cf)))))]
     LTLP_WEIGHT_ONE_LINE_CLASSICAL)) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN
  EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(fun th ->
    USE_THEN "hk" (MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
    MP_TAC th) THEN
  CONV_TAC TAUT);;

let LT_WEIGHT_ONE_LINE = prove
 (`!m d z u gen n (N:real->bool) (a:(real->bool)->complex)
    (b:(real->bool)->complex) f xi (s:(real->bool)->bool)
    (w:real->real) (wt:int) (D:num) (omega:num->complex).
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
          (&2))
       (m,d,z,u,gen,n) /\
     smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
       (f,xi,s) /\
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     continuous_map
       (general_linear_topology (adele_ring rational_field)
          (adele_topology rational_field),euclidean) f /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt)
       f /\
     (!(t:real) g.
        &0 < t /\
        g IN group_carrier
              (general_linear_group(adele_ring rational_field))
        ==> f(ring_matrix_mul (adele_ring rational_field) g
                (arch_gl_incl_at rational_field w
                   (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
            Cx t * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     arch_smooth_at rational_field w f /\
     (!g. g IN group_carrier
                (general_linear_group(adele_ring rational_field))
          ==> arch_casimir_real rational_field w f g =
              Cx(&1 / &4) * f g) /\
     (wt = &1 \/ wt = -- &1) /\
     (?t. FINITE t /\
          !p. prime p /\ ~(p IN t)
              ==> omega p = Cx(real_of_int(chi_neg_three p)))
     ==> ?M h B.
           ~(M = 0) /\ 3 divides M /\
           cusp_form_char 1 M
             (\n. Cx(real_of_int(chi_neg_three n))) h /\
           ~(!z. z IN upper_halfplane ==> h z = Cx(&0)) /\ FINITE B /\
           !p n. prime p /\ ~(p IN B) /\ ~(p divides M)
                 ==> qcoefficient (&1) h (p * n) +
                     Cx(real_of_int(chi_neg_three p)) *
                     (if p divides n then qcoefficient (&1) h (n DIV p)
                      else Cx(&0)) =
                     a(ideal_generated (ring_of_integers rational_field)
                         {&p:real}) *
                     qcoefficient (&1) h n`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let inst e =
      end_itlist CONJ (map (SUBS [e]) (fst(chop_list 13 l)) @ [el 14 l]) in
    DISJ_CASES_THEN2
     (fun e -> MATCH_ACCEPT_TAC(MATCH_MP LTLP_WEIGHT_ONE_LINE_PLUS (inst e)))
     (fun e -> MATCH_ACCEPT_TAC(MATCH_MP LTLP_WEIGHT_ONE_LINE_MINUS (inst e)))
     (el 13 l)));;

(* ------------------------------------------------------------------------- *)
(* The weight zero line. Phi = arch_classical_function rational_field w f is *)
(* a Maass cusp form of weight wt for congruence_subgroup_1 M, M the norm of *)
(* the level times D, with the eigenvalue 1/4 (LTCF_PHI_MAASS_CUSP_FORM), so *)
(* it is bounded on the upper half-plane (MAASS_CUSP_FORMS_BOUNDED) and its  *)
(* constant term vanishes; it has the period 1 by the law of the character   *)
(* (MAASS_SLASH_CHARACTER_T). Then RANKIN_ESTIMATE_CUSPIDAL                  *)
(* (Modular/hecke_mean_square.ml) for Phi, the eigenvalues \p. a (p) and the *)
(* character omega, outside the exceptional primes of the realization;       *)
(* norm(omega p) <= &1 holds for every Dirichlet character. No bound on the  *)
(* eigenvalues is used, and the weight is arbitrary.                         *)
(* ------------------------------------------------------------------------- *)

let LTLP_PHI_BOUNDED = prove
 (`!m d zs u gen nu (N:real->bool)
    (a:(real->bool)->complex) (b:(real->bool)->complex)
    f xi s (w:real->real) (wt:int) (D:num) (omega:num->complex).
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))
       (m,d,zs,u,gen,nu) /\
     smooth_cusp_realization_at rational_field (m,d,zs,u,gen,nu) (N,a,b)
       (f,xi,s) /\
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     continuous_map (general_linear_topology (adele_ring rational_field)
                       (adele_topology rational_field),euclidean) f /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt)
       f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     arch_smooth_at rational_field w f /\
     (!g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field))
          ==> arch_casimir_real rational_field w f g = Cx(&1 / &4) * f g)
     ==> ?B. !z. z IN upper_halfplane
                 ==> norm(arch_classical_function rational_field w f z)
                     <= B`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MP_TAC(CONJUNCT1(MATCH_MP LTCF_PHI_MAASS_CUSP_FORM th)) THEN
    MAP_EVERY ASSUME_TAC [el 2 l; el 3 l; el 8 l]) THEN
  SUBGOAL_THEN
   `~(ideal_norm (ring_of_integers rational_field) (N:real->bool) * D = 0)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    MATCH_MP_TAC LTLP_IDEAL_NORM_NONZERO THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`ideal_norm (ring_of_integers rational_field) (N:real->bool)`; `D:num`]
   (NUMBER_RULE `!(n:num) (d:num). n divides n * d /\ d divides n * d`)) THEN
  ABBREV_TAC
   `M = ideal_norm (ring_of_integers rational_field) (N:real->bool) * D` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `M:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MATCH_MP_TAC MAASS_CUSP_FORMS_BOUNDED THEN
  MAP_EVERY EXISTS_TAC
   [`wt:int`; `congruence_subgroup_1 M`; `Cx(&1 / &4)`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1; ETA_AX]);;

let LTLP_RANKIN_OF_REALIZATION = prove
 (`!m d zs u gen nu (N:real->bool)
    (a:(real->bool)->complex) (b:(real->bool)->complex)
    f xi s (w:real->real) (wt:int) (D:num) (omega:num->complex).
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2) (&2))
       (m,d,zs,u,gen,nu) /\
     smooth_cusp_realization_at rational_field (m,d,zs,u,gen,nu) (N,a,b)
       (f,xi,s) /\
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     continuous_map (general_linear_topology (adele_ring rational_field)
                       (adele_topology rational_field),euclidean) f /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w (arch_weight_char_real wt)
       f /\
     (!t g. &0 < t /\
            g IN group_carrier(general_linear_group
                                (adele_ring rational_field))
            ==> f(ring_matrix_mul (adele_ring rational_field) g
                   (arch_gl_incl_at rational_field w
                     (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                Cx t * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     arch_smooth_at rational_field w f /\
     (!g. g IN group_carrier(general_linear_group
                              (adele_ring rational_field))
          ==> arch_casimir_real rational_field w f g = Cx(&1 / &4) * f g)
     ==> ?(C:real) s'.
           FINITE s' /\
           !x:real.
              &1 < x /\ x < &2
              ==> real_summable {p | prime p /\ ~(p IN s')}
                    (\p. norm(a(ideal_generated
                                 (ring_of_integers rational_field)
                                 {&p:real})) pow 2 *
                         &p rpow (--x)) /\
                  real_infsum {p | prime p /\ ~(p IN s')}
                    (\p. norm(a(ideal_generated
                                 (ring_of_integers rational_field)
                                 {&p:real})) pow 2 *
                         &p rpow (--x))
                  <= log(&1 / (x - &1)) + C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let set = end_itlist CONJ (fst(chop_list 11 l)) in
    MP_TAC(MATCH_MP LTLP_PHI_BOUNDED th) THEN
    MP_TAC(MATCH_MP LTCF_PHI_MAASS_CUSP_FORM th) THEN
    MP_TAC(MATCH_MP LTCF_EXCEPTIONAL_PRIMES_FINITE set) THEN
    MP_TAC(MATCH_MP LTCF_PHI_HECKE set) THEN
    MAP_EVERY ASSUME_TAC [el 2 l; el 3 l; el 8 l; el 9 l]) THEN
  DISCH_THEN(LABEL_TAC "hk") THEN
  DISCH_THEN(LABEL_TAC "fin") THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "maass") (LABEL_TAC "nz")) THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:real` (LABEL_TAC "bd")) THEN
  SUBGOAL_THEN
   `~(ideal_norm (ring_of_integers rational_field) (N:real->bool) * D = 0)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    MATCH_MP_TAC LTLP_IDEAL_NORM_NONZERO THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`ideal_norm (ring_of_integers rational_field) (N:real->bool)`; `D:num`]
   (NUMBER_RULE `!(n:num) (d:num). n divides n * d /\ d divides n * d`)) THEN
  ABBREV_TAC
   `M = ideal_norm (ring_of_integers rational_field) (N:real->bool) * D` THEN
  STRIP_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "maass" (MP_TAC o SPEC `M:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cusp") (LABEL_TAC "law")) THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> arch_classical_function rational_field w f (z + Cx(&1)) =
            arch_classical_function rational_field w f z`
  (LABEL_TAC "per") THENL
   [MATCH_MP_TAC MAASS_SLASH_CHARACTER_T THEN
    MAP_EVERY EXISTS_TAC
     [`wt:int`; `M:num`; `D:num`; `omega:num->complex`] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  USE_THEN "fin" (fun th ->
    ABBREV_TAC(mk_eq(`e:num->bool`,rand(concl th)))) THEN
  MP_TAC(ISPECL
   [`real_of_int wt`; `Cx(&1 / &4)`;
    `arch_classical_function rational_field w f`; `B0:real`;
    `e:num->bool`;
    `\p:num. (a:(real->bool)->complex)
              (ideal_generated (ring_of_integers rational_field) {&p})`;
    `omega:num->complex`]
   RANKIN_ESTIMATE_CUSPIDAL) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "cusp" (MP_TAC o GEN_REWRITE_RULE I [IN_MAASS_CUSP_FORMS]) THEN
    DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [IN_MAASS_FORMS] o CONJUNCT1) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC MAASS_CUSP_FORMS_CONSTANT_TERM THEN
      MAP_EVERY EXISTS_TAC
       [`wt:int`; `congruence_subgroup_1 M`; `Cx(&1 / &4)`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`D:num`; `omega:num->complex`; `p:num`]
        DIRICHLET_CHARACTER_NORM) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC;
      MAP_EVERY X_GEN_TAC [`p:num`; `z:complex`] THEN
      EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(fun th ->
        USE_THEN "hk" (MP_TAC o SPECL [`p:num`; `z:complex`]) THEN
        MP_TAC th) THEN
      CONV_TAC TAUT];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`C1:real`; `e:num->bool`] THEN
  ASM_REWRITE_TAC[]);;

let LT_WEIGHT_ZERO_LINE = prove
 (`!m d z u gen n (N:real->bool) (a:(real->bool)->complex)
    (b:(real->bool)->complex) f xi (s:(real->bool)->bool)
    (w:real->real) (D:num) (omega:num->complex).
     production_pins rational_field
       (centre_cut_siegel_set rational_field (&1 / &2) (&1) (&1 / &2)
          (&2))
       (m,d,z,u,gen,n) /\
     smooth_cusp_realization_at rational_field (m,d,z,u,gen,n) (N,a,b)
       (f,xi,s) /\
     ring_ideal (ring_of_integers rational_field) N /\
     ~(N = {ring_0 rational_field}) /\
     continuous_map
       (general_linear_topology (adele_ring rational_field)
          (adele_topology rational_field),euclidean) f /\
     w IN real_infinite_places rational_field /\
     has_arch_character_at0 rational_field w
       (arch_weight_char_real (&0:int)) f /\
     (!(t:real) g.
        &0 < t /\
        g IN group_carrier
              (general_linear_group(adele_ring rational_field))
        ==> f(ring_matrix_mul (adele_ring rational_field) g
                (arch_gl_incl_at rational_field w
                   (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
            Cx t * f g) /\
     ~(D = 0) /\ dirichlet_character D omega /\
     (!x. ring_unit (adele_ring rational_field) x
          ==> xi x = dirichlet_idele_char D omega x *
                     Cx(idele_norm rational_field x)) /\
     arch_smooth_at rational_field w f /\
     (!g. g IN group_carrier
                (general_linear_group(adele_ring rational_field))
          ==> arch_casimir_real rational_field w f g =
              Cx(&1 / &4) * f g) /\
     (?t. FINITE t /\ !p. prime p /\ ~(p IN t) ==> omega p = Cx(&1)) /\
     (?(C:real) t.
        FINITE t /\
        !p. prime p /\ ~(p IN t)
            ==> norm(a(ideal_generated (ring_of_integers rational_field)
                         {&p:real})) <= C)
     ==> ?(C:real) s'.
           FINITE s' /\
           !x:real.
              &1 < x /\ x < &2
              ==> real_summable {p | prime p /\ ~(p IN s')}
                    (\p. norm(a(ideal_generated
                                 (ring_of_integers rational_field)
                                 {&p:real})) pow 2 *
                         &p rpow (--x)) /\
                  real_infsum {p | prime p /\ ~(p IN s')}
                    (\p. norm(a(ideal_generated
                                 (ring_of_integers rational_field)
                                 {&p:real})) pow 2 *
                         &p rpow (--x))
                  <= log(&1 / (x - &1)) + C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    MATCH_ACCEPT_TAC(MATCH_MP LTLP_RANKIN_OF_REALIZATION
     (end_itlist CONJ (fst(chop_list 13 l))))));;

(* ========================================================================= *)
(* From the output of the two cyclic descents to the classical pair of       *)
(* weight one forms: the steps T6 and T7 behind the steps T1 to T5 of        *)
(* FLT/ltstar.ml, with the two lines as theorems. The numeral priorities     *)
(* are those of FLT/ltstar.ml.                                               *)
(* ========================================================================= *)

prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* T6. The central character from the weight zero line: for L, e as in the   *)
(* pinning theorem and (N,a,b) with the body of lt_descent_star,             *)
(* b(lt_rat_prime L p) = chi_-3(p) at almost all primes p. By                *)
(* LT_CENTRAL_CHARACTER_OF_CONDITIONAL_RANKIN (FLT/ltweightoneform.ml) it    *)
(* is enough to give (P3) and, if b = 1 at almost all primes, the Rankin     *)
(* estimate for a. The member c = 1 of the star gives one realization with   *)
(* REALW(wt) (LTST_STAR_MEMBER_REALW), whose character omega is b at almost  *)
(* all primes: this is (P3). If b = 1 at almost all primes, then omega = 1   *)
(* at almost all primes, so wt = 0 (T4), the eigenvalues are bounded (T5),   *)
(* the weight zero line gives the estimate for the eigenvalues a1 (p) of the *)
(* realization, and these are a(lt_rat_prime L p) at almost all primes       *)
(* (LTST_RANKIN_TRANSFER).                                                   *)
(* ------------------------------------------------------------------------- *)

let LT_CENTRAL_CHARACTER_OF_DESCENT_STAR = prove
 (`!(L:A ring) (e:(A->A)->int^2^2) (N:A->bool) a b.
        let Q0 = subfield_generated L {} in
        let K6 = subfield_generated L (fixed_field L (lt_quat_h L e)) in
        let Qr = subfield_generated real_ring {} in
        number_field L /\ galois_extension(Q0,L) I /\
        group_isomorphism
          (galois_group(Q0,L) I,general_linear_group(integer_mod_ring 3)) e /\
        lt_det_dictionary_row L e /\
        hecke_eigensystem Q0 complex_ring (N,a,b) /\
        agrees_away_from_finite K6
          (formal_base_change (Q0,K6) I complex_ring (N,a,b))
          (eigensystem_map lt_iota
             (lt_lift_trace_seed L e (lt_quat_h L e))) /\
        (!c. c = (\p:num. Cx(&1)) \/
             c = (\p. Cx(real_of_int(chi_neg_three p)))
             ==> ?Nr ar br s0 (wt:int).
                   hecke_eigensystem Qr complex_ring (Nr,ar,br) /\
                   FINITE s0 /\
                   (!p. prime p /\ ~(p IN s0)
                        ==> ar(lt_rat_prime real_ring p) =
                            c p * a(lt_rat_prime L p) /\
                            br(lt_rat_prime real_ring p) =
                            b(lt_rat_prime L p)) /\
                   (wt = &0 \/ wt = &1 \/ wt = -- &1) /\
                   arch_occurs_in_class_of Qr (general_siegel_domain Qr)
                     (Nr,ar,br)
                     (\f. !w. w IN real_infinite_places Qr
                              ==> has_arch_character_at0 Qr w
                                    (arch_weight_char_real wt) f /\
                                  arch_smooth_at Qr w f /\
                                  !g. g IN group_carrier
                                            (general_linear_group
                                              (adele_ring Qr))
                                      ==> arch_casimir_real Qr w f g =
                                          Cx(&1 / &4) * f g))
        ==> ?s. FINITE s /\
                !p. prime p /\ ~(p IN s)
                    ==> b(lt_rat_prime L p) =
                        Cx(real_of_int(chi_neg_three p))`,
  LABEL_TAC "line0" LT_WEIGHT_ZERO_LINE THEN
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (MP_TAC o SPEC `\p:num. Cx(&1)`))))))) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Nr:real->bool`
   (X_CHOOSE_THEN `ar:(real->bool)->complex`
     (X_CHOOSE_THEN `br:(real->bool)->complex`
       (X_CHOOSE_THEN `s0:num->bool` (X_CHOOSE_THEN `wt:int`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "ag") (CONJUNCTS_THEN2
             (LABEL_TAC "wtc") (LABEL_TAC "occ")))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(REWRITE_RULE[] (ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`; `\p:num. Cx(&1)`; `Nr:real->bool`;
    `ar:(real->bool)->complex`; `br:(real->bool)->complex`;
    `s0:num->bool`; `wt:int`] LTST_STAR_MEMBER_REALW)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "realw")
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t1:num->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a1")))
     (X_CHOOSE_THEN `t2:num->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "om")))))) THEN
  MATCH_MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
    LT_CENTRAL_CHARACTER_OF_CONDITIONAL_RANKIN) THEN
  MAP_EVERY EXISTS_TAC
   [`e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`D:num`; `omega:num->complex`; `t2:num->bool`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN USE_THEN "om" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "one"))) THEN
  SUBGOAL_THEN
   `?t. FINITE t /\
        !p. prime p /\ ~(p IN t) ==> (omega:num->complex) p = Cx(&1)`
  (LABEL_TAC "om1") THENL
   [EXISTS_TAC `t2 UNION s2:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "om" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    USE_THEN "one" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `wt:int = &0` SUBST_ALL_TAC THENL
   [USE_THEN "wtc" (MP_TAC o CONJUNCT1 o MATCH_MP LTST_WEIGHT_CASES) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "realw" (fun th ->
      MP_TAC(CONJUNCT1(MATCH_MP LTST_WEIGHT_PARITY
        (end_itlist CONJ (fst(chop_list 11 (CONJUNCTS th))))))) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "om1" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`] LTST_EIGENVALUE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `t5:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))) THEN
  SUBGOAL_THEN
   `?(C:real) t.
        FINITE t /\
        !p. prime p /\ ~(p IN t)
            ==> norm((a1:(real->bool)->complex)
                       (ideal_generated (ring_of_integers rational_field)
                          {&p})) <= C`
  (LABEL_TAC "bd1") THENL
   [MAP_EVERY EXISTS_TAC [`C0:real`; `t1 UNION t5:num->bool`] THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "a1" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[COMPLEX_MUL_LID] THEN USE_THEN "bd" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "line0" (fun line -> USE_THEN "realw" (fun rw ->
    USE_THEN "om1" (fun om1 -> USE_THEN "bd1" (fun bd1 ->
      MP_TAC(MATCH_MP line
        (end_itlist CONJ (CONJUNCTS rw @ [om1; bd1]))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `s3:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rk")))) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `t1 UNION s3:num->bool`] THEN
  ASM_REWRITE_TAC[FINITE_UNION] THEN
  MP_TAC(ISPECL
   [`\p:num. norm((a:(A->bool)->complex)(lt_rat_prime L p)) pow 2`;
    `\p:num. norm((a1:(real->bool)->complex)
                    (ideal_generated (ring_of_integers rational_field)
                       {&p})) pow 2`;
    `t1:num->bool`; `s3:num->bool`; `C:real`] LTST_RANKIN_TRANSFER) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REAL_LE_POW_2] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "a1" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[COMPLEX_MUL_LID];
    USE_THEN "rk" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* T7. The classical pair from the two lines: for L, e as in the pinning     *)
(* theorem, lt_descent_star L e implies lt_weight_one_form_pair L e          *)
(* (FLT/ltweightoneform.ml). The central character is chi_-3 by T6; for      *)
(* each member c the realization of LTST_STAR_MEMBER_REALW has omega = b =   *)
(* chi_-3 at almost all primes, so its weight is 1 or -1 (T4), and the       *)
(* weight one line gives a classical form for the eigenvalues a1 (p), which  *)
(* are c p * a(lt_rat_prime L p) outside a finite set that is added to B.    *)
(* ------------------------------------------------------------------------- *)

let LT_WEIGHT_ONE_FORM_PAIR_OF_DESCENT_STAR = prove
 (`!(L:A ring) (e:(A->A)->int^2^2).
          number_field L /\
          galois_extension(subfield_generated L {},L) I /\
          group_isomorphism
            (galois_group(subfield_generated L {},L) I,
             general_linear_group(integer_mod_ring 3)) e /\
          lt_det_dictionary_row L e /\
          lt_descent_star L e
          ==> lt_weight_one_form_pair L e`,
  LABEL_TAC "line1" LT_WEIGHT_ONE_LINE THEN
  REPEAT GEN_TAC THEN
  PURE_REWRITE_TAC[lt_descent_star; lt_weight_one_form_pair] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `N:A->bool` (X_CHOOSE_THEN `a:(A->bool)->complex`
       (X_CHOOSE_THEN `b:(A->bool)->complex`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (LABEL_TAC "mem")))))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`N:A->bool`; `a:(A->bool)->complex`; `b:(A->bool)->complex`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`]
   LT_CENTRAL_CHARACTER_OF_DESCENT_STAR)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "chi"))) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `s:num->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
  REMOVE_THEN "mem" (MP_TAC o SPEC `c:num->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Nr:real->bool`
   (X_CHOOSE_THEN `ar:(real->bool)->complex`
     (X_CHOOSE_THEN `br:(real->bool)->complex`
       (X_CHOOSE_THEN `s0:num->bool` (X_CHOOSE_THEN `wt:int`
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
           (CONJUNCTS_THEN2 (LABEL_TAC "ag") (CONJUNCTS_THEN2
             (LABEL_TAC "wtc") (LABEL_TAC "occ")))))))))) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL
   [`L:A ring`; `e:(A->A)->int^2^2`; `N:A->bool`; `a:(A->bool)->complex`;
    `b:(A->bool)->complex`; `c:num->complex`; `Nr:real->bool`;
    `ar:(real->bool)->complex`; `br:(real->bool)->complex`;
    `s0:num->bool`; `wt:int`] LTST_STAR_MEMBER_REALW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 (LABEL_TAC "realw")
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `t1:num->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "a1")))
     (X_CHOOSE_THEN `t2:num->bool`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "om")))))) THEN
  SUBGOAL_THEN
   `?t. FINITE t /\
        !p. prime p /\ ~(p IN t)
            ==> (omega:num->complex) p = Cx(real_of_int(chi_neg_three p))`
  (LABEL_TAC "om3") THENL
   [EXISTS_TAC `t2 UNION s:num->bool` THEN
    ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    USE_THEN "om" (MP_TAC o SPEC `p:num`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC]) THEN
    USE_THEN "chi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `wt:int = &1 \/ wt = -- &1` (LABEL_TAC "wt1") THENL
   [USE_THEN "wtc" (MP_TAC o CONJUNCT2 o MATCH_MP LTST_WEIGHT_CASES) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "realw" (fun th ->
      MP_TAC(CONJUNCT2(MATCH_MP LTST_WEIGHT_PARITY
        (end_itlist CONJ (fst(chop_list 11 (CONJUNCTS th))))))) THEN
    DISCH_THEN MATCH_MP_TAC THEN USE_THEN "om3" ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "line1" (fun line -> USE_THEN "realw" (fun rw ->
    USE_THEN "wt1" (fun wt1 -> USE_THEN "om3" (fun om3 ->
      MP_TAC(MATCH_MP line
        (end_itlist CONJ (CONJUNCTS rw @ [wt1; om3]))))))) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:complex->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `B:num->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B UNION t1:num->bool` THEN
  ASM_REWRITE_TAC[FINITE_UNION; IN_UNION; DE_MORGAN_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN
  USE_THEN "a1" (MP_TAC o SPEC `p:num`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

the_interface := ltlinesproof_saved_interface;;
