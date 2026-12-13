(* ========================================================================= *)
(* The classical function of a cusp form on GL2 of the adeles of the         *)
(* rationals is a Maass cusp form: for a realization of an eigensystem at    *)
(* the real place with the weight wt and the Casimir eigenvalue 1/4, the     *)
(* function Phi(z) = Im(z)^(-1/2) f(incl(iw z)) on the upper half-plane is   *)
(* in maass_cusp_forms wt (congruence_subgroup_1 M) (Cx(&1 / &4)), with the  *)
(* law of a Dirichlet character on congruence_subgroup_0 M and with the      *)
(* Hecke relations; for the weight one, F(z) = f(incl(iw z)) / Im z is a     *)
(* holomorphic cusp form in cusp_forms_character (&1) M c.                   *)
(*                                                                           *)
(* The files FLT/ltdescentweight.ml, FLT/ltcasimirlaplace.ml and             *)
(* FLT/ltheckepointwise.ml prove the facts behind this with integrals over   *)
(* products in real^(1,1)finite_sum and derivatives written out. Here they   *)
(* are stated in the notions of the library of modular forms: maass_slash,   *)
(* maass_forms and maass_cusp_forms (Modular/maass_forms.ml),                *)
(* hyperbolic_laplacian and continuously_differentiable                      *)
(* (Modular/horocycle_coefficients.ml), cusp_forms_character                 *)
(* (Modular/congruence_forms.ml).                                            *)
(*                                                                           *)
(* The constant. For a ring k (a number field in the uses), a real place w   *)
(* and a complex function f on GL2 of the adeles of k,                       *)
(*                                                                           *)
(*   arch_classical_function k w f =                                         *)
(*     \z. Cx(inv(sqrt(Im z))) *                                             *)
(*         f(arch_gl_incl_at k w (lambda i j. Cx(iwasawa_section_gl z$i$j))) *)
(*                                                                           *)
(* is the classical function of f at w: Phi(z) = Im(z)^(-1/2) f(incl(iw z)), *)
(* iw z = [Im z, Re z; 0, 1], incl = arch_gl_incl_at k w (the matrix at w,   *)
(* 1 at the other places). Under the scalar law f(g ** incl(t I)) = t f(g)   *)
(* it is the value of f at incl of the upper triangular matrix of            *)
(* determinant 1 with positive diagonal that maps i to z. The classical      *)
(* function of the left translate \x. f(ring_matrix_mul (adele_ring k) h x)  *)
(* of f by h in GL2 of the adeles is z |-> Im(z)^(-1/2) f(h ** incl(iw z));  *)
(* no second constant is needed for it. (ARCH_CLASSICAL_FUNCTION is the      *)
(* definition applied to z.)                                                 *)
(*                                                                           *)
(* Setting (the hypotheses of LTDW_AUTOMORPHIC_OF_REALIZATION): (f,xi,s) is  *)
(* a continuous realization (smooth_cusp_realization_at) of a raw            *)
(* eigensystem (N,a,b) over rational_field at production pins with the       *)
(* centre-cut Siegel set, N a nonzero ideal of the integers, w the real      *)
(* place, f has the weight wt at w (has_arch_character_at0 with              *)
(* arch_weight_char_real wt, wt any integer) and satisfies the scalar law    *)
(* f(g ** incl(t I)) = Cx t * f g for t > 0, and the central character is    *)
(* xi x = dirichlet_idele_char D omega x * Cx(idele_norm rational_field x)   *)
(* for a Dirichlet character omega modulo D. Phi is                          *)
(* arch_classical_function rational_field w f, and M is a common multiple of *)
(* the norm of N and of D. "Smooth with the eigenvalue lam" means            *)
(* arch_smooth_at rational_field w f and arch_casimir_real rational_field w  *)
(* f g = lam * f g for all g.                                                *)
(*                                                                           *)
(* The theorems.                                                             *)
(* LTCF_SECTION_LAPLACIAN (any k, any real place): for f smooth at w of      *)
(*    weight wt with the scalar law and the Casimir eigenvalue lam, and h in *)
(*    GL2 of the adeles, the classical function of the left translate of f   *)
(*    by h is twice continuously differentiable on the upper half-plane and  *)
(*    an eigenfunction of hyperbolic_laplacian (real_of_int wt) with the     *)
(*    eigenvalue lam (the theorems of FLT/ltcasimirlaplace.ml).              *)
(* LTCF_TRANSLATE_SECTION, LTCF_PHI_TRANSLATE_SECTION: for g in the modular  *)
(*    group there is h in GL2 of the adeles (the matrix g^-1 at the finite   *)
(*    places, 1 at infinity) with maass_slash wt g Phi z = the classical     *)
(*    function of the left translate of f by h at z, on the upper            *)
(*    half-plane (the first from the weight, the scalar law and the left     *)
(*    invariance under GL2 of the rationals alone).                          *)
(* LTCF_PHI_AUTOMORPHIC: maass_slash wt g Phi z = omega(d) * Phi z for g in  *)
(*    congruence_subgroup_0 M with the lower right entry d, omega(d) being   *)
(*    omega(num_of_int(d rem &D)): the law of the character in the form of   *)
(*    Modular/maass_forms.ml. So Phi has the period 1, |Phi(g z)| = |Phi z|  *)
(*    on Gamma_0(M), and every translate has the period M                    *)
(*    (MAASS_SLASH_CHARACTER_T, _NORM, _PERIODIC of the library).            *)
(* LTCF_PHI_NONZERO: Phi is not identically zero on the upper half-plane.    *)
(* LTCF_PHI_TRANSLATE_SQUARE_INTEGRABLE: for g in the modular group,         *)
(*    |maass_slash wt g Phi z|^2 / Im(z)^2 is absolutely integrable over the *)
(*    strip 0 <= Re z <= n, 1/2 <= Im z, for every natural number n.         *)
(* LTCF_PHI_LAPLACIAN: if f is smooth with the eigenvalue lam, Phi is twice  *)
(*    continuously differentiable on the upper half-plane and                *)
(*    hyperbolic_laplacian (real_of_int wt) Phi z = lam * Phi z there. (So   *)
(*    are its translates, by CONTINUOUSLY_DIFFERENTIABLE_MAASS_SLASH and     *)
(*    HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_MAASS_SLASH.)                       *)
(* LTCF_PHI_MAASS_CUSP_FORM (the main theorem): if f is smooth with the      *)
(*    eigenvalue 1/4, then for every such M other than 0                     *)
(*      Phi IN maass_cusp_forms wt (congruence_subgroup_1 M) (Cx(&1 / &4))   *)
(*    and the law of LTCF_PHI_AUTOMORPHIC holds; Phi is not identically 0.   *)
(*    By MAASS_CUSP_FORMS_SQUARE_INTEGRABLE_QUARTER_UNIT_STRIP: a square     *)
(*    integrable eigenfunction with the eigenvalue 1/4 has no constant       *)
(*    terms. So Phi is bounded and its translates decay exponentially        *)
(*    (MAASS_CUSP_FORMS_BOUNDED, _EXPONENTIAL_DECAY).                        *)
(* LTCF_REFLECTED_PHI_MAASS_CUSP_FORM: the reflected function                *)
(*    z |-> Phi(--cnj z) is in maass_cusp_forms (--wt)                       *)
(*    (congruence_subgroup_1 M) (Cx(&1 / &4)) with the same character, and   *)
(*    not identically 0.                                                     *)
(* LTCF_CENTRAL_EIGENVALUE_DIRICHLET, LTCF_PHI_HECKE,                        *)
(* LTCF_REFLECTED_PHI_HECKE, LTCF_EXCEPTIONAL_PRIMES_FINITE: at the primes p *)
(*    that divide neither the norm of N nor D and with (p) =                 *)
(*    ideal_generated (ring_of_integers rational_field) {&p} not in s        *)
(*    (finitely many primes are excluded): b (p) = omega p / Cx(&p);         *)
(*    a (p) Phi(z) = (omega p Phi(p z) + sum_(k < p) Phi((z + k) / p)) /     *)
(*    sqrt p, the relation of Rankin's estimate                              *)
(*    (Modular/hecke_mean_square.ml), and for F(z) = f(incl(iw z)) / Im z,   *)
(*    written inv(Cx(Im z)) * f(..) as in arch_holomorphic_at,               *)
(*    a (p) F(z) = omega p F(p z) + (sum_(k < p) F((z + k) / p)) / p; the    *)
(*    same for the reflected functions. The weight is not used.              *)
(* LTCF_WEIGHT_ONE_CUSP_FORM: for wt = &1 and f smooth with the eigenvalue   *)
(*    1/4, F is in cusp_forms_character (&1) M c for every M other than 0    *)
(*    and every c that agrees with omega at the numbers coprime to M (\j. if *)
(*    coprime(j,M) then omega j else Cx(&0) is such a c and a Dirichlet      *)
(*    character modulo M, DIRICHLET_CHARACTER_INDUCED_MULTIPLE), and F is    *)
(*    not identically 0: F is holomorphic. This is                           *)
(*    MAASS_CUSP_FORMS_LOWEST_EIGENVALUE of Modular/maass_holomorphic.ml     *)
(*    (1/4 is the lowest eigenvalue (k/2) (1 - k/2) for k = 1) with the law  *)
(*    of the character.                                                      *)
(* LTCF_REFLECTED_WEIGHT_ONE_CUSP_FORM: the same for                         *)
(*    z |-> f(incl(iw(--cnj z))) / Im z when wt = -- &1.                     *)
(*                                                                           *)
(* The first section has one general lemma:                                  *)
(* MAASS_CUSP_FORMS_CHARACTER_LOWEST_EIGENVALUE: a Maass cusp form p of      *)
(* weight k for Gamma_1(n) with the eigenvalue (k/2) (1 - k/2) and the       *)
(* character c on Gamma_0(n) is y^(k/2) f with f in cusp_forms_character k n *)
(* c'. The general lemmas of the earlier version of this file (integrals     *)
(* over subsets of the plane, the reflection, the translates of weight k,    *)
(* functions with a character, the passage to the slash of weight one) are   *)
(* theorems of Modular/maass_forms.ml and are used from there.               *)
(*                                                                           *)
(* Loading. First FLT/ltheckepointwise.ml before FLT/ltdescentweight.ml,     *)
(* so that FLT/cuspheckedescent.ml is read before FLT/dirichletidele.ml      *)
(* as in FLT/cuspweightone.ml (it sets no numeral priorities of its own);    *)
(* then the bridge; then FLT/ltcasimirlaplace.ml, which loads                *)
(* Modular/harmonic_weight_one.ml (after the bridge, as the earlier version  *)
(* of this file did); then Modular/maass_holomorphic.ml, which loads         *)
(* Modular/maass_forms.ml and Modular/horocycle_decay.ml.                    *)
(* type_invention_error is switched off before every needs line (some files  *)
(* leave it on, and library files that invent type variables then fail to    *)
(* load) and put back after the last one. The file sets the numeral          *)
(* priorities num, real, complex (complex on top) after its needs lines and  *)
(* restores the interface at its end. One definition                         *)
(* (arch_classical_function).                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

let ltclassicalform_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/ltheckepointwise.ml";;
type_invention_error := false;;
needs "FLT/ltdescentweight.ml";;
type_invention_error := false;;
needs "FLT/mf_modular_bridge.ml";;
type_invention_error := false;;
needs "FLT/ltcasimirlaplace.ml";;
type_invention_error := false;;
needs "Modular/maass_holomorphic.ml";;
type_invention_error := ltclassicalform_saved_tie;;

let ltclassicalform_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* A general lemma.                                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A Maass cusp form p of weight k for Gamma_1(n) with the lowest eigenvalue *)
(* (k/2) (1 - k/2) and the character c on Gamma_0(n), c a Dirichlet          *)
(* character modulo a divisor d of n, is y^(k/2) f with f in                 *)
(* cusp_forms_character k n c', for every c' that agrees with c at the       *)
(* numbers coprime to n: MAASS_CUSP_FORMS_LOWEST_EIGENVALUE with the law of  *)
(* the character.                                                            *)
(* ------------------------------------------------------------------------- *)

let MAASS_CUSP_FORMS_CHARACTER_LOWEST_EIGENVALUE = prove
 (`!k n d c c' p f.
        ~(n = 0) /\ d divides n /\ dirichlet_character d c /\
        (!j. coprime(j,n) ==> c' j = c j) /\
        p IN maass_cusp_forms k (congruence_subgroup_1 n)
              (Cx(real_of_int k / &2 * (&1 - real_of_int k / &2))) /\
        (!g z. g IN congruence_subgroup_0 n /\ z IN upper_halfplane
               ==> maass_slash k g p z =
                   c(num_of_int(g$2$2 rem &d)) * p z) /\
        (!z. z IN upper_halfplane
             ==> p z = Cx(Im z rpow (real_of_int k / &2)) * f z)
        ==> f IN cusp_forms_character k n c'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_CUSP_FORMS_CHARACTER] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC
     `\z. Cx(Im z rpow (--(real_of_int k / &2))) * (p:complex->complex) z` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `n:num` SUBGROUP_OF_CONGRUENCE_SUBGROUP_1) THEN
      SIMP_TAC[subgroup_of];
      MATCH_MP_TAC MAASS_CUSP_FORMS_LOWEST_EIGENVALUE THEN
      ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
      FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [IN_UPPER_HALFPLANE]) THEN
      ASM_SIMP_TAC[GSYM RPOW_ADD; REAL_ADD_LINV; RPOW_0; COMPLEX_MUL_LID]];
    MATCH_MP_TAC MODULAR_SLASH_CHARACTER_INDUCED THEN
    MAP_EVERY EXISTS_TAC [`d:num`; `c:num->complex`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`k:int`; `n:num`; `d:num`; `c:num->complex`; `p:complex->complex`;
      `f:complex->complex`] MAASS_SLASH_CHARACTER_RPOW_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The classical function of a function on GL2 of the adeles at a real       *)
(* place: the definition; the Laplace equation of the classical function of  *)
(* a left translate (the theorems of FLT/ltcasimirlaplace.ml); and, over     *)
(* the rationals, the translates of weight wt of the classical function by   *)
(* the modular group as classical functions of left translates (from         *)
(* FLT/ltdescentweight.ml).                                                  *)
(* ========================================================================= *)

let arch_classical_function = new_definition
 `arch_classical_function (k:A ring) (w:A->real)
        (f:(((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool))^2^2
           ->complex) =
        \z. Cx(inv(sqrt(Im z))) *
            f(arch_gl_incl_at k w
               ((lambda i j. Cx(iwasawa_section_gl z$i$j)):complex^2^2))`;;

let LTCF_SECTION_LAPLACIAN = prove
 (`!(k:A ring) w f wt lam h.
        w IN real_infinite_places k /\
        arch_smooth_at k w f /\
        has_arch_character_at0 k w (arch_weight_char_real wt) f /\
        (!t g. &0 < t /\
               g IN group_carrier(general_linear_group(adele_ring k))
               ==> f(ring_matrix_mul (adele_ring k) g
                      (arch_gl_incl_at k w
                        (ring_mat2 (Cx t) (Cx(&0)) (Cx(&0)) (Cx t)))) =
                   Cx t * f g) /\
        (!g. g IN group_carrier(general_linear_group(adele_ring k))
             ==> arch_casimir_real k w f g = lam * f g) /\
        h IN group_carrier(general_linear_group(adele_ring k))
        ==> continuously_differentiable 2 upper_halfplane
              (arch_classical_function k w
                (\x. f(ring_matrix_mul (adele_ring k) h x))) /\
            (!z. z IN upper_halfplane
                 ==> hyperbolic_laplacian (real_of_int wt)
                       (arch_classical_function k w
                         (\x. f(ring_matrix_mul (adele_ring k) h x))) z =
                     lam *
                     arch_classical_function k w
                       (\x. f(ring_matrix_mul (adele_ring k) h x)) z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[arch_classical_function] THEN
  MATCH_MP_TAC LTCL_CASIMIR_EIGENFUNCTION_WEIGHT_LAPLACIAN THEN
  ASM_REWRITE_TAC[]);;

let LTCF_TRANSLATE_SECTION = prove
 (`!w f wt.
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
        (!q g. q IN group_carrier(general_linear_group
                                   rational_field:(real^2^2)group) /\
               g IN group_carrier(general_linear_group
                                   (adele_ring rational_field))
               ==> f(ring_matrix_mul (adele_ring rational_field)
                      (ring_matrix_map (adele_map rational_field) q) g) =
                   f g)
        ==> !g. g IN group_carrier modular_group
                ==> ?h. h IN group_carrier(general_linear_group
                                            (adele_ring rational_field)) /\
                        !z. z IN upper_halfplane
                            ==> maass_slash wt g
                                  (arch_classical_function rational_field w
                                     f) z =
                                arch_classical_function rational_field w
                                  (\x. f(ring_matrix_mul
                                          (adele_ring rational_field) h x))
                                  z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; IN_MODULAR_GROUP_MAT2] THEN
  MAP_EVERY X_GEN_TAC [`a:int`; `b:int`; `c:int`; `d:int`] THEN DISCH_TAC THEN
  MP_TAC(GEN `z:complex`
   (SPEC_ALL(ISPEC `rational_field` LTDW_FIN_TRANSLATE_COMMUTE))) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT; FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hin") (LABEL_TAC "hcomm")) THEN
  USE_THEN "hin" (fun th -> EXISTS_TAC(rand(rator(concl th)))) THEN
  CONJ_TAC THENL [USE_THEN "hin" ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN REWRITE_TAC[MAASS_SLASH; arch_classical_function] THEN
  MP_TAC(SPEC_ALL (ISPEC `rational_field` LTDW_PHI_TRANSLATE)) THEN
  ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                  RAT_COMPLEX_EMBEDDINGS_SING; HAS_SIZE; FINITE_SING;
                  CARD_SING] THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The classical function Phi of a realization over the rationals (the       *)
(* setting of the header): the law of the character on Gamma_0(M); Phi is    *)
(* not identically zero; its translates are classical functions of left      *)
(* translates of f and are square integrable on the strips; and Phi is       *)
(* twice continuously differentiable with the Laplace equation of weight wt  *)
(* if f is smooth with a Casimir eigenvalue.                                 *)
(* ========================================================================= *)

let LTCF_PHI_AUTOMORPHIC = prove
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
                     Cx(idele_norm rational_field x))
     ==> !M g z.
            ideal_norm (ring_of_integers rational_field) N divides M /\
            D divides M /\
            g IN congruence_subgroup_0 M /\ z IN upper_halfplane
            ==> maass_slash wt g (arch_classical_function rational_field w f)
                  z =
                omega(num_of_int(g$2$2 rem &D)) *
                arch_classical_function rational_field w f z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "law" o CONJUNCT1 o
    MATCH_MP LTDW_AUTOMORPHIC_OF_REALIZATION) THEN
  X_GEN_TAC `M:num` THEN
  REWRITE_TAC[TAUT `p /\ q /\ r /\ s ==> t <=> p /\ q ==> r /\ s ==> t`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[MAASS_SLASH_CHARACTER_FRACTIONAL_LINEAR] THEN
  MAP_EVERY X_GEN_TAC [`g:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  REWRITE_TAC[arch_classical_function] THEN
  REMOVE_THEN "law" (MP_TAC o SPECL
   [`M:num`; `(g:int^2^2)`;
    `z:complex`]) THEN
  REWRITE_TAC[
              
              RING_MAT2_COMPONENT] THEN
  ASM_REWRITE_TAC[]);;

let LTCF_PHI_NONZERO = prove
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
                     Cx(idele_norm rational_field x))
     ==> ~(!z. z IN upper_halfplane
               ==> arch_classical_function rational_field w f z = Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[arch_classical_function] THEN
  FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[] o el 2 o CONJUNCTS o
    MATCH_MP LTDW_AUTOMORPHIC_OF_REALIZATION));;

let LTCF_PHI_TRANSLATE_SECTION = prove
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
                     Cx(idele_norm rational_field x))
     ==> !g. g IN group_carrier modular_group
             ==> ?h. h IN group_carrier(general_linear_group
                                         (adele_ring rational_field)) /\
                     !z. z IN upper_halfplane
                         ==> maass_slash wt g
                               (arch_classical_function rational_field w f)
                               z =
                             arch_classical_function rational_field w
                               (\x. f(ring_matrix_mul
                                       (adele_ring rational_field) h x))
                               z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC LTCF_TRANSLATE_SECTION THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o el 2 o CONJUNCTS o
    MATCH_MP LTDW_REALIZATION_CLAUSES o
    (fun th -> CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))));;

let LTCF_PHI_TRANSLATE_SQUARE_INTEGRABLE = prove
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
                     Cx(idele_norm rational_field x))
     ==> !g n.
            g IN group_carrier modular_group
            ==> (\z. lift(norm(maass_slash wt g
                                 (arch_classical_function rational_field w
                                    f) z) pow 2 /
                          Im z pow 2))
                absolutely_integrable_on
                {z | &0 <= Re z /\ Re z <= &n /\ &1 / &2 <= Im z}`,
  let lemma = prove
   (`!x y. Cx x + Cx y * ii = complex(x,y)`,
    REWRITE_TAC[COMPLEX_TRAD] THEN CONV_TAC COMPLEX_RING) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "l2" o el 3 o CONJUNCTS o
    MATCH_MP LTDW_AUTOMORPHIC_OF_REALIZATION) THEN
  MATCH_MP_TAC MAASS_SLASH_SQUARE_INTEGRABLE_STRIP THEN
  X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
  REMOVE_THEN "l2" (MP_TAC o SPEC
   `(g:int^2^2)`) THEN
  ASM_REWRITE_TAC[
                  lemma] THEN
  MP_TAC(ISPECL
   [`\z. lift(norm(maass_slash wt g
                    (arch_classical_function rational_field w f) z) pow 2 /
              Im z pow 2)`;
    `interval[vec 0:real^1,vec 1]`; `{y:real^1 | &1 / &2 <= drop y}`]
   ABSOLUTELY_INTEGRABLE_PCROSS_COMPLEX) THEN
  REWRITE_TAC[MAASS_SLASH; arch_classical_function; IM; IN_INTERVAL_1;
              IN_ELIM_THM; LIFT_DROP; DROP_VEC; real_div;
              GSYM CONJ_ASSOC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN ACCEPT_TAC);;

let LTCF_PHI_LAPLACIAN = prove
 (`!m d zs u gen nu (N:real->bool)
    (a:(real->bool)->complex) (b:(real->bool)->complex)
    f xi s (w:real->real) (wt:int) (D:num) (omega:num->complex) lam.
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
          ==> arch_casimir_real rational_field w f g = lam * f g)
     ==> continuously_differentiable 2 upper_halfplane
           (arch_classical_function rational_field w f) /\
         (!z. z IN upper_halfplane
              ==> hyperbolic_laplacian (real_of_int wt)
                    (arch_classical_function rational_field w f) z =
                  lam * arch_classical_function rational_field w f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let set = end_itlist CONJ (fst(chop_list 11 l)) in
    let sec = [el 5 l; el 11 l; el 6 l; el 7 l; el 12 l] in
    MP_TAC(SPEC `ring_matrix_1 integer_ring:int^2^2`
     (MATCH_MP LTCF_PHI_TRANSLATE_SECTION set)) THEN
    REWRITE_TAC[GSYM MODULAR_GROUP_ID; GROUP_ID] THEN
    REWRITE_TAC[MODULAR_GROUP_ID; MAASS_SLASH_ID] THEN
    DISCH_THEN(CHOOSE_THEN (CONJUNCTS_THEN2
     (fun hin ->
        STRIP_ASSUME_TAC(MATCH_MP LTCF_SECTION_LAPLACIAN
         (end_itlist CONJ (sec @ [hin]))))
     (LABEL_TAC "eq")))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ;
    MATCH_MP_TAC HYPERBOLIC_LAPLACIAN_EIGENFUNCTION_EQ] THEN
  USE_THEN "eq" (fun eq ->
    EXISTS_TAC(rator(rand(snd(dest_imp(snd(dest_forall(concl eq)))))))) THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: for the Casimir eigenvalue 1/4, Phi is a Maass cusp     *)
(* form of weight wt for congruence_subgroup_1 M with the eigenvalue 1/4,    *)
(* for every nonzero common multiple M of the norm of the level and of D.    *)
(* MAASS_CUSP_FORMS_SQUARE_INTEGRABLE_QUARTER_UNIT_STRIP for the subgroup    *)
(* congruence_subgroup_1 M (of finite index; Phi is invariant under it by    *)
(* MAASS_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1), with the square             *)
(* integrability of the translates on the strip of width 1.                  *)
(* ------------------------------------------------------------------------- *)

let LTCF_PHI_MAASS_CUSP_FORM = prove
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
     ==> (!M. ~(M = 0) /\
              ideal_norm (ring_of_integers rational_field) N divides M /\
              D divides M
              ==> arch_classical_function rational_field w f IN
                  maass_cusp_forms wt (congruence_subgroup_1 M)
                    (Cx(&1 / &4)) /\
                  (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
                         ==> maass_slash wt g
                               (arch_classical_function rational_field w f)
                               z =
                             omega(num_of_int(g$2$2 rem &D)) *
                             arch_classical_function rational_field w f z)) /\
         ~(!z. z IN upper_halfplane
               ==> arch_classical_function rational_field w f z = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    let set = end_itlist CONJ (fst(chop_list 11 l)) in
    LABEL_TAC "law" (MATCH_MP LTCF_PHI_AUTOMORPHIC set) THEN
    LABEL_TAC "nz" (MATCH_MP LTCF_PHI_NONZERO set) THEN
    LABEL_TAC "int" (MATCH_MP LTCF_PHI_TRANSLATE_SQUARE_INTEGRABLE set) THEN
    CONJUNCTS_THEN2 (LABEL_TAC "c2") (LABEL_TAC "lap")
     (MATCH_MP LTCF_PHI_LAPLACIAN th) THEN
    MAP_EVERY ASSUME_TAC [el 8 l; el 9 l]) THEN
  USE_THEN "nz" (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `M:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN USE_THEN "law" MATCH_MP_TAC THEN
    EXISTS_TAC `M:num` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "lawM")] THEN
  MP_TAC(ISPECL
   [`wt:int`; `congruence_subgroup_1 M`;
    `arch_classical_function rational_field w f`]
   MAASS_CUSP_FORMS_SQUARE_INTEGRABLE_QUARTER_UNIT_STRIP) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1 THEN
    ASM_REWRITE_TAC[];
    USE_THEN "c2" ACCEPT_TAC;
    MATCH_MP_TAC MAASS_SLASH_CHARACTER_CONGRUENCE_SUBGROUP_1 THEN
    MAP_EVERY EXISTS_TAC [`D:num`; `omega:num->complex`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "lawM" ACCEPT_TAC;
    USE_THEN "lap" ACCEPT_TAC;
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    USE_THEN "int" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The reflected function z |-> Phi(--cnj z), of weight --wt, with the same  *)
(* character and the same eigenvalue: MAASS_CUSP_FORMS_NEG_CNJ               *)
(* (congruence_subgroup_1 M is closed under the change of the signs of the   *)
(* off-diagonal entries) and MAASS_SLASH_CHARACTER_NEG_CNJ.                  *)
(* ------------------------------------------------------------------------- *)

let LTCF_REFLECTED_PHI_MAASS_CUSP_FORM = prove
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
     ==> (!M. ~(M = 0) /\
              ideal_norm (ring_of_integers rational_field) N divides M /\
              D divides M
              ==> (\z. arch_classical_function rational_field w f (--cnj z))
                  IN maass_cusp_forms (--wt) (congruence_subgroup_1 M)
                       (Cx(&1 / &4)) /\
                  (!g z. g IN congruence_subgroup_0 M /\ z IN upper_halfplane
                         ==> maass_slash (--wt) g
                               (\z. arch_classical_function rational_field w
                                      f (--cnj z)) z =
                             omega(num_of_int(g$2$2 rem &D)) *
                             arch_classical_function rational_field w f
                               (--cnj z))) /\
         ~(!z. z IN upper_halfplane
               ==> arch_classical_function rational_field w f (--cnj z) =
                   Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "maass") (LABEL_TAC "nz") o
    MATCH_MP LTCF_PHI_MAASS_CUSP_FORM) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `M:num` THEN DISCH_TAC THEN
    REMOVE_THEN "maass" (MP_TAC o SPEC `M:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MAASS_CUSP_FORMS_NEG_CNJ THEN
      ASM_REWRITE_TAC[CONGRUENCE_SUBGROUPS_NEG_OFFDIAGONAL; ETA_AX];
      MATCH_MP_TAC MAASS_SLASH_CHARACTER_NEG_CNJ THEN
      ASM_REWRITE_TAC[ETA_AX]];
    USE_THEN "nz" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--cnj z`) THEN
    ASM_REWRITE_TAC[NEG_CNJ_IN_UPPER_HALFPLANE; CNJ_NEG; CNJ_CNJ;
                    COMPLEX_NEG_NEG]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke relations at the primes p that do not divide the norm of the    *)
(* level nor D and with (p) outside the exceptional set s of the             *)
(* realization. First the eigenvalue b (p) of the central element            *)
(* det(hecke_generator (p)) is omega(p) / p; then the pointwise relations of *)
(* FLT/ltheckepointwise.ml give, with the eigenvalue a (p) of the            *)
(* realization, the relation for Phi in the form of Rankin's estimate and    *)
(* the relation for F(z) = f(incl(iw z)) / Im z in the form of the forms of  *)
(* weight one; the same for the reflected functions. The weight is not       *)
(* used. The primes excluded are finitely many.                              *)
(* ------------------------------------------------------------------------- *)

let LTCF_CENTRAL_EIGENVALUE_DIRICHLET = prove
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
                     Cx(idele_norm rational_field x))
     ==> !p. prime p /\ ~(p divides D) /\
             ~(ideal_generated (ring_of_integers rational_field) {&p} IN s)
             ==> b(ideal_generated (ring_of_integers rational_field) {&p}) =
                 omega p / Cx(&p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LTDW_REALIZATION_CLAUSES o
    (fun th -> CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))) THEN
  FIRST_ASSUM(ASSUME_TAC o el 2 o CONJUNCTS o
    MATCH_MP LTHP_REALIZATION_CLAUSES o
    (fun th -> CONJ (CONJUNCT1 th) (CONJUNCT1(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers rational_field)
     (ideal_generated (ring_of_integers rational_field) {&p:real}) /\
    ~(ideal_generated (ring_of_integers rational_field) {&p:real} =
      {ring_0 rational_field})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RAT_PRIME_IDEAL_NORM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring rational_field)
     (ring_matrix_det (adele_ring rational_field)
       (hecke_generator rational_field
         (ideal_generated (ring_of_integers rational_field) {&p:real})))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`rational_field`;
      `ideal_generated (ring_of_integers rational_field) {&p:real}`]
     HECKE_GENERATOR) THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT;
                    GENERAL_LINEAR_GROUP; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(b:(real->bool)->complex)
     (ideal_generated (ring_of_integers rational_field) {&p:real}) =
    xi(ring_matrix_det (adele_ring rational_field)
        (hecke_generator rational_field
          (ideal_generated (ring_of_integers rational_field) {&p:real})))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EQ_MUL_RCANCEL]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`D:num`; `omega:num->complex`; `p:num`]
    DIRICHLET_IDELE_CHAR_MUL_NORM_DET_HECKE_GENERATOR) THEN
  ASM_REWRITE_TAC[complex_div]);;

let LTCF_PHI_HECKE = prove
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
                     Cx(idele_norm rational_field x))
     ==> !p z.
            prime p /\
            ~(p divides ideal_norm (ring_of_integers rational_field) N) /\
            ~(p divides D) /\
            ~(ideal_generated (ring_of_integers rational_field) {&p} IN s) /\
            z IN upper_halfplane
            ==> a(ideal_generated (ring_of_integers rational_field) {&p}) *
                arch_classical_function rational_field w f z =
                (omega p *
                 arch_classical_function rational_field w f (Cx(&p) * z) +
                 vsum {k | k < p}
                  (\k. arch_classical_function rational_field w f
                         ((z + Cx(&k)) / Cx(&p)))) /
                Cx(sqrt(&p)) /\
                a(ideal_generated (ring_of_integers rational_field) {&p}) *
                inv(Cx(Im z)) *
                f(arch_gl_incl_at rational_field w
                   ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                    :complex^2^2)) =
                omega p *
                inv(Cx(Im(Cx(&p) * z))) *
                f(arch_gl_incl_at rational_field w
                   ((lambda i j.
                       Cx(iwasawa_section_gl (Cx(&p) * z)$i$j))
                    :complex^2^2)) +
                vsum {k | k < p}
                 (\k. inv(Cx(Im((z + Cx(&k)) / Cx(&p)))) *
                      f(arch_gl_incl_at rational_field w
                         ((lambda i j.
                             Cx(iwasawa_section_gl
                                 ((z + Cx(&k)) / Cx(&p))$i$j))
                          :complex^2^2))) /
                Cx(&p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; arch_classical_function] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:num` o
    MATCH_MP LTCF_CENTRAL_EIGENVALUE_DIRICHLET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`p:num`; `z:complex`; `(omega:num->complex) p`] o
    MATCH_MP LT_HECKE_POINTWISE_CLASSICAL_PLUS o
    (fun th -> let l = CONJUNCTS th in
               end_itlist CONJ [el 0 l; el 1 l; el 2 l; el 3 l; el 5 l])) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{k | k < p} = 0..p - 1` SUBST1_TAC THENL
   [ASM_SIMP_TAC[NUMSEG_LT; PRIME_IMP_NZ]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  REWRITE_TAC[CX_INV; complex_div] THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    AP_TERM_TAC THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

let LTCF_REFLECTED_PHI_HECKE = prove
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
                     Cx(idele_norm rational_field x))
     ==> !p z.
            prime p /\
            ~(p divides ideal_norm (ring_of_integers rational_field) N) /\
            ~(p divides D) /\
            ~(ideal_generated (ring_of_integers rational_field) {&p} IN s) /\
            z IN upper_halfplane
            ==> a(ideal_generated (ring_of_integers rational_field) {&p}) *
                arch_classical_function rational_field w f (--cnj z) =
                (omega p *
                 arch_classical_function rational_field w f
                   (--cnj(Cx(&p) * z)) +
                 vsum {k | k < p}
                  (\k. arch_classical_function rational_field w f
                         (--cnj((z + Cx(&k)) / Cx(&p))))) /
                Cx(sqrt(&p)) /\
                a(ideal_generated (ring_of_integers rational_field) {&p}) *
                inv(Cx(Im z)) *
                f(arch_gl_incl_at rational_field w
                   ((lambda i j. Cx(iwasawa_section_gl (--cnj z)$i$j))
                    :complex^2^2)) =
                omega p *
                inv(Cx(Im(Cx(&p) * z))) *
                f(arch_gl_incl_at rational_field w
                   ((lambda i j.
                       Cx(iwasawa_section_gl (--cnj(Cx(&p) * z))$i$j))
                    :complex^2^2)) +
                vsum {k | k < p}
                 (\k. inv(Cx(Im((z + Cx(&k)) / Cx(&p)))) *
                      f(arch_gl_incl_at rational_field w
                         ((lambda i j.
                             Cx(iwasawa_section_gl
                                 (--cnj((z + Cx(&k)) / Cx(&p)))$i$j))
                          :complex^2^2))) /
                Cx(&p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; arch_classical_function] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `p:num` o
    MATCH_MP LTCF_CENTRAL_EIGENVALUE_DIRICHLET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o
    SPECL [`p:num`; `--cnj z`; `(omega:num->complex) p`] o
    MATCH_MP LT_HECKE_POINTWISE_CLASSICAL o
    (fun th -> let l = CONJUNCTS th in
               end_itlist CONJ [el 0 l; el 1 l; el 2 l; el 3 l; el 5 l])) THEN
  ASM_REWRITE_TAC[IM_NEG; IM_CNJ; REAL_NEG_NEG] THEN
  SUBGOAL_THEN `{k | k < p} = 0..p - 1` SUBST1_TAC THENL
   [ASM_SIMP_TAC[NUMSEG_LT; PRIME_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `--cnj(Cx(&p) * z) = Cx(&p) * --cnj z /\
    (!k. --cnj((z + Cx(&k)) / Cx(&p)) = (--cnj z - Cx(&k)) / Cx(&p))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[CNJ_MUL; CNJ_DIV; CNJ_ADD; CNJ_CX; complex_div] THEN
    CONJ_TAC THENL [ALL_TAC; GEN_TAC] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[IM_MUL_CX; IM_DIV_CX; IM_ADD; IM_SUB; IM_NEG; IM_CNJ; IM_CX;
              REAL_NEG_NEG; REAL_ADD_RID; REAL_SUB_RZERO] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  REWRITE_TAC[CX_INV; complex_div] THEN CONJ_TAC THENL
   [MATCH_ACCEPT_TAC COMPLEX_MUL_SYM;
    AP_TERM_TAC THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM]);;

let LTCF_EXCEPTIONAL_PRIMES_FINITE = prove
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
                     Cx(idele_norm rational_field x))
     ==> FINITE
          {p | prime p /\
               (p divides ideal_norm (ring_of_integers rational_field) N \/
                p divides D \/
                ideal_generated (ring_of_integers rational_field) {&p} IN
                s)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE(s:((real->bool)->bool))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[smooth_cusp_realization_at] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ideal_norm (ring_of_integers rational_field) (N:real->bool) = 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `1 <= n ==> ~(n = 0)`) THEN
    MATCH_MP_TAC IDEAL_NORM_POS THEN
    MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN
    ASM_REWRITE_TAC[NUMBER_FIELD_RATIONAL_FIELD_COMPAT];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `{p | p divides ideal_norm (ring_of_integers rational_field)
                              (N:real->bool)} UNION
    {p | p divides D} UNION
    IMAGE (ideal_norm (ring_of_integers rational_field))
          (s:((real->bool)->bool))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; FINITE_DIVISORS; FINITE_IMAGE];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC
     `ideal_generated (ring_of_integers rational_field) {&p:real}` THEN
    ASM_SIMP_TAC[RAT_PRIME_IDEAL_NORM]]);;

(* ------------------------------------------------------------------------- *)
(* Weight one. For wt = &1 the function F(z) = f(incl(iw z)) / Im z, which   *)
(* is Phi(z) / sqrt(Im z), is a holomorphic cusp form: Phi is a Maass cusp   *)
(* form of weight one with the lowest eigenvalue 1/4 and the character       *)
(* omega, so MAASS_CUSP_FORMS_CHARACTER_LOWEST_EIGENVALUE applies. For       *)
(* wt = -- &1 the same holds for the reflected function                      *)
(* z |-> f(incl(iw(--cnj z))) / Im z, since the reflected Phi has the        *)
(* weight one.                                                               *)
(* ------------------------------------------------------------------------- *)

let LTCF_WEIGHT_ONE_CUSP_FORM = prove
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
          ==> arch_casimir_real rational_field w f g = Cx(&1 / &4) * f g)
     ==> (!M c. ~(M = 0) /\
                ideal_norm (ring_of_integers rational_field) N divides M /\
                D divides M /\
                (!j. coprime(j,M) ==> c j = omega j)
                ==> (\z. inv(Cx(Im z)) *
                         f(arch_gl_incl_at rational_field w
                            ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                             :complex^2^2))) IN
                    cusp_forms_character (&1) M c) /\
         ~(!z. z IN upper_halfplane
               ==> inv(Cx(Im z)) *
                   f(arch_gl_incl_at rational_field w
                      ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                       :complex^2^2)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    CONJUNCTS_THEN2 (LABEL_TAC "maass") (LABEL_TAC "nz")
     (MATCH_MP LTCF_PHI_MAASS_CUSP_FORM th) THEN
    MAP_EVERY ASSUME_TAC [el 8 l; el 9 l]) THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> arch_classical_function rational_field w f z =
            Cx(sqrt(Im z)) *
            inv(Cx(Im z)) *
            f(arch_gl_incl_at rational_field w
               ((lambda i j. Cx(iwasawa_section_gl z$i$j))
                :complex^2^2))`
  (LABEL_TAC "rel") THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; arch_classical_function] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CX_INV_SQRT; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`M:num`; `c:num->complex`] THEN STRIP_TAC THEN
    REMOVE_THEN "maass" (MP_TAC o SPEC `M:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC MAASS_CUSP_FORMS_CHARACTER_LOWEST_EIGENVALUE THEN
    MAP_EVERY EXISTS_TAC
     [`D:num`; `omega:num->complex`;
      `arch_classical_function rational_field w f`] THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "rel" (MP_TAC o SPEC `z:complex` o CONJUNCT1 o
      MATCH_MP CX_SQRT_IM_MUL_RPOW) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "nz" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

let LTCF_REFLECTED_WEIGHT_ONE_CUSP_FORM = prove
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
          ==> arch_casimir_real rational_field w f g = Cx(&1 / &4) * f g)
     ==> (!M c. ~(M = 0) /\
                ideal_norm (ring_of_integers rational_field) N divides M /\
                D divides M /\
                (!j. coprime(j,M) ==> c j = omega j)
                ==> (\z. inv(Cx(Im z)) *
                         f(arch_gl_incl_at rational_field w
                            ((lambda i j.
                                Cx(iwasawa_section_gl (--cnj z)$i$j))
                             :complex^2^2))) IN
                    cusp_forms_character (&1) M c) /\
         ~(!z. z IN upper_halfplane
               ==> inv(Cx(Im z)) *
                   f(arch_gl_incl_at rational_field w
                      ((lambda i j. Cx(iwasawa_section_gl (--cnj z)$i$j))
                       :complex^2^2)) = Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let l = CONJUNCTS th in
    CONJUNCTS_THEN2 (LABEL_TAC "maass") (LABEL_TAC "nz")
     (MATCH_MP LTCF_REFLECTED_PHI_MAASS_CUSP_FORM th) THEN
    MAP_EVERY ASSUME_TAC [el 8 l; el 9 l]) THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> arch_classical_function rational_field w f (--cnj z) =
            Cx(sqrt(Im z)) *
            inv(Cx(Im z)) *
            f(arch_gl_incl_at rational_field w
               ((lambda i j. Cx(iwasawa_section_gl (--cnj z)$i$j))
                :complex^2^2))`
  (LABEL_TAC "rel") THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE; arch_classical_function; IM_NEG; IM_CNJ;
                REAL_NEG_NEG] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CX_INV_SQRT; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`M:num`; `c:num->complex`] THEN STRIP_TAC THEN
    REMOVE_THEN "maass" (MP_TAC o SPEC `M:num`) THEN
    ASM_REWRITE_TAC[INT_NEG_NEG] THEN STRIP_TAC THEN
    MATCH_MP_TAC MAASS_CUSP_FORMS_CHARACTER_LOWEST_EIGENVALUE THEN
    MAP_EVERY EXISTS_TAC
     [`D:num`; `omega:num->complex`;
      `\z. arch_classical_function rational_field w f (--cnj z)`] THEN
    ASM_REWRITE_TAC[int_of_num_th] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    USE_THEN "rel" (MP_TAC o SPEC `z:complex` o CONJUNCT1 o
      MATCH_MP CX_SQRT_IM_MUL_RPOW) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "nz" MP_TAC THEN REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "rel" (MP_TAC o SPEC `z:complex`) THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface.                                                    *)
(* ------------------------------------------------------------------------- *)

the_interface := ltclassicalform_saved_interface;;
