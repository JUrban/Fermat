(* ========================================================================= *)
(* The notions of classical modular forms of FLT (FLT/mf_group.ml,           *)
(* mf_forms.ml and the further files FLT/mf_*.ml) beside those of the        *)
(* library (Modular/): what is one notion, and what is a second phrasing     *)
(* with a theorem MF_BRIDGE_x between the two.                               *)
(*                                                                           *)
(* One notion. An integer matrix is of the library's type int^2^2 (the       *)
(* abbreviation mat2) and is written ring_mat2 a b c d. The modular group as *)
(* a set, the congruence subgroups, the upper half-plane and the fundamental *)
(* domain, the action and the automorphy factor, the slash operator, the     *)
(* nome, the limit at the cusp at infinity, the matrices of the Hecke        *)
(* operators and the Petersson product are the library's constants in the    *)
(* files of FLT.                                                             *)
(*                                                                           *)
(* Second phrasings. FLT has weights that are natural numbers, and           *)
(* forms as predicates (modular_form k G f). The library has integer         *)
(* weights, and forms as sets (f IN modular_forms k G). For each notion of   *)
(* FLT in the table a theorem MF_BRIDGE_x has the term of FLT on             *)
(* the left and the library's on the right, so that it can be used as a      *)
(* rewrite rule (GSYM for the other direction).                              *)
(*                                                                           *)
(*   FLT                         library                                     *)
(*   ----------------------------     -------------------------------------- *)
(*   mat2_adj A (for A in SL2(Z))     group_inv modular_group A              *)
(*   bounded_at_infinity f            ?B. eventually (\z. norm(f z) <= B)    *)
(*                                        at_im_posinfinity                  *)
(*   modular_form k G f               f IN modular_forms (&k) G              *)
(*   cusp_form k G f                  f IN cusp_forms (&k) G                 *)
(*   modular_form_char k N chi f      f IN modular_forms_character (&k) N    *)
(*                                         chi                               *)
(*   cusp_form_char k N chi f         f IN cusp_forms_character (&k) N chi   *)
(*   qexp1 f                          f is the sum of its series in          *)
(*                                    nome (&1) on the upper half-plane      *)
(*   hecke n k f,                     hecke_operator n (&k) f,               *)
(*   heckecoeff n k c                 hecke_coefficient n (&k) c             *)
(*   heckew chi n k f, hecke n k f,   hecke_operator_level N n (&k) f        *)
(*   uop p k f, heckeg1 N n k f       (on the forms of level N in question)  *)
(*   heckewcoeff wt n k c             general_hecke_coefficient              *)
(*   diamond N k (&d) f               diamond_operator N (&k) d f            *)
(*   charproj N k chi f               the average of the diamond operators   *)
(*                                    against cnj o chi, written out         *)
(*   heckerel chi k a                 multiplicativity and the recursion at  *)
(*                                    prime powers, written out              *)
(*   gamma0_normalized_eigenform      a cusp form for Gamma_0(N) with        *)
(*     N k f                          a(1) = 1 that is an eigenfunction of   *)
(*                                    all hecke_operator_level N n (&k)      *)
(*                                                                           *)
(* The group. The group of FLT is the library's modular_group, whose         *)
(* inverse is the inverse in the ring of matrices: mat2_adj A is             *)
(* group_inv modular_group A for the matrices of determinant 1               *)
(* (MF_BRIDGE_MAT2_ADJ; MF_BRIDGE_MAT2_ADJ_GEN gives the entries in          *)
(* general).                                                                 *)
(*                                                                           *)
(* The conditions at the cusps and the forms. bounded_at_infinity f is       *)
(* defined with the library's net at_im_posinfinity                          *)
(* (MF_BRIDGE_BOUNDED_AT_INFINITY); written out it is ?B c. !z. c <= Im z    *)
(* ==> norm(f z) <= B (BOUNDED_AT_INFINITY_ALT of FLT/mf_forms.ml).          *)
(* modular_form k G f is defined as f IN modular_forms (&k) G, for every set *)
(* G of matrices, not only for subsets of SL2(Z), and cusp_form likewise.    *)
(* The library also has forms of negative weight; the weights of FLT         *)
(* are the natural numbers.                                                  *)
(*                                                                           *)
(* Forms with a character. modular_forms_character k n c is the set of the   *)
(* forms for Gamma_1(n) that satisfy the law f | g = c(d) f for g in         *)
(* Gamma_0(n), and modular_form_char k N chi f is the membership in it. To   *)
(* ask only for the law on Gamma_0(N) is the same, for all N and all         *)
(* functions chi: the law at the identity matrix gives f = chi(1 MOD N) f on *)
(* the upper half-plane, and the law on Gamma_1(N) gives f | A = chi(1 MOD   *)
(* N) f, so f is invariant under Gamma_1(N) (MF_BRIDGE_CHARACTER_LAW_GAMMA1, *)
(* MODULAR_FORM_CHAR_MULT and CUSP_FORM_CHAR_MULT of FLT/mf_forms.ml).       *)
(* The value of the character at an integer d is chi(num_of_int(d rem &N)).  *)
(*                                                                           *)
(* q-coefficients. Both developments have the library's qcoefficient h f,    *)
(* the choice of a sequence a such that the series of the a n * nome h z     *)
(* pow n sums to f z on SOME half-plane b < Im z. For &0 < h such an         *)
(* expansion on the whole upper half-plane exists iff f is holomorphic       *)
(* there, has the period h and is bounded at +i oo (MF_BRIDGE_QEXPANSION).   *)
(*                                                                           *)
(* Hecke operators. hecke n k f and heckew wt n k f have the factor Cx(&n)   *)
(* pow (k - 1) with the subtraction of natural numbers, the library          *)
(* complex_zpow (Cx(&n)) (k - &1); these agree for 1 <= k, and for k = 0 the *)
(* operator of FLT is Cx(&n) times the library's                             *)
(* (MF_BRIDGE_HECKE_WEIGHT_ZERO). So the theorems about them assume 1 <= k   *)
(* (MF_BRIDGE_HECKE, MF_BRIDGE_HECKEW). The operator of level N of the       *)
(* library, hecke_operator_level N n k, is defined on all functions, with    *)
(* the diamond operators inside; FLT has heckew chi n k on the forms         *)
(* with character chi, hecke n k and uop p k on the forms for Gamma_0(N) (n  *)
(* coprime to N, p dividing N), and heckeg1 N n k, the sum over the          *)
(* characters of the heckew chi n k (charproj N k chi f), on the forms for   *)
(* Gamma_1(N). On these forms, and on the upper half-plane, they agree with  *)
(* the library's operator for N and n other than 0                           *)
(* (MF_BRIDGE_HECKEW_MODULAR_FORM_CHAR, MF_BRIDGE_HECKE_GAMMA0,              *)
(* MF_BRIDGE_UOP, MF_BRIDGE_HECKEG1; FLT proves the properties of            *)
(* heckeg1 only for n coprime to N, but the agreement holds for every n).    *)
(* The diamond operators of both sides are slashes by a matrix picked by the *)
(* choice operator, so the two are compared on the functions that are        *)
(* invariant under Gamma_1(N), where the choice does not matter, and on the  *)
(* upper half-plane (MF_BRIDGE_DIAMOND); the diamond of FLT takes an         *)
(* integer d, the library's a natural number, and the library's is zero if d *)
(* is not coprime to N.                                                      *)
(*                                                                           *)
(* Eigenforms. gamma0_normalized_eigenform N k f says that f is a cusp form  *)
(* for Gamma_0(N) with qcoefficient (&1) f 1 = Cx(&1) whose coefficients     *)
(* satisfy heckerel (chi_0 N) k. For N other than 0 and 1 <= k this is: f is *)
(* in cusp_forms (&k) (congruence_subgroup_0 N), qcoefficient (&1) f 1 =     *)
(* Cx(&1), and f is an eigenfunction of hecke_operator_level N n (&k) for    *)
(* every n other than 0, with the eigenvalue qcoefficient (&1) f n           *)
(* (MF_BRIDGE_GAMMA0_NORMALIZED_EIGENFORM, _ALT). For N = 1 these are the    *)
(* cusp forms in hecke_eigenforms (&k)                                       *)
(* (MF_BRIDGE_GAMMA0_NORMALIZED_EIGENFORM_LEVEL_ONE of                       *)
(* FLT/mf_modular_bridge_levelone.ml), and for every N the elements of       *)
(* hecke_newforms (&k) N that are forms for Gamma_0(N) are the normalized    *)
(* eigenforms in the new subspace cusp_newforms (&k) N                       *)
(* (MF_BRIDGE_HECKE_NEWFORMS_GAMMA0). The notions of newforms of FLT         *)
(* are not treated here.                                                     *)
(*                                                                           *)
(* Use. Rewriting with the theorems MF_BRIDGE_x turns a statement in the     *)
(* predicates of FLT into one about the library's sets. The theorems         *)
(* with hypotheses (q-coefficients, Hecke operators, eigenforms) have them   *)
(* in the library's vocabulary; those about q-coefficients exist for the     *)
(* predicates too. The last section has three samples: a weight one cusp     *)
(* form with character, given as a predicate, as an element of               *)
(* cusp_forms_character, a theorem of the library restated for the           *)
(* predicates, and a theorem of FLT turned into a statement about the        *)
(* library's sets by rewriting alone.                                        *)
(*                                                                           *)
(* Loading. The first part stands in the file FLT/mf_bridge_base.ml:         *)
(* the theorems on the group, the forms, the q-expansions and the            *)
(* operators (up to MF_BRIDGE_HECKEG1); it needs Modular/hecke_level.ml and  *)
(* the files of FLT up to FLT/mf_heckechar.ml. This file adds the            *)
(* theorems on heckerel and the eigenforms, which need the two other         *)
(* files below. A file that needs this one should load its other files of    *)
(* FLT first, so that they are read in the numeral priorities they have      *)
(* without it.                                                               *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 8 theorems of this file is kept.     *)

needs "Modular/newforms.ml";;
needs "FLT/mf_bridge_base.ml";;
needs "FLT/mf_heckealgeigen.ml";;

let mf_modular_bridge_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The Hecke relations for a sequence of coefficients (heckerel) and         *)
(* normalized eigenforms.                                                    *)
(* ------------------------------------------------------------------------- *)

let MF_BRIDGE_HECKEREL_EIGENFORM = prove
 (`!N k chi f.
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        f IN cusp_forms_character (&k) N chi /\
        qcoefficient (&1) f 1 = Cx(&1)
        ==> (heckerel chi k (qcoefficient (&1) f) <=>
             !n. ~(n = 0)
                 ==> ?c. !z. z IN upper_halfplane
                             ==> hecke_operator_level N n (&k) f z =
                                 c * f z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char k N chi f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cusp_form_char]; ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms_character (&k) N chi` ASSUME_TAC THENL
   [UNDISCH_TAC `f IN cusp_forms_character (&k) N chi` THEN
    SIMP_TAC[IN_CUSP_FORMS_CHARACTER; IN_MODULAR_FORMS_CHARACTER;
             CUSP_FORMS_IMP_MODULAR_FORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n z. ~(n = 0) /\ z IN upper_halfplane
          ==> heckew chi n k f z = hecke_operator_level N n (&k) f z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MF_BRIDGE_HECKEW_MODULAR_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
    EIGENFORM_IFF_HECKEREL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[] THEN
  EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:complex` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Samples. A cusp form of weight one with a character in the sense of       *)
(* FLT (as in the conclusion of WEIGHT_ONE_CUSP_FORM_OF_IS_CUSP_GENERAL      *)
(* of FLT/cuspw1general.ml; the first hypothesis follows from the            *)
(* second) is an element of cusp_forms_character; a theorem of the library   *)
(* (MODULAR_FORMS_CHARACTER_PARITY) for the predicate of FLT; and a          *)
(* theorem of FLT (MODULAR_FORM_LEVEL_ONE of FLT/mf_forms.ml) as a           *)
(* statement about the library's sets, by rewriting alone.                   *)
(* ------------------------------------------------------------------------- *)

the_interface := mf_modular_bridge_saved_interface;;
