(* ========================================================================= *)
(* Forms with character by twisting, third part: the Eichler-Shimura         *)
(* decomposition of the chi-part of the parabolic classes of Gamma_H(L), the *)
(* dictionary between eigenclasses and eigenforms with character, the span   *)
(* of the chi-part by period classes, and the system of the twisted class    *)
(* for several primes (modularity lifting, the automorphic side).            *)
(*                                                                           *)
(* Notions. H^1 of Gamma_H(L) with coefficients in a field k is the carrier  *)
(* cohcarrier_h1 L H (ring_module k) with the operators cohcarrier_hecke_t   *)
(* (T_l for a prime l not dividing L, U_q for q dividing                     *)
(* L) and cohcarrier_diamond; period_parabolic_homs is its parabolic part.   *)
(* The forms are the library's (Modular/: cusp_forms_character (&2) L chi,   *)
(* hecke_operator_level). eperiod f x is the period of f along the matrix    *)
(* x (FLT/mf_periods.ml); mlcht_character k v psi says that psi              *)
(* is a character modulo v with values in k, and mlcht_twist is the twist    *)
(* operator (FLT/ml_aut_chitwist.ml). A class z is "in the chi-part"         *)
(* when every diamond <d> acts on z as the scalar chi(d).                    *)
(*                                                                           *)
(* The character chi is a Dirichlet character modulo L with two properties:  *)
(*   (ODD) chi has odd order: chi(d)^n = 1 for an odd n and all d prime to   *)
(*         L;                                                                *)
(*   (RAM) chi is trivial on the residues = 1 modulo a divisor m of L all    *)
(*         of whose primes divide L exactly once.                            *)
(* Such a chi is the product over the primes v of m of squares psi_v^2 of    *)
(* even characters psi_v modulo v (MLCHI_CHARACTER_DECOMPOSITION).           *)
(*                                                                           *)
(* Main theorems.                                                            *)
(*                                                                           *)
(*   MLCHI_EICHLER_SHIMURA_TWISTS, MLCHI_EICHLER_SHIMURA_CHARACTER           *)
(*     (Theorem C) A parabolic class z of Gamma_H(L) over C in the chi-part  *)
(*     is z = ES(f) + cnj ES(f') with cusp forms of weight 2 and level L, f  *)
(*     with character chi and f' with character cnj chi:                     *)
(*     z x = eperiod f x + cnj(eperiod f' x) for x in Gamma_H(L). The        *)
(*     first theorem has chi as a product of squares of characters psi v (v  *)
(*     in a finite set vp of primes that divide L exactly once, psi v even   *)
(*     and psi v ^ 4 not trivial); the second one has (ODD) and (RAM).       *)
(*   MLCHI_DICT_CHI_GEN, ML_AUT_DICT_CHI, MLCHI_DICT_CHI_FIELD               *)
(*     (Corollary C1) A nonzero parabolic class in the chi-part that is an   *)
(*     eigenvector of the T_m, m in a set ts of primes not dividing L and    *)
(*     of divisors of L (for these T_m is U_m), with eigenvalues c m, has    *)
(*     the system of a normalized eigenform: there is f with                 *)
(*     gamma1_eigenform_with L 2 chi f and a_m(f) = c m for m in ts.         *)
(*     ML_AUT_DICT_CHI is the form for the primes outside a set sp that      *)
(*     contains the primes of L; there the class need not be given as        *)
(*     parabolic: it is, when c l0 <> l0 + 1 at one prime l0 = 1 modulo L    *)
(*     outside sp. MLCHI_DICT_CHI_FIELD is the form for a class over any     *)
(*     field kf whose eigenvalues and diamond scalars are the images under   *)
(*     j : k0 -> kf of elements of a field k0 with a second homomorphism     *)
(*     j' : k0 -> C; the form f then has a_m(f) = j'(c0 m).                  *)
(*   MLCHI_PARABOLIC_CHI_SPAN, MLCHI_PARABOLIC_CHI_EIGENBASIS                *)
(*     (Corollary C2) The classes of the chi-part of the parabolic classes   *)
(*     are combinations of the period classes of the members of finite       *)
(*     spanning sets b1 of the forms with character chi and b2 of those      *)
(*     with character cnj chi (the second ones conjugated); there are such   *)
(*     sets that consist of eigenfunctions of all T_m with m prime to L.     *)
(*   MLCHI_TWISTED_CLASSES, MLCHI_TWISTED_SYSTEM                             *)
(*     (the twisted system) Over a field k of characteristic 0, for a        *)
(*     finite set vp of primes that divide L exactly once and characters     *)
(*     psi v as above: a nonzero class z of Gamma_H(L) on which the          *)
(*     diamonds act through the product of the psi_v^2 gives a nonzero       *)
(*     class x of Gamma_0(L prod vp), and whenever T_l z = c z for a prime   *)
(*     l not dividing L prod vp, then T_l x = (c / prod psi_v(l)) x. The     *)
(*     second theorem says the same with the predicates ml_h1_eigen_dia      *)
(*     and ml_h1_eigen of FLT/ml_aut_defs.ml for systems of                  *)
(*     eigenvalues outside a set sp of primes.                               *)
(*                                                                           *)
(* In no theorem is chi assumed to be trivial on H, and -1 need not lie in   *)
(* H: the diamonds of H fix every class of Gamma_H(L), so that a nonzero     *)
(* class in the chi-part exists only when chi is trivial on H                *)
(* (MLCHI_CHARACTER_TRIVIAL_ON_H).                                           *)
(*                                                                           *)
(* The proofs.                                                               *)
(*                                                                           *)
(* Theorem C, first form. Induction on the set vp proves first that          *)
(* n z = ES(f1) + cnj ES(f2) with cusp forms f1, f2 of weight 2 on           *)
(* Gamma_H(L) and a natural number n <> 0 (MLCHI_ES_RAW). For vp empty the   *)
(* diamonds fix z, so z is the restriction of a parabolic class of           *)
(* Gamma_0(L) (COHCARRIER_I_DEG_ONE_IMAGE_PARABOLIC_HOMS), and for           *)
(* Gamma_0(L) the statement is GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA, whose   *)
(* hypothesis is GAMMA0_GENUS_FORMULA_LE_DIM_S2 (MLCHI_ES_GAMMA0,            *)
(* MLCHI_ES_RAW_BASE). For the step (MLCHI_ES_RAW_STEP) the twist operator   *)
(* R at a prime v of vp carries z to a class of the group G2 at level L v    *)
(* in which v no longer occurs. If n (R z) = ES(h1) + cnj ES(h2) there, the  *)
(* twist R' with the inverse character gives n (R' R z) = ES(F1) + cnj       *)
(* ES(F2) with combinations F1, F2 of the translates of h1, h2               *)
(* (MLCHI_TWIST_BACK, from MLCHI_PERIOD_TRANSLATES: the period of a          *)
(* combination of translates                                                 *)
(* h(z + u/r) is the combination of the periods of h along conjugates);      *)
(* the transfer from G2 to Gamma_H(L) of R' R z is a multiple of z by a      *)
(* natural number other than 0 (MLCHT_F4), and the transfer of the period    *)
(* map of a form is the period map of its trace                              *)
(* (MLCHI_PERIOD_TRANSFER_GAMMA2). The diamonds applied to the relation      *)
(* n z = ES(f1) + cnj ES(f2) and averaged against cnj chi replace f1, f2 by  *)
(* their components with the characters chi and cnj chi, and n drops out     *)
(* (MLCHI_ES_PROJECTION, with the library's CUSP_FORMS_CHARACTER_PROJECTION  *)
(* and MLCHP_PERIOD_HOM_DIAMOND).                                            *)
(*                                                                           *)
(* Theorem C, second form. By the Chinese remainder theorem chi has a        *)
(* component at each prime v of m: e -> chi(e') for e' = e modulo v and      *)
(* e' = 1 modulo L / v; it is a character modulo v of odd order n, and psi v *)
(* is its power with the exponent (n + 1) / 2, so that psi_v^2 is the        *)
(* component and psi v is even (MLCHI_LOCAL_CHARACTER). vp is the set of     *)
(* the primes of m at which the component is not trivial; there psi_v^4 is   *)
(* not trivial, the order being odd (MLCHI_CHARACTER_DECOMPOSITION).         *)
(*                                                                           *)
(* Corollary C1. A general lemma (MLCHI_EIGENVECTOR_LIFT, on                 *)
(* MLCHI_COMMON_EIGENVECTOR_QUOTIENT) lifts a system of eigenvalues through  *)
(* a map em that is linear on a submodule s and carries the operators tm i   *)
(* on s to operators tq i: if the tq i act on a submodule sw modulo a        *)
(* submodule su as the scalars c i, and em(s) meets sw outside su, then s    *)
(* has a common eigenvector of the tm i with the eigenvalues c i. Here s is  *)
(* the space of the forms with a character, inside the module of the cusp    *)
(* forms on Gamma_1(L), and em is the period map, which commutes with the    *)
(* T_m and U_m (MLCHP_PERIOD_HOM_HECKE_T, MLCHP_PERIOD_HOM_HECKE_U). Let     *)
(* z = ES(f) + cnj ES(f') by Theorem C. If z is not the conjugate of a       *)
(* period class of a form with character cnj chi, the lemma is applied       *)
(* with su = those conjugates and sw = the span of z and su                  *)
(* (MLCHI_EIGENFORM_CASE_1). Otherwise cnj z is a period class and an        *)
(* eigenclass with the eigenvalues cnj(c m); the lemma with su = 0 gives a   *)
(* form x with character cnj chi and these eigenvalues, and                  *)
(* w -> cnj(x(-cnj w)) is a form with character chi and the eigenvalues c m  *)
(* (MLCHI_EIGENFORM_CASE_2, MLCHI_EIGENFORM_CHI; MLCHI_HECKE_EIGEN_CNJ by    *)
(* comparing q-coefficients). So the eigenspace of the T_m, m in ts, in      *)
(* the forms with character chi is not zero; the operators T_n, all          *)
(* n <> 0, commute and preserve it, and have a common eigenvector there      *)
(* (the library's                                                            *)
(* MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE over C:                 *)
(* MLCHI_COMMON_EIGENFORM). Its first coefficient is not 0; divided by it,   *)
(* it is an eigenform in the sense of gamma1_eigenform_with whose            *)
(* coefficients are the eigenvalues (MLCHI_NORMALIZED_EIGENFORM). For a      *)
(* class over a field kf: the class descends to k0                           *)
(* (MLCHI_EIGEN_DESCENT_DIA: a k0-linear functional on the values, with the  *)
(* diamonds and the parabolicity                                             *)
(* carried along), and its image under the change of coefficients along      *)
(* j' is a class over C to which MLCHI_DICT_CHI_GEN applies.                 *)
(*                                                                           *)
(* Corollary C2. Theorem C, and the expansion of f and f' in the spanning    *)
(* sets (MLCHI_PERIOD_VSUM: the period of a finite combination of cusp       *)
(* forms). The eigenbases are the library's                                  *)
(* CUSP_FORMS_CHARACTER_HECKE_EIGENBASIS for chi and for cnj chi.            *)
(*                                                                           *)
(* The twisted system. Induction on vp (MLCHI_TWISTED_CLASSES_LEMMA) with    *)
(* MLCHT_TWISTED_CLASS, the twist at one prime, whose class has the          *)
(* diamonds of the other primes at the level L v, and at the end             *)
(* MLCHT_DESCENT_CLASS: a class with trivial diamonds comes from             *)
(* Gamma_0.                                                                  *)
(*                                                                           *)
(* The needs lines, each with what the file takes from it:                   *)
(*                                                                           *)
(*   FLT/mf_genuslb.ml        GAMMA0_GENUS_FORMULA_LE_DIM_S2. Its            *)
(*                                 closure holds most of what the file       *)
(*                                 uses: the library Modular/, the           *)
(*                                 carrier (cohcarrier_h1,                   *)
(*                                 cohcarrier_hecke_t, cohcarrier_diamond,   *)
(*                                 period_parabolic_homs) and the bridge     *)
(*                                 between FLT's forms and matrices          *)
(*                                 and the library's (MF_BRIDGE_..).         *)
(*   FLT/mf_parlattice.ml     GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA           *)
(*                                 (the line before has loaded this file).   *)
(*   FLT/mf_primitiveform.ml  gamma1_eigenform_with,                         *)
(*                                 HECKEREL_PRIME_MUL.                       *)
(*   FLT/ml_aut_chiperiod.ml  ml_period_hom and the period                   *)
(*                                 map: MLCHP_PERIOD_HOM_HECKE_T, _HECKE_U,  *)
(*                                 _DIAMOND, MLCHP_PERIOD_TRANSFER_LEFT_     *)
(*                                 COSETS, MLCHP_CUSP_FORMS_CHARACTER_       *)
(*                                 GAMMA_H.                                  *)
(*   FLT/ml_aut_defs.ml       ml_h1_eigen, ml_h1_eigen_dia (in               *)
(*                                 MLCHI_TWISTED_SYSTEM).                    *)
(*   FLT/ml_aut_chitwist.ml   mlcht_character, mlcht_twist,                  *)
(*                                 mlcht_units, mlcht_shift; MLCHT_F4,       *)
(*                                 MLCHT_F3_A_DIAMOND, MLCHT_TWISTED_CLASS,  *)
(*                                 MLCHT_DESCENT_CLASS, MLCHT_UNITS_CRT.     *)
(*   FLT/ml_aut_lift.ml       changes of coefficients and the descent        *)
(*                                 to a subfield: MLLIFT_COEFF_MAP_HECKE_T,  *)
(*                                 MLLIFT_COEFF_MAP_IN_H1,                   *)
(*                                 MLLIFT_EIGEN_ASCENT,                      *)
(*                                 MLLIFT_FUNCTIONAL_ON_VALUES,              *)
(*                                 MLLIFT_H1_OPS.                            *)
(*                                                                           *)
(* Fourteen more needs lines, marked "order", name files of the closure of   *)
(* FLT/ml_aut_lift.ml and add no file. These files do not pin their          *)
(* numeral priorities; the lines stand in an order, and with calls of        *)
(* prioritize_<type> between them, such that a fresh load of this file       *)
(* reads every file of its closure under the priorities of a fresh load of   *)
(* the needs line that brings it (where that load has not yet met the        *)
(* complex numbers: the same order with complex last).                       *)
(* type_invention_error is switched off before every needs line.             *)
(*                                                                           *)
(* The first section holds the general lemmas. One lemma of                  *)
(* FLT/rds_integral.ml is repeated with its proof                            *)
(* (MLCHI_GAMMA1_EIGENFORM_WITH_OF_EIGENFUNCTION), because that file is not  *)
(* among the files that this one loads. The file pins the numeral priorities *)
(* after its needs lines (num, real, complex: complex on top) and restores   *)
(* the interface at its end.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 75 of the 78 theorems of this file are kept.  *)

let ml_aut_chi_saved_tie = !type_invention_error;;
type_invention_error := false;;
(* GAMMA0_GENUS_FORMULA_LE_DIM_S2 *)
needs "FLT/mf_genuslb.ml";;
type_invention_error := false;;
(* GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA; the line before has loaded it *)
needs "FLT/mf_parlattice.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* gamma1_eigenform_with, HECKEREL_PRIME_MUL *)
needs "FLT/mf_primitiveform.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* ml_period_hom, MLCHP_PERIOD_HOM_HECKE_T *)
needs "FLT/ml_aut_chiperiod.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* ml_h1_eigen, ml_h1_eigen_dia *)
needs "FLT/ml_aut_defs.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* mlcht_character, mlcht_twist, MLCHT_F4, MLCHT_TWISTED_CLASS *)
needs "FLT/ml_aut_chitwist.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/cohh1torsspan.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/heckedatapoly.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "Algebra/cohenmacaulay.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/patching.ml";;
needs "FLT/universalrep.ml";;
needs "FLT/deformationdet.ml";;
needs "FLT/detlocal.ml";;
needs "FLT/twtangent.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/ordinary.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/kummer.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/localfield_units.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/localfield_topology.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/localfield_qbarp.ml";;
(* priorities for the next line: real, num, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_num();;
prioritize_real();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/localfield_cyclo.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/twpresentationflat.ml";;
(* priorities for the next line: num, real, int, complex *)
prioritize_complex();;
prioritize_int();;
prioritize_real();;
prioritize_num();;
type_invention_error := false;;
(* order: a file of the closure of FLT/ml_aut_lift.ml *)
needs "FLT/twprimes.ml";;
(* priorities for the next line: complex, real, num, int *)
prioritize_int();;
prioritize_num();;
prioritize_real();;
prioritize_complex();;
type_invention_error := false;;
(* MLLIFT_EIGEN_ASCENT, MLLIFT_FUNCTIONAL_ON_VALUES, MLLIFT_COEFF_MAP_SMUL *)
needs "FLT/ml_aut_lift.ml";;
type_invention_error := true;;

let ml_aut_chi_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ========================================================================= *)
(* General lemmas.                                                           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A system of eigenvalues that occurs in a quotient occurs in the space.    *)
(* Let w be a submodule of a finitely generated module over a field, u a     *)
(* proper submodule of w, and t i (i in idx) endomorphisms that commute on   *)
(* w, map w to itself and act on w modulo u as the scalars c i. Then w has   *)
(* a common eigenvector with the eigenvalues c i. (The field need not be     *)
(* algebraically closed. Induction on the dimension of w: if some            *)
(* n = t i0 - c i0 is not zero on w, pass to the kernel of n in w when it    *)
(* is not inside u, and to the images n(w), n(u) otherwise.)                 *)
(* ------------------------------------------------------------------------- *)

let MLCHI_COMMON_EIGENVECTOR_QUOTIENT = prove
 (`!k (G:B group) (e:A->B->B) (idx:I->bool) (t:I->B->B) (c:I->A) w u.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        (!i. i IN idx
             ==> module_homomorphism k ((G,e),(G,e)) (t i) /\
                 c i IN ring_carrier k) /\
        submodule k (G,e) w /\ submodule k (G,e) u /\
        u SUBSET w /\ ~(u = w) /\
        (!i x. i IN idx /\ x IN w
               ==> t i x IN w /\ group_div G (t i x) (e (c i) x) IN u) /\
        (!i j x. i IN idx /\ j IN idx /\ x IN w
                 ==> t i (t j x) = t j (t i x))
        ==> ?v. v IN w /\ ~(v = group_id G) /\
                !i. i IN idx ==> t i v = e (c i) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "hom") MP_TAC)))) THEN
  SUBGOAL_THEN
   `!n w u. submodule k (G:B group,e:A->B->B) w /\ submodule k (G,e) u /\
            u SUBSET w /\ ~(u = w) /\
            module_dimension k (submodule_generated k (G,e) w) = n /\
            (!i x. i IN idx /\ x IN w
                   ==> (t:I->B->B) i x IN w /\
                       group_div G (t i x) (e ((c:I->A) i) x) IN u) /\
            (!i j x. i IN idx /\ j IN idx /\ x IN w
                     ==> t i (t j x) = t j (t i x))
            ==> ?v. v IN w /\ ~(v = group_id G) /\
                    !i. i IN idx ==> t i v = e (c i) v`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(fun th -> STRIP_TAC THEN MATCH_MP_TAC th) THEN
    EXISTS_TAC
     `module_dimension k (submodule_generated k (G:B group,e:A->B->B) w)` THEN
    EXISTS_TAC `u:B->bool` THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!i. i IN idx
        ==> group_homomorphism (G,G) ((t:I->B->B) i) /\
            (!a x. a IN ring_carrier k /\ x IN group_carrier G
                   ==> t i ((e:A->B->B) a x) = e a (t i x))`
  (LABEL_TAC "lin") THENL
   [X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    USE_THEN "hom" (MP_TAC o SPEC `i:I`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[module_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(LABEL_TAC "ih") THEN
  MAP_EVERY X_GEN_TAC [`w:B->bool`; `u:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "cm"))))))) THEN
  SUBGOAL_THEN
   `(w:B->bool) subgroup_of G /\ (u:B->bool) subgroup_of G /\
    (!x. x IN w ==> x IN group_carrier G) /\
    (!a x. a IN ring_carrier k /\ x IN w ==> (e:A->B->B) a x IN w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `submodule k (G:B group,e:A->B->B) u` THEN
    UNDISCH_TAC `submodule k (G:B group,e:A->B->B) w` THEN
    REWRITE_TAC[submodule] THEN
    MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!i x. i IN idx /\ x IN w
          ==> (t:I->B->B) i x = (e:A->B->B) ((c:I->A) i) x`
  THENL
   [SUBGOAL_THEN `?v:B. v IN w /\ ~(v IN u)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(u:B->bool = w)` THEN
      UNDISCH_TAC `(u:B->bool) SUBSET w` THEN SET_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `v:B` THEN ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i0:I`; `x0:B`] THEN STRIP_TAC THEN
  ABBREV_TAC
   `n0 = \x:B. group_div G ((t:I->B->B) i0 x)
                           ((e:A->B->B) ((c:I->A) i0) x)` THEN
  SUBGOAL_THEN `module_homomorphism k ((G:B group,e:A->B->B),(G,e)) n0`
  ASSUME_TAC THENL
   [EXPAND_TAC "n0" THEN MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_SCALAR; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (G,G) (n0:B->B) /\
    (!a x. a IN ring_carrier k /\ x IN group_carrier G
           ==> n0 ((e:A->B->B) a x) = e a (n0 x))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `module_homomorphism k ((G:B group,e:A->B->B),(G,e)) n0` THEN
    REWRITE_TAC[module_homomorphism] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x. i IN idx /\ x IN w ==> (t:I->B->B) i (n0 x) = n0 (t i x)`
  (LABEL_TAC "comm") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "n0" THEN
    MP_TAC(ISPECL [`G:B group`; `G:B group`; `(t:I->B->B) i`]
      GROUP_HOMOMORPHISM_DIV) THEN
    ANTS_TAC THENL
     [USE_THEN "lin" (MP_TAC o SPEC `i:I`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`(t:I->B->B) i0 x`; `(e:A->B->B) ((c:I->A) i0) x`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    BINOP_TAC THENL
     [USE_THEN "cm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "lin" (MP_TAC o SPEC `i:I`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `w' = {x:B | x IN w /\ (n0:B->B) x = group_id G}` THEN
  SUBGOAL_THEN `submodule k (G:B group,e:A->B->B) w'` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `w' = w INTER
           {x:B | x IN group_carrier G /\ (n0:B->B) x IN {group_id G}}`
    SUBST1_TAC THENL
     [EXPAND_TAC "w'" THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_SING] THEN
      ASM_SMT_TAC[];
      MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `G:B group`; `e:A->B->B`; `G:B group`; `e:A->B->B`;
        `n0:B->B`; `{group_id G:B}`] SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
      ASM_SIMP_TAC[SUBMODULE_TRIVIAL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w':B->bool) subgroup_of G /\
    (!a x. a IN ring_carrier k /\ x IN w' ==> (e:A->B->B) a x IN w')`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `submodule k (G:B group,e:A->B->B) w'` THEN
    REWRITE_TAC[submodule] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w':B->bool) SUBSET w /\ ~(w' = w)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [EXPAND_TAC "w'" THEN SET_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `x0:B` o GEN_REWRITE_RULE I [EXTENSION]) THEN
    EXPAND_TAC "w'" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    EXPAND_TAC "n0" THEN
    MP_TAC(ISPECL
     [`G:B group`; `(t:I->B->B) i0 x0`; `(e:A->B->B) ((c:I->A) i0) x0`]
     GROUP_DIV_EQ_ID) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `module_dimension k (submodule_generated k (G:B group,e:A->B->B) w') < n`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `(G:B group,e:A->B->B)`; `w':B->bool`; `w:B->bool`]
     SUBMODULE_EQ_BY_DIMENSION) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(w':B->bool) SUBSET u` THENL
   [ABBREV_TAC `w2 = IMAGE (n0:B->B) w` THEN
    ABBREV_TAC `u2 = IMAGE (n0:B->B) u` THEN
    SUBGOAL_THEN
     `submodule k (G:B group,e:A->B->B) w2 /\ submodule k (G,e) u2`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["w2"; "u2"] THEN CONJ_TAC THEN
      MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_IMAGE THEN
      EXISTS_TAC `(G:B group,e:A->B->B)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN w ==> (n0:B->B) x IN u` (LABEL_TAC "nu") THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "n0" THEN
      USE_THEN "st" (MP_TAC o SPECL [`i0:I`; `x:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:B. x IN u ==> x IN w` (LABEL_TAC "uw") THENL
     [UNDISCH_TAC `(u:B->bool) SUBSET w` THEN SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?x1:B. x1 IN w /\ ~(x1 IN u)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `~(u:B->bool = w)` THEN
      UNDISCH_TAC `(u:B->bool) SUBSET w` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(u2:B->bool) SUBSET w2 /\ (!x:B. x IN w2 ==> x IN u) /\ ~(u2 = w2)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MAP_EVERY EXPAND_TAC ["u2"; "w2"] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
        ASM_REWRITE_TAC[];
        EXPAND_TAC "w2" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `(n0:B->B) x1` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      MAP_EVERY EXPAND_TAC ["u2"; "w2"] THEN REWRITE_TAC[IN_IMAGE] THEN
      MATCH_MP_TAC(TAUT `q /\ ~p ==> ~(p <=> q)`) THEN
      CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `(y:B) IN w /\ x1 IN group_carrier G /\ y IN group_carrier G`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `group_div G (x1:B) y IN w'` ASSUME_TAC THENL
       [EXPAND_TAC "w'" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
         [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:B group`; `G:B group`; `n0:B->B`]
          GROUP_HOMOMORPHISM_DIV) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL [`x1:B`; `y:B`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC GROUP_DIV_REFL THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `~((x1:B) IN u)` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `x1:B = group_mul G (group_div G x1 y) y` SUBST1_TAC THENL
       [REWRITE_TAC[group_div] THEN
        ASM_SIMP_TAC[GSYM GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV;
                     GROUP_MUL_RID];
        MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `(w':B->bool) SUBSET u` THEN
        UNDISCH_TAC `group_div G (x1:B) y IN w'` THEN SET_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `(w2:B->bool) SUBSET w /\ ~(w2 = w)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC
     `module_dimension k
        (submodule_generated k (G:B group,e:A->B->B) w2)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`k:A ring`; `(G:B group,e:A->B->B)`; `w2:B->bool`; `w:B->bool`]
       SUBMODULE_EQ_BY_DIMENSION) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`w2:B->bool`; `u2:B->bool`]) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `i:I` THEN EXPAND_TAC "w2" THEN
        REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
        DISCH_TAC THEN X_GEN_TAC `y:B` THEN DISCH_TAC THEN
        USE_THEN "comm" (MP_TAC o SPECL [`i:I`; `y:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FUN_IN_IMAGE THEN
          USE_THEN "st" (MP_TAC o SPECL [`i:I`; `y:B`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(t:I->B->B) i y IN group_carrier G /\
          (e:A->B->B) ((c:I->A) i) y IN group_carrier G /\
          y IN group_carrier G /\ c i IN ring_carrier k /\
          group_div G (t i y) (e (c i) y) IN u`
        STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `(e:A->B->B) ((c:I->A) i) ((n0:B->B) y) = n0 (e (c i) y)`
        SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`G:B group`; `G:B group`; `n0:B->B`]
          GROUP_HOMOMORPHISM_DIV) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPECL
         [`(t:I->B->B) i y`; `(e:A->B->B) ((c:I->A) i) y`]) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        EXPAND_TAC "u2" THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THEN USE_THEN "cm" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:B) IN w2` THEN
        UNDISCH_TAC `(w2:B->bool) SUBSET w` THEN SET_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `v:B` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(v:B) IN w2` THEN
      UNDISCH_TAC `(w2:B->bool) SUBSET w` THEN SET_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "ih" (MP_TAC o SPEC
   `module_dimension k (submodule_generated k (G:B group,e:A->B->B) w')`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`w':B->bool`; `u INTER w':B->bool`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUBMODULE_INTER THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INTER_SUBSET];
      UNDISCH_TAC `~((w':B->bool) SUBSET u)` THEN SET_TAC[];
      REFL_TAC;
      MAP_EVERY X_GEN_TAC [`i:I`; `x:B`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(x:B) IN w /\ (n0:B->B) x = group_id G`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(x:B) IN w'` THEN EXPAND_TAC "w'" THEN
        REWRITE_TAC[IN_ELIM_THM];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(t:I->B->B) i x IN w /\
        group_div G (t i x) ((e:A->B->B) ((c:I->A) i) x) IN u /\
        c i IN ring_carrier k`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(t:I->B->B) i x IN w'` ASSUME_TAC THENL
       [EXPAND_TAC "w'" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
        USE_THEN "comm" (MP_TAC o SPECL [`i:I`; `x:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        USE_THEN "lin" (MP_TAC o SPEC `i:I`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[group_homomorphism] THEN SIMP_TAC[];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_INTER] THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN USE_THEN "cm" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:B) IN w'` THEN
      UNDISCH_TAC `(w':B->bool) SUBSET w` THEN SET_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `v:B` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(v:B) IN w'` THEN
    UNDISCH_TAC `(w':B->bool) SUBSET w` THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lifting a system of eigenvalues through a map. Let em be a map from a     *)
(* submodule s of a module to a second module that is additive and linear on *)
(* s. The preimage in s of a submodule sw is a submodule                     *)
(* (MLCHI_SUBMODULE_PREIMAGE). If em carries commuting endomorphisms tm i    *)
(* that preserve s to operators tq i that act on sw modulo a submodule su as *)
(* the scalars c i, and em(s) meets sw outside su, then s has a common       *)
(* eigenvector of the tm i with the eigenvalues c i (MLCHI_EIGENVECTOR_LIFT: *)
(* the lemma before for the preimages of sw and su).                         *)
(* ------------------------------------------------------------------------- *)

let MLCHI_SUBMODULE_PREIMAGE = prove
 (`!k (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) (em:B->C) s sw.
        module k (G,e) /\ module k (G',e') /\
        submodule k (G,e) s /\ submodule k (G',e') sw /\
        (!x. x IN s ==> em x IN group_carrier G') /\
        (!x y. x IN s /\ y IN s
               ==> em(group_mul G x y) = group_mul G' (em x) (em y)) /\
        (!a x. a IN ring_carrier k /\ x IN s ==> em(e a x) = e' a (em x))
        ==> group_homomorphism (subgroup_generated G s,G') em /\
            submodule k (G,e) {x | x IN s /\ em x IN sw}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (subgroup_generated G s,G') (em:B->C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `subgroup_generated G (s:B->bool)`; `e:A->B->B`;
    `G':C group`; `e':A->C->C`; `em:B->C`; `sw:C->bool`]
   SUBMODULE_HOMOMORPHIC_PREIMAGE) THEN
  ASM_SIMP_TAC[MODULE_SUBMODULE; module_homomorphism;
               CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  REWRITE_TAC[submodule] THEN MATCH_MP_TAC MONO_AND THEN
  REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_REV]);;

let MLCHI_EIGENVECTOR_LIFT = prove
 (`!k (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) (idx:I->bool)
     (tm:I->B->B) (tq:I->C->C) (c:I->A) (em:B->C) s sw su.
        field k /\ module k (G,e) /\ finitely_generated_module k (G,e) /\
        module k (G',e') /\ submodule k (G,e) s /\
        submodule k (G',e') sw /\ submodule k (G',e') su /\
        su SUBSET sw /\
        (!x. x IN s ==> em x IN group_carrier G') /\
        (!x y. x IN s /\ y IN s
               ==> em(group_mul G x y) = group_mul G' (em x) (em y)) /\
        (!a x. a IN ring_carrier k /\ x IN s ==> em(e a x) = e' a (em x)) /\
        (!i. i IN idx
             ==> module_homomorphism k ((G,e),(G,e)) (tm i) /\
                 c i IN ring_carrier k) /\
        (!i x. i IN idx /\ x IN s
               ==> tm i x IN s /\ em(tm i x) = tq i (em x)) /\
        (!i q. i IN idx /\ q IN sw
               ==> tq i q IN sw /\
                   group_div G' (tq i q) (e' (c i) q) IN su) /\
        (!i j x. i IN idx /\ j IN idx /\ x IN s
                 ==> tm i (tm j x) = tm j (tm i x)) /\
        (?x. x IN s /\ em x IN sw /\ ~(em x IN su))
        ==> ?v. v IN s /\ ~(v = group_id G) /\
                !i. i IN idx ==> tm i v = e (c i) v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sc") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eq") (CONJUNCTS_THEN2 (LABEL_TAC "st")
   (CONJUNCTS_THEN2 (LABEL_TAC "co")
     (X_CHOOSE_THEN `x0:B` STRIP_ASSUME_TAC)))))))))))))))) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `em:B->C`; `s:B->bool`; `sw:C->bool`] MLCHI_SUBMODULE_PREIMAGE) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:B group`; `e:A->B->B`; `G':C group`; `e':A->C->C`;
    `em:B->C`; `s:B->bool`; `su:C->bool`] MLCHI_SUBMODULE_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `G:B group`; `e:A->B->B`; `idx:I->bool`; `tm:I->B->B`;
    `c:I->A`; `{x | x IN s /\ (em:B->C) x IN sw}`;
    `{x | x IN s /\ (em:B->C) x IN su}`]
   MLCHI_COMMON_EIGENVECTOR_QUOTIENT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(su:C->bool) SUBSET sw` THEN SET_TAC[];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_FORALL_THM] THEN
      EXISTS_TAC `x0:B` THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`i:I`; `y:B`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      USE_THEN "eq" (MP_TAC o SPECL [`i:I`; `y:B`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      USE_THEN "st" (MP_TAC o SPECL [`i:I`; `(em:B->C) y`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(c:I->A) i IN ring_carrier k` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(e:A->B->B) (c (i:I)) y IN s` ASSUME_TAC THENL
       [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL
       [`subgroup_generated G (s:B->bool)`; `G':C group`; `em:B->C`]
       GROUP_HOMOMORPHISM_DIV) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL
       [`(tm:I->B->B) i y`; `(e:A->B->B) (c (i:I)) y`]) THEN
      ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
      REWRITE_TAC[group_div; CONJUNCT2 SUBGROUP_GENERATED] THEN
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[GSYM group_div];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      USE_THEN "co" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `v:B` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The span of an eigenvector y and of a submodule su that the operators tq  *)
(* i preserve: on it the tq i act as the scalars c i modulo su.              *)
(* ------------------------------------------------------------------------- *)

let MLCHI_SPAN_EIGEN = prove
 (`!k (G:C group) (e:A->C->C) (idx:I->bool) (tq:I->C->C) (c:I->A) y su.
        module k (G,e) /\ submodule k (G,e) su /\ y IN group_carrier G /\
        (!i. i IN idx
             ==> module_homomorphism k ((G,e),(G,e)) (tq i) /\
                 c i IN ring_carrier k /\ tq i y = e (c i) y /\
                 (!p. p IN su ==> tq i p IN su))
        ==> submodule k (G,e) (module_span k (G,e) (y INSERT su)) /\
            su SUBSET module_span k (G,e) (y INSERT su) /\
            y IN module_span k (G,e) (y INSERT su) /\
            (!i q. i IN idx /\ q IN module_span k (G,e) (y INSERT su)
                   ==> tq i q IN module_span k (G,e) (y INSERT su) /\
                       group_div G (tq i q) (e (c i) q) IN su)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tq")))) THEN
  ABBREV_TAC `sm = module_span k (G:C group,e:A->C->C) (y INSERT su)` THEN
  SUBGOAL_THEN `submodule k (G:C group,e:A->C->C) sm` ASSUME_TAC THENL
   [EXPAND_TAC "sm" THEN MATCH_MP_TAC SUBMODULE_MODULE_SPAN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(su:C->bool) subgroup_of G /\ su SUBSET group_carrier G /\
    sm SUBSET group_carrier G /\
    (!a x. a IN ring_carrier k /\ x IN su ==> (e:A->C->C) a x IN su) /\
    (!a x. a IN ring_carrier k /\ x IN sm ==> e a x IN sm)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `(y:C) INSERT su SUBSET sm` ASSUME_TAC THENL
   [EXPAND_TAC "sm" THEN MATCH_MP_TAC MODULE_SPAN_SUPERSET THEN
    REWRITE_TAC[INSERT_SUBSET] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(su:C->bool) SUBSET sm /\ (y:C) IN sm` STRIP_ASSUME_TAC
  THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[INSERT_SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:I`; `q:C`] THEN STRIP_TAC THEN
  USE_THEN "tq" (MP_TAC o SPEC `i:I`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `module_span k (G:C group,e:A->C->C) (y INSERT su) SUBSET
    {x | x IN group_carrier G /\ (tq:I->C->C) i x IN sm} INTER
    {x | x IN group_carrier G /\
         (\x. group_div G (tq i x) (e ((c:I->A) i) x)) x IN su}`
  MP_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `q:C`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[]] THEN
  MATCH_MP_TAC MODULE_SPAN_MINIMAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`G:C group`; `e:A->C->C`] THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_INSERT; IN_ELIM_THM] THEN
  X_GEN_TAC `x:C` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(e:A->C->C) (c (i:I)) y IN group_carrier G`
      ASSUME_TAC THENL [ASM_SMT_TAC[SUBSET]; ALL_TAC] THEN
      ASM_SIMP_TAC[GROUP_DIV_REFL; IN_SUBGROUP_ID]];
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUBSET];
      MATCH_MP_TAC IN_SUBGROUP_DIV THEN ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The common eigenspace of endomorphisms t i with given eigenvalues c i,    *)
(* inside a submodule s, is a submodule.                                     *)
(* ------------------------------------------------------------------------- *)

let MLCHI_EIGENSPACE_SUBMODULE = prove
 (`!k (G:B group) (e:A->B->B) (idx:I->bool) (t:I->B->B) (c:I->A) s.
        module k (G,e) /\ submodule k (G,e) s /\
        (!i. i IN idx
             ==> module_homomorphism k ((G,e),(G,e)) (t i) /\
                 c i IN ring_carrier k)
        ==> submodule k (G,e)
             {x | x IN s /\ !i. i IN idx ==> t i x = e (c i) x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN s /\ !i. i IN idx ==> (t:I->B->B) i x = e ((c:I->A) i) x} =
    INTERS (s INSERT
            {{x | x IN group_carrier G /\
                  (\x. group_div G (t i x) (e (c i) x)) x IN {group_id G}} |
             i | i IN idx})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_GSPEC;
                IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `x:B` THEN
    ASM_CASES_TAC `(x:B) IN s` THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN ABS_TAC THEN
    ASM_CASES_TAC `(i:I) IN idx` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:B) IN group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBMODULE_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(t:I->B->B) i x IN group_carrier G /\
      (e:A->B->B) (c i) x IN group_carrier G`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`k:A ring`; `(G:B group,e:A->B->B)`; `(G:B group,e:A->B->B)`;
          `(t:I->B->B) i`] MODULE_HOMOMORPHISM_IN_CARRIER) THEN
        ASM_SIMP_TAC[FST];
        ASM_MESON_TAC[MODULE_SMUL]];
      ASM_SIMP_TAC[GROUP_DIV_EQ_ID]];
    MATCH_MP_TAC SUBMODULE_INTERS THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; FORALL_IN_GSPEC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC SUBMODULE_HOMOMORPHIC_PREIMAGE THEN
    MAP_EVERY EXISTS_TAC [`G:B group`; `e:A->B->B`] THEN
    ASM_SIMP_TAC[SUBMODULE_TRIVIAL] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_GROUP_DIV THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULE_HOMOMORPHISM_SCALAR THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The image of a submodule under a map that is additive and semilinear for  *)
(* an involution sg of the ring (complex conjugation in this file) is a      *)
(* submodule.                                                                *)
(* ------------------------------------------------------------------------- *)

let MLCHI_SUBMODULE_SEMILINEAR_IMAGE = prove
 (`!k (G:B group) (e:A->B->B) (G':C group) (e':A->C->C) (em:B->C)
     (sg:A->A) s.
        module k (G,e) /\ module k (G',e') /\ submodule k (G,e) s /\
        (!x. x IN s ==> em x IN group_carrier G') /\
        (!x y. x IN s /\ y IN s
               ==> em(group_mul G x y) = group_mul G' (em x) (em y)) /\
        (!a. a IN ring_carrier k
             ==> sg a IN ring_carrier k /\ sg(sg a) = a) /\
        (!a x. a IN ring_carrier k /\ x IN s
               ==> em(e a x) = e' (sg a) (em x))
        ==> submodule k (G',e') (IMAGE em s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(s:B->bool) subgroup_of G` ASSUME_TAC THENL
   [ASM_SMT_TAC[submodule]; ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism (subgroup_generated G s,G') (em:B->C)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; CONJUNCT2 SUBGROUP_GENERATED] THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
                 FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[submodule] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `subgroup_generated G (s:B->bool)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBGROUP_OF_SUBGROUP_GENERATED THEN
    ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(e:A->B->B) (sg (a:A)) x` THEN
  SUBGOAL_THEN `(sg:A->A) a IN ring_carrier k /\ sg(sg a) = a`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`(sg:A->A) a`; `x:B`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ASM_SMT_TAC[submodule]]);;

(* ------------------------------------------------------------------------- *)
(* In a field, (p^2 q) / p^2 = q for p other than 0.                         *)
(* ------------------------------------------------------------------------- *)

let MLCHI_FIELD_DIV_SQUARE = prove
 (`!(f:A ring) p q.
        field f /\ p IN ring_carrier f /\ q IN ring_carrier f /\
        ~(p = ring_0 f)
        ==> ring_div f (ring_mul f (ring_pow f p 2) q) (ring_pow f p 2) = q`,
  FIELD_TAC);;

(* ------------------------------------------------------------------------- *)
(* The units of the integers modulo L, as integers: the d with 0 <= d < L    *)
(* that are coprime to L.                                                    *)
(* ------------------------------------------------------------------------- *)

let MLCHI_IN_UNITS = prove
 (`!L (d:int).
        ~(L = 0)
        ==> (d IN group_carrier(unit_group(integer_mod_ring L)) <=>
             &0 <= d /\ d < &L /\ coprime(d,&L))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1; IN_ELIM_THM] THEN
  REWRITE_TAC[CONJ_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The complex field: a sum over the residues modulo v is the sum over the   *)
(* natural numbers below v, and complex conjugation is an additive map of    *)
(* the field as a module over itself.                                        *)
(* ------------------------------------------------------------------------- *)

let MLCHI_VSUM_RESIDUES = prove
 (`!v (f:int->complex).
        ~(v = 0)
        ==> ring_sum complex_ring (ring_carrier(integer_mod_ring v)) f =
            vsum {u:num | u < v} (\u. f(&u))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; FINITE_INTEGER_MOD_RING] THEN
  ASM_SIMP_TAC[INTEGER_MOD_RING; LE_1] THEN
  SUBGOAL_THEN
   `{m:int | &0 <= m /\ m < &v} = IMAGE int_of_num {u:num | u < v}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `m:int` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `num_of_int m` THEN
      ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT];
      DISCH_THEN(X_CHOOSE_THEN `u:num`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
  SIMP_TAC[FINITE_NUMSEG_LT; INT_OF_NUM_EQ; o_DEF]);;

let MLCHI_CNJ_GROUP_HOMOMORPHISM = prove
 (`group_homomorphism
    (FST(ring_module complex_ring),FST(ring_module complex_ring)) cnj`,
  REWRITE_TAC[ring_module; FST; GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; IN_UNIV; SUBSET_UNIV; CNJ_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Natural numbers: if two distinct primes v and w divide L, then w divides  *)
(* L DIV v.                                                                  *)
(* ------------------------------------------------------------------------- *)

let MLCHI_PRIME_DIVIDES_DIV = prove
 (`!L v w. prime v /\ prime w /\ ~(v = w) /\ v divides L /\ w divides L
           ==> w divides (L DIV v)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`v:num`; `L:num`] DIVIDES_DIV_MULT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `coprime(v:num,w)` MP_TAC THENL
   [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `(w:num) divides L` THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Complex numbers c with c^n = 1 for an odd n: if c^2 = 1 then c = 1; c is  *)
(* the square of c^((n+1)/2).                                                *)
(* ------------------------------------------------------------------------- *)

let MLCHI_ODD_POW_1 = prove
 (`!(c:complex) n.
        ODD n /\ c pow n = Cx(&1) /\ c pow 2 = Cx(&1) ==> c = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[complex_pow; GSYM COMPLEX_POW_POW] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC th1 THEN
    REWRITE_TAC[th2; COMPLEX_POW_ONE; COMPLEX_MUL_RID])));;

let MLCHI_ODD_POW_HALF = prove
 (`!(c:complex) n.
        ODD n /\ c pow n = Cx(&1) ==> (c pow ((n + 1) DIV 2)) pow 2 = c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `k:num` THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(SUC(2 * k) + 1) DIV 2 = SUC k` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_POW] THEN
  SUBGOAL_THEN `SUC k * 2 = SUC(SUC(2 * k))` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[complex_pow] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Dirichlet characters modulo L. A character that is trivial on the         *)
(* residues = 1 modulo a divisor m of L has equal values at a and b prime to *)
(* L with a = b modulo m. For a prime v that divides L exactly once the      *)
(* value at u depends only on u modulo v and u modulo L DIV v. The value at  *)
(* a finite product is the product of the values.                            *)
(* ------------------------------------------------------------------------- *)

let MLCHI_CHARACTER_CONG_MODULUS = prove
 (`!L m (chi:num->complex) a b.
        dirichlet_character L chi /\ m divides L /\
        (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1)) /\
        coprime(a,L) /\ coprime(b,L) /\ (a == b) (mod m)
        ==> chi a = chi b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `1`; `L:num`] CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b':num`) THEN
  SUBGOAL_THEN `(chi:num->complex) (a * b') = Cx(&1) /\
                chi (b * b') = Cx(&1)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC
       [`((b:num) * b' == 1) (mod L)`; `(a:num == b) (mod m)`;
        `coprime(a:num,L)`;
        `(m:num) divides L`] THEN
      CONV_TAC NUMBER_RULE;
      TRANS_TAC EQ_TRANS `(chi:num->complex) 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC DIRICHLET_CHARACTER_EQ_1 THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[]]];
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
    CONV_TAC COMPLEX_FIELD]);;

let MLCHI_CHARACTER_CRT_CONG = prove
 (`!L v (chi:num->complex) u u'.
        dirichlet_character L chi /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\
        (&u:int == &u') (mod &v) /\ (&u:int == &u') (mod &(L DIV v))
        ==> chi u = chi u'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DIRICHLET_CHARACTER_CONG THEN
  EXISTS_TAC `L:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`v:num`; `L:num`] DIVIDES_DIV_MULT) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&u:int == &u') (mod &(L DIV v))`; `(&u:int == &u') (mod &v)`;
    `~(v EXP 2 divides L)`; `prime v`] THEN
  SPEC_TAC(`L DIV v`,`q:num`) THEN GEN_TAC THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `coprime(v:num,q)` MP_TAC THENL
   [ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN
    UNDISCH_TAC `~(v EXP 2 divides q * v)` THEN
    REWRITE_TAC[CONTRAPOS_THM; EXP_2] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&u:int == &u') (mod &q)`; `(&u:int == &u') (mod &v)`] THEN
  REWRITE_TAC[GSYM num_congruent] THEN CONV_TAC NUMBER_RULE);;

let MLCHI_CHARACTER_NPRODUCT = prove
 (`!L (chi:num->complex) (f:num->num) s.
        dirichlet_character L chi /\ FINITE s
        ==> chi(nproduct s f) = cproduct s (\v. chi(f v))`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[NPRODUCT_CLAUSES; CPRODUCT_CLAUSES] THEN CONJ_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_EQ_1 THEN EXISTS_TAC `L:num` THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Conjugation of eigen relations: if T_m f2 = ev f2 for a cusp form f2 of   *)
(* weight 2 with character chi2, then T_m f = cnj ev f for f(z) =            *)
(* cnj(f2(-cnj z)), a form with the character cnj chi2 (compare the          *)
(* q-coefficients: QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER and           *)
(* QCOEFFICIENT_MODULAR_FORMS_CNJ).                                          *)
(* ------------------------------------------------------------------------- *)

let MLCHI_HECKE_EIGEN_CNJ = prove
 (`!L (chi2:num->complex) m (f2:complex->complex) ev.
        ~(L = 0) /\ dirichlet_character L chi2 /\ ~(m = 0) /\
        f2 IN cusp_forms_character (&2) L chi2 /\
        (!w. w IN upper_halfplane
             ==> hecke_operator_level L m (&2) f2 w = ev * f2 w)
        ==> !w. w IN upper_halfplane
                ==> hecke_operator_level L m (&2) (\z. cnj(f2(--cnj z))) w =
                    cnj ev * cnj(f2(--cnj w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dirichlet_character L (\n. cnj((chi2:num->complex) n))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. cnj((f2:complex->complex)(--cnj z))) IN
    cusp_forms_character (&2) L (\n. cnj(chi2 n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_CNJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f2 IN modular_forms (&2) (congruence_subgroup_1 L) /\
    (\z. cnj((f2:complex->complex)(--cnj z))) IN
    modular_forms (&2) (congruence_subgroup_1 L)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THENL
     [EXISTS_TAC `chi2:num->complex`;
      EXISTS_TAC `\n. cnj((chi2:num->complex) n)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&2:int`; `congruence_subgroup_1 L`;
    `hecke_operator_level L m (&2)
       (\z. cnj((f2:complex->complex)(--cnj z)))`;
    `\w:complex. cnj ev * (\z. cnj((f2:complex->complex)(--cnj z))) w`]
   MODULAR_FORMS_EQ_QCOEFFICIENT) THEN
  REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `\n. cnj((chi2:num->complex) n)` THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `\n. cnj((chi2:num->complex) n)` THEN
    MP_TAC(ISPECL
     [`&2:int`; `L:num`; `\n. cnj((chi2:num->complex) n)`; `cnj ev`;
      `\z. cnj((f2:complex->complex)(--cnj z))`]
     CUSP_FORMS_CHARACTER_CMUL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num` THEN
  MP_TAC(ISPECL
   [`&2:int`; `congruence_subgroup_1 L`; `cnj ev`;
    `\z. cnj((f2:complex->complex)(--cnj z))`; `l:num`]
   QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `m:num`; `&2:int`; `\n. cnj((chi2:num->complex) n)`;
    `\z. cnj((f2:complex->complex)(--cnj z))`]
   QCOEFFICIENT_HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_1 L`; `f2:complex->complex`]
    QCOEFFICIENT_MODULAR_FORMS_CNJ) THEN
  ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
  DISCH_THEN(LABEL_TAC "qc") THEN
  MP_TAC(ISPECL
   [`L:num`; `m:num`; `&2:int`; `chi2:num->complex`; `f2:complex->complex`;
    `ev:complex`] HECKE_OPERATOR_LEVEL_EIGENFUNCTION_QCOEFFICIENT) THEN
  ASM_SIMP_TAC[CUSP_FORMS_CHARACTER_IMP_MODULAR_FORMS_CHARACTER] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num`) THEN
  USE_THEN "qc" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM CNJ_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[general_hecke_coefficient] THEN
  SUBGOAL_THEN `FINITE {d | d divides (m:num) /\ d divides (l:num)}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{d | d divides (m:num)}` THEN
    ASM_SIMP_TAC[FINITE_DIVISORS] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CNJ_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  USE_THEN "qc" (fun th -> REWRITE_TAC[th; CNJ_MUL; CNJ_ZPOW; CNJ_CX]));;

(* ========================================================================= *)
(* End of the general lemmas. From here on: the characters, the classes      *)
(* of Gamma_H(L) and the forms with character.                               *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Characters. A character modulo v in the sense of mlcht_character (a       *)
(* function on the integers) gives a Dirichlet character on the natural      *)
(* numbers; its values have absolute value 1 or are 0; a product of squares  *)
(* of such characters at divisors of L is a Dirichlet character modulo L.    *)
(* ========================================================================= *)

let MLCHI_CHARACTER_DIRICHLET = prove
 (`!v (psi:int->complex).
        mlcht_character complex_ring v psi
        ==> dirichlet_character v (\n. psi(&n))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mlcht_character; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM num_coprime] THEN
  X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC BINOP_CONV [GSYM th]) THEN
  AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC INTEGER_RULE);;

let MLCHI_CHARACTER_NUM = prove
 (`!v (psi:int->complex) x.
        ~(v = 0) /\ mlcht_character complex_ring v psi
        ==> psi(&(num_of_int(x rem &v))) = psi x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int((x:int) rem &v)) = x rem &v` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_OF_NUM_OF_INT THEN MATCH_MP_TAC INT_REM_POS THEN
    ASM_REWRITE_TAC[INT_OF_NUM_EQ];
    UNDISCH_TAC `mlcht_character complex_ring v psi` THEN
    REWRITE_TAC[mlcht_character] THEN SIMP_TAC[]]);;

let MLCHI_CHARACTER_INV_CNJ = prove
 (`!v (psi:int->complex) x.
        ~(v = 0) /\ mlcht_character complex_ring v psi
        ==> inv(psi x) = cnj(psi x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`v:num`; `psi:int->complex`; `x:int`] MLCHI_CHARACTER_NUM) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = num_of_int((x:int) rem &v)` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_CASES_TAC `(psi:int->complex)(&m) = Cx(&0)` THENL
   [ASM_REWRITE_TAC[COMPLEX_INV_0; CNJ_CX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`v:num`; `\n. (psi:int->complex)(&n)`; `m:num`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ASM_SIMP_TAC[MLCHI_CHARACTER_DIRICHLET] THEN
  CONV_TAC COMPLEX_FIELD);;

let MLCHI_CHARACTER_CONG_NUM = prove
 (`!v (psi:int->complex) m n.
        mlcht_character complex_ring v psi /\ (m == n) (mod v)
        ==> psi(&m) = psi(&n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `v:num`] THEN
  ASM_REWRITE_TAC[GSYM num_congruent]);;

let MLCHI_CHARACTER_NONZERO = prove
 (`!v (psi:int->complex) x.
        mlcht_character complex_ring v psi /\ coprime(x,&v)
        ==> ~(psi x = Cx(&0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mlcht_character; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MLCHI_DIRICHLET_CHARACTER_PRODUCT = prove
 (`!L (vp:num->bool) (psi:num->int->complex).
        FINITE vp /\
        (!v. v IN vp
             ==> v divides L /\ mlcht_character complex_ring v (psi v))
        ==> dirichlet_character L
             (\n. if coprime(n,L)
                  then cproduct vp (\v. psi v (&n) pow 2)
                  else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN
    REWRITE_TAC[NUMBER_RULE `coprime(n + d:num,d) <=> coprime(n,d)`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MLCHI_CHARACTER_CONG_NUM THEN EXISTS_TAC `v:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(v:num) divides L` THEN CONV_TAC NUMBER_RULE;
    X_GEN_TAC `n:num` THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[CPRODUCT_EQ_0] THEN
    REWRITE_TAC[COMPLEX_POW_EQ_0; ARITH_EQ; NOT_EXISTS_THM] THEN
    X_GEN_TAC `v:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`v:num`; `(psi:num->int->complex) v`; `&n:int`]
      MLCHI_CHARACTER_NONZERO) THEN
    ASM_REWRITE_TAC[GSYM num_coprime] THEN
    UNDISCH_TAC `coprime(n:num,L)` THEN
    UNDISCH_TAC `(v:num) divides L` THEN CONV_TAC NUMBER_RULE;
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN
    REWRITE_TAC[COPRIME_LMUL] THEN
    ASM_CASES_TAC `coprime(m:num,L)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    ASM_CASES_TAC `coprime(n:num,L)` THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    ASM_SIMP_TAC[GSYM CPRODUCT_MUL] THEN MATCH_MP_TAC CPRODUCT_EQ THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num`) THEN
    ASM_REWRITE_TAC[mlcht_character; COMPLEX_RING_CLAUSES] THEN
    SIMP_TAC[]]);;

(* ========================================================================= *)
(* The base of the induction: classes of Gamma_0(L). The theorem             *)
(* GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA (with GAMMA0_GENUS_FORMULA_LE_DIM_S2 *)
(* for its hypothesis) on a parabolic class of the carrier group at all      *)
(* units, in the notions of the library.                                     *)
(* ========================================================================= *)

let MLCHI_PARABOLIC_HOMS = prove
 (`!M (H:int->bool) (f:int^2^2->complex).
        H subgroup_of unit_group(integer_mod_ring M)
        ==> (f IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                        (ring_module complex_ring) <=>
             f IN group_carrier
                   (FST(cohcarrier_h1 M H (ring_module complex_ring))) /\
             !x. x IN cohcarrier_gamma_h M H /\
                 ring_matrix_trace integer_ring x pow 2 = &4
                 ==> f x = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `M:num`; `H:int->bool`;
                 `ring_module complex_ring`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
              ring_module; FST; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
              CONJ_ASSOC]);;

let MLCHI_ES_GAMMA0 = prove
 (`!L (p:int^2^2->complex).
        ~(L = 0) /\
        p IN period_parabolic_homs
              (cohcarrier_gamma_h L
                 (group_carrier(unit_group(integer_mod_ring L))))
              (ring_module complex_ring)
        ==> ?f1 f2. f1 IN cusp_forms (&2) (congruence_subgroup_0 L) /\
                    f2 IN cusp_forms (&2) (congruence_subgroup_0 L) /\
                    !x. x IN congruence_subgroup_0 L
                        ==> p x = eperiod f1 x + cnj(eperiod f2 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier(unit_group(integer_mod_ring L)) subgroup_of
    unit_group(integer_mod_ring L)`
  ASSUME_TAC THENL [REWRITE_TAC[CARRIER_SUBGROUP_OF]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `group_carrier(unit_group(integer_mod_ring L))`;
    `p:int^2^2->complex`] MLCHI_PARABOLIC_HOMS) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `L:num`; `group_carrier(unit_group(integer_mod_ring L))`;
    `p:int^2^2->complex`] MLCHT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COHCARRIER_GAMMA_H_TOP; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `\am:mat2. (p:int^2^2->complex)(am)`]
    GAMMA0_PARABOLIC_HOM_EICHLER_SHIMURA) THEN
  ASM_SIMP_TAC[GAMMA0_GENUS_FORMULA_LE_DIM_S2] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[sl2z_parabolic_hom; sl2z_parabolic; 
                GSYM MODULAR_GROUP_MUL; modular_group] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `am:mat2` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
       [RING_MAT2_EXPAND] THEN
      REWRITE_TAC[RING_MATRIX_TRACE_INTEGER_MAT2] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV];
    ALL_TAC] THEN
  REWRITE_TAC[MF_BRIDGE_CUSP_FORM_GAMMA0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f1:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f2:complex->complex` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(x:int^2^2)`) THEN
  REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Periods of finite linear combinations (EPERIOD_VSUM for the cusp forms    *)
(* on any set of matrices of SL2(Z)).                                        *)
(* ========================================================================= *)

let MLCHI_EPERIOD_VSUM = prove
 (`!(s:J->bool) (fs:J->complex->complex) c G xm.
        FINITE s /\ G SUBSET group_carrier modular_group /\ xm IN G /\
        (!j. j IN s ==> cusp_form 2 G (fs j))
        ==> eperiod (\z. vsum s (\j. c j * fs j z)) xm =
            vsum s (\j. c j * eperiod (fs j) xm)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j IN s
        ==> (fs:J->complex->complex) j holomorphic_on upper_halfplane /\
            (!w. w IN upper_halfplane
             ==> modular_slash (&2) xm (fs j) w = fs j w)`
  ASSUME_TAC THENL [ASM_SMT_TAC[CUSP_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN `(xm:mat2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. vsum s (\j. c j * (fs:J->complex->complex) j z)`;
                 `\z. vsum s (\j. c j * cprim ((fs:J->complex->complex) j) z)`;
                 `xm:mat2`; `ii:complex`] EPERIOD_PRIMITIVE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:J` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CPRIM_AT THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `j:J` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN ASM_SIMP_TAC[];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[SLASH_VSUM] THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC `j:J` THEN DISCH_TAC THEN
      REWRITE_TAC[SLASH_CMUL; ETA_AX] THEN ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[eperiod] THEN
    ASM_SIMP_TAC[COMPLEX_SUB_LDISTRIB; VSUM_SUB]]);;

let MLCHI_PERIOD_VSUM = prove
 (`!(s:J->bool) (f:J->complex->complex) c G x.
        FINITE s /\ G SUBSET group_carrier modular_group /\ x IN G /\
        (!i. i IN s ==> f i IN cusp_forms (&2) G)
        ==> eperiod (\z. vsum s (\i. c i * f i z)) x =
            vsum s (\i. c i * eperiod (f i) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MLCHI_EPERIOD_VSUM THEN
  EXISTS_TAC `{am:mat2 | am IN (G:int^2^2->bool)}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; cusp_form; IN_GSPEC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  UNDISCH_TAC `(G:int^2^2->bool) SUBSET group_carrier modular_group` THEN
  SET_TAC[]);;

(* ========================================================================= *)
(* The projection onto the chi-component. If n z = ES(f1) + cnj ES(f2) with  *)
(* cusp forms f1, f2 of weight 2 on Gamma_H(L) and the diamonds act on z     *)
(* through the Dirichlet character chi, then z = ES(f) + cnj ES(f') with     *)
(* f in S_2(L,chi) and f' in S_2(L,cnj chi): apply the diamonds to the       *)
(* relation (MLCHP_PERIOD_HOM_DIAMOND) and average against cnj chi           *)
(* (the library's CUSP_FORMS_CHARACTER_PROJECTION).                          *)
(* ========================================================================= *)

let MLCHI_DIAMOND_PERIOD = prove
 (`!L (H:int->bool) (z:int^2^2->complex) f1 f2 c d a.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        d < L /\ coprime(d,L) /\
        f1 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        f2 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        (!x. x IN cohcarrier_gamma_h L H
             ==> c * z x = eperiod f1 x + cnj(eperiod f2 x)) /\
        cohcarrier_diamond L H (&d) z =
        SND(cohcarrier_h1 L H (ring_module complex_ring)) a z
        ==> !x. x IN cohcarrier_gamma_h L H
                ==> a * c * z x =
                    eperiod (diamond_operator L (&2) d f1) x +
                    cnj(eperiod (diamond_operator L (&2) d f2) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "dia")))))))) THEN
  MP_TAC(ISPECL [`L:num`; `&d:int`] COHCARRIER_GAMMA0_UNITS_SURJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MLCHI_IN_UNITS; INT_POS; INT_OF_NUM_LT; GSYM num_coprime];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN
  ABBREV_TAC
   `s = @s:int^2^2. s IN congruence_subgroup_0 L /\
                    ring_of_int (integer_mod_ring L) (s$2$2) = &d` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(&d:int) rem &L = &d` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_REM] THEN AP_TERM_TAC THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  ABBREV_TAC
   `x' = group_mul (special_linear_group integer_ring) s
          (group_mul (special_linear_group integer_ring) (x:int^2^2)
            (group_inv (special_linear_group integer_ring) s))` THEN
  SUBGOAL_THEN `(x':int^2^2) IN cohcarrier_gamma_h L H` ASSUME_TAC THENL
   [EXPAND_TAC "x'" THEN MATCH_MP_TAC COHCARRIER_GAMMA_H_NORMAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:int^2^2->complex) x' = a * z x` ASSUME_TAC THENL
   [USE_THEN "dia" (MP_TAC o C AP_THM `x:int^2^2`) THEN
    REWRITE_TAC[cohcarrier_diamond; cohcarrier_diamond_raw; MLCHT_H1_OPS;
                RESTRICTION; COMPLEX_RING_CLAUSES] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> eperiod (diamond_operator L (&2) d f) x = eperiod f x'`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`L:num`; `H:int->bool`; `d:num`; `f:complex->complex`]
      MLCHP_PERIOD_HOM_DIAMOND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x:int^2^2`) THEN
    REWRITE_TAC[ml_period_hom; cohcarrier_diamond; cohcarrier_diamond_raw;
                RESTRICTION] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "rel" (MP_TAC o SPEC `x':int^2^2`) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let MLCHI_ES_PROJECTION = prove
 (`!L (H:int->bool) (chi:num->complex) (z:int^2^2->complex) f1 f2 n.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\ ~(n = 0) /\
        f1 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        f2 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        (!x. x IN cohcarrier_gamma_h L H
             ==> Cx(&n) * z x = eperiod f1 x + cnj(eperiod f2 x)) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi(num_of_int d)) z)
        ==> ?f f'. f IN cusp_forms_character (&2) L chi /\
                   f' IN cusp_forms_character (&2) L (\m. cnj(chi m)) /\
                   !x. x IN cohcarrier_gamma_h L H
                       ==> z x = eperiod f x + cnj(eperiod f' x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "dia")))))))) THEN
  ABBREV_TAC `rr = {d:num | d < L /\ coprime(d,L)}` THEN
  SUBGOAL_THEN
   `FINITE(rr:num->bool) /\ CARD rr = phi L /\
    ~(Cx(&(phi L)) = Cx(&0)) /\ ~(Cx(&n) = Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "rr" THEN REWRITE_TAC[FINITE_REDUCED_RESIDUES];
      EXPAND_TAC "rr" THEN REWRITE_TAC[PHI_ALT] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; PHI_EQ_0];
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]];
    ALL_TAC] THEN
  ABBREV_TAC `a = inv(Cx(&(phi L)) * Cx(&n))` THEN
  SUBGOAL_THEN
   `congruence_subgroup_1 L SUBSET cohcarrier_gamma_h L H /\
    cohcarrier_gamma_h L H SUBSET group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d f. f IN cusp_forms (&2) (cohcarrier_gamma_h L H)
          ==> diamond_operator L (&2) d f IN
              cusp_forms (&2) (cohcarrier_gamma_h L H)`
  (LABEL_TAC "dcusp") THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MLCHP_DIAMOND_OPERATOR_CUSP_FORMS_GAMMA_H THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f1 IN cusp_forms (&2) (congruence_subgroup_1 L) /\
    f2 IN cusp_forms (&2) (congruence_subgroup_1 L)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&2:int`; `cohcarrier_gamma_h L H`;
                   `congruence_subgroup_1 L`] CUSP_FORMS_MONO) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d x. d IN rr /\ x IN cohcarrier_gamma_h L H
          ==> chi d * Cx(&n) * z x =
              eperiod (diamond_operator L (&2) d f1) x +
              cnj(eperiod (diamond_operator L (&2) d f2) x)`
  (LABEL_TAC "ed") THENL
   [EXPAND_TAC "rr" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `z:int^2^2->complex`; `f1:complex->complex`;
      `f2:complex->complex`; `Cx(&n)`; `d:num`; `(chi:num->complex) d`]
     MLCHI_DIAMOND_PERIOD) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [USE_THEN "dia" (MP_TAC o SPEC `&d:int`) THEN
      ASM_SIMP_TAC[MLCHI_IN_UNITS; INT_POS; INT_OF_NUM_LT; GSYM num_coprime;
                   NUM_OF_INT_OF_NUM];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\w:complex. vsum rr (\d. (a * cnj((chi:num->complex) d)) *
                             diamond_operator L (&2) d f1 w)` THEN
  EXISTS_TAC
   `\w:complex. vsum rr (\d. (a * (chi:num->complex) d) *
                             diamond_operator L (&2) d f2 w)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
    EXISTS_TAC
     `\w:complex.
        (a * Cx(&(phi L))) *
        (\z. inv(Cx(&(phi L))) *
             vsum {d | d < L /\ coprime(d,L)}
                  (\d. cnj((chi:num->complex) d) *
                       diamond_operator L (&2) d f1 z)) w` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_CMUL THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_PROJECTION THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
      UNDISCH_TAC `~(Cx(&(phi L)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
    EXISTS_TAC
     `\w:complex.
        (a * Cx(&(phi L))) *
        (\z. inv(Cx(&(phi L))) *
             vsum {d | d < L /\ coprime(d,L)}
                  (\d. cnj((\m. cnj((chi:num->complex) m)) d) *
                       diamond_operator L (&2) d f2 z)) w` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_CMUL THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_PROJECTION THEN
      ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[CNJ_CNJ] THEN
      REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
      UNDISCH_TAC `~(Cx(&(phi L)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`rr:num->bool`; `\d. diamond_operator L (&2) d (f1:complex->complex)`;
    `\d. a * cnj((chi:num->complex) d)`; `cohcarrier_gamma_h L H`;
    `x:int^2^2`] MLCHI_PERIOD_VSUM) THEN
  MP_TAC(ISPECL
   [`rr:num->bool`; `\d. diamond_operator L (&2) d (f2:complex->complex)`;
    `\d. a * (chi:num->complex) d`; `cohcarrier_gamma_h L H`;
    `x:int^2^2`] MLCHI_PERIOD_VSUM) THEN
  ASM_SIMP_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_SIMP_TAC[CNJ_VSUM; GSYM VSUM_ADD] THEN
  TRANS_TAC EQ_TRANS
   `vsum rr (\d:num. inv(Cx(&(phi L))) * (z:int^2^2->complex) x)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL] THEN
    UNDISCH_TAC `~(Cx(&(phi L)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  REWRITE_TAC[CNJ_MUL] THEN
  SUBGOAL_THEN `cnj a = a` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "a" THEN REWRITE_TAC[CNJ_INV; CNJ_MUL; CNJ_CX]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(d:num,L)` ASSUME_TAC THENL
   [UNDISCH_TAC `(d:num) IN rr` THEN EXPAND_TAC "rr" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  USE_THEN "ed" (MP_TAC o SPECL [`d:num`; `x:int^2^2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `chi:num->complex`; `d:num`]
    DIRICHLET_CHARACTER_MUL_CNJ) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(Cx(&(phi L)) = Cx(&0))` THEN
  UNDISCH_TAC `~(Cx(&n) = Cx(&0))` THEN
  EXPAND_TAC "a" THEN CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* Translates. For a cusp form h on a group G that the conjugations by       *)
(* tau_u = (1 u/r; 0 1) preserve, every combination of the translates h(z +  *)
(* u/r), u < r, is a cusp form on G (MODULAR_FORM_SLASH_CONJ), and its       *)
(* period along X in G is the same combination of the periods of h along the *)
(* conjugates of X (the sum of the translated primitives of h is a           *)
(* primitive).                                                               *)
(* ========================================================================= *)

let MLCHI_TRANSLATES_CUSP_FORM = prove
 (`!k r (wt:num->complex) G h.
        ~(r = 0) /\ G SUBSET group_carrier modular_group /\ cusp_form k G h /\
        (!am u. am IN G /\ u < r
               ==> ?bm. bm IN G /\
                       ring_matrix_mul integer_ring
                           (ring_mat2 (&r) (&u) (&0) (&r)) am =
                       ring_matrix_mul integer_ring bm
                           (ring_mat2 (&r) (&u) (&0) (&r)))
        ==> cusp_form k G
             (\z. vsum {u | u < r} (\u. wt u * h(z + Cx(&u / &r))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. vsum {u | u < r}
              (\u. (wt:num->complex) u * h(z + Cx(&u / &r)))) =
    (\z. vsum {u | u < r}
              (\u. (wt u * Cx(&r) pow k) *
                   modular_slash (&k) (ring_mat2 (&r) (&u) (&0) (&r):mat2) h
                       z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`k:num`; `r:num`; `u:num`; `h:complex->complex`;
                  `z:complex`] TRANSLATE_SLASH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORM_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:num`; `G:mat2->bool`; `G:mat2->bool`;
                 `(ring_mat2 (&r) (&u) (&0) (&r):mat2)`; `h:complex->complex`]
    MODULAR_FORM_SLASH_CONJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TRANSLATE_DET_POS] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[ETA_AX]]);;

let MLCHI_EPERIOD_TRANSLATES = prove
 (`!r (wt:num->complex) G h xm (bm:num->mat2).
        ~(r = 0) /\ G SUBSET group_carrier modular_group /\ cusp_form 2 G h /\
            xm IN G /\
        cusp_form 2 G
         (\z. vsum {u | u < r} (\u. wt u * h(z + Cx(&u / &r)))) /\
        (!u. u < r
             ==> bm u IN G /\
                 ring_matrix_mul integer_ring (ring_mat2 (&r) (&u) (&0) (&r))
                     xm =
                 ring_matrix_mul integer_ring (bm u)
                     (ring_mat2 (&r) (&u) (&0) (&r)))
        ==> eperiod (\z. vsum {u | u < r} (\u. wt u * h(z + Cx(&u / &r)))) xm =
            vsum {u | u < r} (\u. wt u * eperiod h (bm u))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "ft") (LABEL_TAC "bu")))))) THEN
  SUBGOAL_THEN
   `h holomorphic_on upper_halfplane /\
    (!am w. am IN G /\ w IN upper_halfplane
     ==> modular_slash (&2) am h w = h w) /\
    (!am:mat2. am IN G ==> am IN group_carrier modular_group)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `cusp_form 2 G h` THEN
    UNDISCH_TAC `(G:mat2->bool) SUBSET group_carrier modular_group` THEN
    REWRITE_TAC[CUSP_FORM; SUBSET] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. vsum {u | u < r}
              (\u. (wt:num->complex) u * h(z + Cx(&u / &r)))`;
    `\z. vsum {u | u < r}
              (\u. (wt:num->complex) u * cprim h (z + Cx(&u / &r)))`;
    `xm:mat2`; `ii:complex`] EPERIOD_PRIMITIVE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_VSUM THEN
      REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      X_GEN_TAC `u:num` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      SUBGOAL_THEN
       `(\z. cprim h (z + Cx(&u / &r))) =
        cprim h o (\z. z + Cx(&u / &r))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_MUL_RID] THEN
      MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_ADD_RID] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID; HAS_COMPLEX_DERIVATIVE_CONST];
        REWRITE_TAC[] THEN MATCH_MP_TAC CPRIM_AT THEN
        ASM_REWRITE_TAC[UHP_TRANSLATE]];
      USE_THEN "ft" MP_TAC THEN REWRITE_TAC[CUSP_FORM] THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
  SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG_LT; GSYM COMPLEX_SUB_LDISTRIB] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN AP_TERM_TAC THEN
  USE_THEN "bu" (MP_TAC o SPEC `u:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(xm:mat2) IN group_carrier modular_group /\
       (bm:num->mat2) u IN group_carrier modular_group /\
    (!w. w IN upper_halfplane ==> modular_slash (&2) (bm u) h w = h w)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `cprim h`; `(bm:num->mat2) u`;
    `ii + Cx(&u / &r)`] EPERIOD_PRIMITIVE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CPRIM; UHP_TRANSLATE; II_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `&0 < ring_matrix_det integer_ring (ring_mat2 (&r) (&u) (&0) (&r):mat2) /\
       &0 < ring_matrix_det integer_ring (xm:mat2) /\
    &0 < ring_matrix_det integer_ring ((bm:num->mat2) u)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TRANSLATE_DET_POS; SL2Z_DET_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(ring_matrix_det integer_ring (ring_mat2 (&r) (&u) (&0) (&r):mat2) = &0)
       /\
    ~(ring_matrix_det integer_ring ((bm:num->mat2) u) = &0)`
  STRIP_ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
         [`(bm:num->mat2) u`; `(ring_mat2 (&r) (&u) (&0) (&r):mat2)`; `ii`]
    FRACTIONAL_LINEAR_MUL_POS) THEN
  MP_TAC(ISPECL [`(ring_mat2 (&r) (&u) (&0) (&r):mat2)`; `xm:mat2`; `ii`]
    FRACTIONAL_LINEAR_MUL_POS) THEN
  ASM_REWRITE_TAC[II_IN_UPPER_HALFPLANE] THEN
  ASM_SIMP_TAC[MOEBIUS_TRANSLATE] THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REFL_TAC);;

(* The same for the group G2 of the twist operators, in the notions of the  *)
(* library: the conjugate of x by tau_u is mlcht_shift v (&u) (&u) x.        *)

let MLCHI_SHIFT_MAT2 = prove
 (`!L v (H:int->bool) u (x:int^2^2) (s:int^2^2).
        ~(v = 0) /\ v divides L /\
        x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) /\
        s = mlcht_shift v (&u) (&u) x
        ==> s IN cohcarrier_gamma_h (L * v) (mlcht_units L v H) /\
            ring_matrix_mul integer_ring (ring_mat2 (&v) (&u) (&0) (&v)) x =
            ring_matrix_mul integer_ring s
                     (ring_mat2 (&v) (&u) (&0) (&v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MLCHT_SHIFT_IN THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`L:num`; `v:num`; `H:int->bool`; `&u:int`; `x:int^2^2`]
    MLCHT_SHIFT_TW) THEN
  ASM_REWRITE_TAC[MLCHT_TW_MATRIX]);;

let MLCHI_PERIOD_TRANSLATES = prove
 (`!L v (H:int->bool) (wt:num->complex) h.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        h IN cusp_forms (&2)
              (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
        ==> (\z. vsum {u | u < v} (\u. wt u * h(z + Cx(&u / &v)))) IN
            cusp_forms (&2)
              (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) /\
            !x. x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
                ==> eperiod
                     (\z. vsum {u | u < v} (\u. wt u * h(z + Cx(&u / &v))))
                     x =
                    vsum {u | u < v}
                         (\u. wt u *
                              eperiod h (mlcht_shift v (&u) (&u) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `gg = {am:mat2 | am IN
                   cohcarrier_gamma_h (L * v) (mlcht_units L v H)}` THEN
  SUBGOAL_THEN `(gg:mat2->bool) SUBSET
      group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; modular_group] THEN
    MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_GAMMA2_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cusp_form 2 gg h` ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[cusp_form; IN_GSPEC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!am:mat2. am IN gg <=>
             am IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
  (LABEL_TAC "gin") THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cusp_form 2 gg
     (\z. vsum {u | u < v} (\u. (wt:num->complex) u * h(z + Cx(&u / &v))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHI_TRANSLATES_CUSP_FORM THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`am:mat2`; `u:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `v:num`; `H:int->bool`; `u:num`; `(am:mat2)`;
      `mlcht_shift v (&u) (&u) (am)`] MLCHI_SHIFT_MAT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `s = mlcht_shift v (&u) (&u) (am)` THEN
    EXISTS_TAC `(s:int^2^2)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC
     `cusp_form 2 gg
       (\z. vsum {u | u < v}
                 (\u. (wt:num->complex) u * h(z + Cx(&u / &v))))` THEN
    EXPAND_TAC "gg" THEN REWRITE_TAC[cusp_form; IN_GSPEC];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MLCHI_EPERIOD_TRANSLATES THEN
  EXISTS_TAC `gg:mat2->bool` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `v:num`; `H:int->bool`; `u:num`; `x:int^2^2`;
    `mlcht_shift v (&u) (&u) (x:int^2^2)`] MLCHI_SHIFT_MAT2) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* The transfer from G2 to Gamma_H(L) of the period map of a cusp form on    *)
(* G2 is the period map of a cusp form on Gamma_H(L), the trace of the       *)
(* form (MLCHP_PERIOD_TRANSFER_LEFT_COSETS with the library's                *)
(* CUSP_FORMS_TRACE_GEN).                                                    *)
(* ========================================================================= *)

let MLCHI_PERIOD_TRANSFER_GAMMA2 = prove
 (`!L v (H:int->bool) ft.
        ~(L = 0) /\ ~(v = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        ft IN cusp_forms (&2)
               (cohcarrier_gamma_h (L * v) (mlcht_units L v H))
        ==> ?f. f IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                !x. x IN cohcarrier_gamma_h L H
                    ==> vsum {left_coset
                                (subgroup_generated
                                  (special_linear_group integer_ring)
                                  (cohcarrier_gamma_h L H)) y
                                (cohcarrier_gamma_h (L * v)
                                  (mlcht_units L v H)) |y|
                              y IN cohcarrier_gamma_h L H}
                             (\co. eperiod ft
                                    (group_transfer_element
                                      (subgroup_generated
                                        (special_linear_group integer_ring)
                                        (cohcarrier_gamma_h L H)) x co)) =
                        eperiod f x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H subgroup_of special_linear_group integer_ring /\
    cohcarrier_gamma_h (L * v) (mlcht_units L v H) subgroup_of
    special_linear_group integer_ring /\
    cohcarrier_gamma_h (L * v) (mlcht_units L v H) SUBSET
    cohcarrier_gamma_h L H /\
    cohcarrier_gamma_h (L * v) (mlcht_units L v H) subgroup_of
    subgroup_generated (special_linear_group integer_ring)
                       (cohcarrier_gamma_h L H) /\
    FINITE {left_coset
              (subgroup_generated (special_linear_group integer_ring)
                 (cohcarrier_gamma_h L H)) y
              (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
            y IN cohcarrier_gamma_h L H}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP; MLCHT_GAMMA2_SUBGROUP;
                 MLCHT_GAMMA2_SUBSET; MLCHT_GAMMA2_SUBGROUP_OF;
                 MLCHT_TRANSFER_FACTS];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM modular_group]) THEN
  REWRITE_TAC[GSYM modular_group] THEN
  ABBREV_TAC `gam = cohcarrier_gamma_h L H` THEN
  ABBREV_TAC `gg2 = cohcarrier_gamma_h (L * v) (mlcht_units L v H)` THEN
  SUBGOAL_THEN
   `ft holomorphic_on upper_halfplane /\
    (!y w. y IN gg2 /\ w IN upper_halfplane
           ==> modular_slash (&2) y ft w = ft w)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ft IN cusp_forms (&2) (gg2:int^2^2->bool)` THEN
    REWRITE_TAC[IN_CUSP_FORMS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated modular_group (gam:int^2^2->bool)`;
    `gg2:int^2^2->bool`] MLCHP_LEFT_COSETS_INV_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               CONJUNCT2 SUBGROUP_GENERATED;
               RIGHT_COSET_SUBGROUP_GENERATED] THEN
  ABBREV_TAC
   `r = IMAGE (\c:int^2^2->bool. group_inv modular_group (@y. y IN c))
              {left_coset (subgroup_generated modular_group gam) y gg2 |y|
               y IN gam}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(r:int^2^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN MATCH_MP_TAC FINITE_IMAGE THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  EXISTS_TAC
   `\z:complex.
        vsum {left_coset (subgroup_generated modular_group gam) y gg2 |y|
              y IN gam}
             (\c:int^2^2->bool.
                  modular_slash (&2) (group_inv modular_group (@y. y IN c))
                                ft z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC
     `\z:complex. vsum r (\t:int^2^2. modular_slash (&2) t ft z)` THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET];
      MATCH_MP_TAC CUSP_FORMS_TRACE_GEN THEN
      EXISTS_TAC `gg2:int^2^2->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MLCHP_LEFT_COSETS_TRACE THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLCHP_PERIOD_TRANSFER_LEFT_COSETS THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* The step of the induction. R z = mlcht_twist .. psi z and                 *)
(* R' y = mlcht_twist .. (\u. inv(psi u)) y are the twist operators of       *)
(* FLT/ml_aut_chitwist.ml. If n (R z) = ES(h1) + cnj ES(h2) on G2 then       *)
(* n (R' R z) = ES(F1) + cnj ES(F2) with the combinations F1, F2 of the      *)
(* translates of h1, h2; the transfer to Gamma_H(L) of R' R z is             *)
(* (v - 1) [Gamma : G2] z (MLCHT_F4).                                        *)
(* ========================================================================= *)

let MLCHI_TWIST_BACK = prove
 (`!L v (H:int->bool) (psi:int->complex) (y:int^2^2->complex) h1 h2 n t.
        ~(L = 0) /\ ~(v = 0) /\ v divides L /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character complex_ring v psi /\
        h1 IN cusp_forms (&2)
               (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) /\
        h2 IN cusp_forms (&2)
               (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) /\
        (!x. x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
             ==> Cx(&n) * y x = eperiod h1 x + cnj(eperiod h2 x)) /\
        t IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
        ==> Cx(&n) *
            ring_sum complex_ring (ring_carrier(integer_mod_ring v))
              (\u. ring_mul complex_ring (ring_inv complex_ring (psi u))
                     (y(mlcht_shift v u u t))) = eperiod
             (\z. vsum {u | u < v} (\u. cnj(psi(&u)) * h1(z + Cx(&u / &v))))
             t +
            cnj(eperiod
             (\z. vsum {u | u < v} (\u. psi(&u) * h2(z + Cx(&u / &v))))
             t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`L:num`; `v:num`; `H:int->bool`; `\u:num. cnj((psi:int->complex)(&u))`;
    `h1:complex->complex`] MLCHI_PERIOD_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:int^2^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`L:num`; `v:num`; `H:int->bool`; `\u:num. (psi:int->complex)(&u)`;
    `h2:complex->complex`] MLCHI_PERIOD_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:int^2^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MLCHI_VSUM_RESIDUES; COMPLEX_RING_CLAUSES;
               COMPLEX_RING_INV] THEN
  SUBGOAL_THEN `!x:int. inv((psi:int->complex) x) = cnj(psi x)`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[MLCHI_CHARACTER_INV_CNJ]; ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; CNJ_VSUM; GSYM VSUM_ADD;
           FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `mlcht_shift v (&u) (&u) (t:int^2^2) IN
    cohcarrier_gamma_h (L * v) (mlcht_units L v H)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHT_SHIFT_IN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `mlcht_shift v (&u) (&u) (t:int^2^2)`) THEN
  ASM_REWRITE_TAC[CNJ_MUL] THEN CONV_TAC COMPLEX_RING);;

let MLCHI_ES_RAW_STEP = prove
 (`!L v (H:int->bool) (psi:int->complex) (chi:int->complex)
    (z:int^2^2->complex) h1 h2 n.
        ~(L = 0) /\ prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
        H subgroup_of unit_group(integer_mod_ring L) /\
        mlcht_character complex_ring v psi /\ psi(-- &1) = Cx(&1) /\
        (?a. coprime(a,&v) /\ ~(psi a = Cx(&1))) /\
        z IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi d) z) /\
        (?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                ~(chi e = chi e')) /\
        ~(n = 0) /\
        h1 IN cusp_forms (&2)
               (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) /\
        h2 IN cusp_forms (&2)
               (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) /\
        (!x. x IN cohcarrier_gamma_h (L * v) (mlcht_units L v H)
             ==> Cx(&n) * mlcht_twist complex_ring L v H psi z x =
                 eperiod h1 x + cnj(eperiod h2 x))
        ==> ?f1 f2 m.
                ~(m = 0) /\
                f1 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                f2 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                !x. x IN cohcarrier_gamma_h L H
                    ==> Cx(&m) * z x =
                        eperiod f1 x + cnj(eperiod f2 x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(v = 0) /\ 2 <= v` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0; PRIME_GE_2]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `L:num`; `v:num`; `H:int->bool`; `chi:int->complex`;
    `psi:int->complex`; `z:int^2^2->complex`] MLCHT_F4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "f4") THEN
  MP_TAC(ISPECL
   [`L:num`; `v:num`; `H:int->bool`; `\u:num. cnj((psi:int->complex)(&u))`;
    `h1:complex->complex`] MLCHI_PERIOD_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`L:num`; `v:num`; `H:int->bool`; `\u:num. (psi:int->complex)(&u)`;
    `h2:complex->complex`] MLCHI_PERIOD_TRANSLATES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `ft1 = \w:complex. vsum {u | u < v}
                (\u. cnj((psi:int->complex)(&u)) * h1(w + Cx(&u / &v)))` THEN
  ABBREV_TAC
   `ft2 = \w:complex. vsum {u | u < v}
                (\u. (psi:int->complex)(&u) * h2(w + Cx(&u / &v)))` THEN
  MP_TAC(ISPECL [`L:num`; `v:num`; `H:int->bool`; `ft1:complex->complex`]
    MLCHI_PERIOD_TRANSFER_GAMMA2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t1"))) THEN
  MP_TAC(ISPECL [`L:num`; `v:num`; `H:int->bool`; `ft2:complex->complex`]
    MLCHI_PERIOD_TRANSFER_GAMMA2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t2"))) THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `H:int->bool`] MLCHT_TRANSFER_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tin")) THEN
  ABBREV_TAC
   `cs = {left_coset
            (subgroup_generated (special_linear_group integer_ring)
               (cohcarrier_gamma_h L H)) y
            (cohcarrier_gamma_h (L * v) (mlcht_units L v H)) |y|
          y IN cohcarrier_gamma_h L H}` THEN
  ABBREV_TAC `ki = (v - 1) * CARD(cs:(int^2^2->bool)->bool)` THEN
  MAP_EVERY EXISTS_TAC
   [`f1:complex->complex`; `f2:complex->complex`; `n * ki:num`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0] THEN CONJ_TAC THENL
   [EXPAND_TAC "ki" THEN REWRITE_TAC[MULT_EQ_0; DE_MORGAN_THM] THEN
    CONJ_TAC THENL [UNDISCH_TAC `2 <= v` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN EXPAND_TAC "cs" THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC
     `left_coset
        (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h L H))
        (group_id (special_linear_group integer_ring))
        (cohcarrier_gamma_h (L * v) (mlcht_units L v H))` THEN
    EXISTS_TAC `group_id (special_linear_group integer_ring):int^2^2` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
    ASM_SIMP_TAC[COHCARRIER_GAMMA_H_SUBGROUP];
    ALL_TAC] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!co. co IN cs
         ==> Cx(&n) *
             ring_sum complex_ring (ring_carrier(integer_mod_ring v))
               (\u. inv((psi:int->complex) u) *
                    mlcht_twist complex_ring L v H psi z
                     (mlcht_shift v u u
                       (group_transfer_element
                         (subgroup_generated
                           (special_linear_group integer_ring)
                           (cohcarrier_gamma_h L H)) x co))) =
             eperiod ft1
              (group_transfer_element
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h L H)) x co) +
             cnj(eperiod ft2
              (group_transfer_element
                (subgroup_generated (special_linear_group integer_ring)
                   (cohcarrier_gamma_h L H)) x co))`
  (LABEL_TAC "pc") THENL
   [X_GEN_TAC `co:(int^2^2)->bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `v:num`; `H:int->bool`; `psi:int->complex`;
      `mlcht_twist complex_ring L v H psi (z:int^2^2->complex)`;
      `h1:complex->complex`; `h2:complex->complex`; `n:num`;
      `group_transfer_element
        (subgroup_generated (special_linear_group integer_ring)
           (cohcarrier_gamma_h L H)) (x:int^2^2) co`] MLCHI_TWIST_BACK) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "tin" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "f4" (MP_TAC o C AP_THM `x:int^2^2`) THEN
  ASM_SIMP_TAC[MLCHT_TRANSFER_TWIST_APPLY; MLCHT_H1_OPS; RESTRICTION] THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_RING_INV;
              COMPLEX_RING_OF_NUM] THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Cx(&(n * ki)) = Cx(&n) * Cx(&ki)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL; REAL_OF_NUM_MUL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REMOVE_THEN "t1" (MP_TAC o SPEC `x:int^2^2`) THEN
  REMOVE_THEN "t2" (MP_TAC o SPEC `x:int^2^2`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; CNJ_VSUM; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN
  FIRST_ASSUM MATCH_ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Characters again: what the induction over the set of primes needs.        *)
(* ------------------------------------------------------------------------- *)

let MLCHI_CHARACTER_REM_LEVEL = prove
 (`!L w (psi:int->complex) d.
        mlcht_character complex_ring w psi /\ w divides L
        ==> psi(d rem &L) = psi d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `w:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`d:int`; `&L:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(w:num) divides L` THEN REWRITE_TAC[num_divides] THEN
  CONV_TAC INTEGER_RULE);;

let MLCHI_PRODUCT_AWAY = prove
 (`!L v (s:num->bool) (psi:num->int->complex) e.
        prime v /\ v divides L /\ ~(v IN s) /\
        (e == &1) (mod &(L DIV v)) /\
        (!w. w IN s
             ==> prime w /\ w divides L /\
                 mlcht_character complex_ring w (psi w))
        ==> cproduct s (\w. psi w e pow 2) = Cx(&1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN
  X_GEN_TAC `w:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(psi:num->int->complex) w e = psi w (&1)` SUBST1_TAC THENL
   [MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
    MAP_EVERY EXISTS_TAC [`complex_ring`; `w:num`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(w:num) divides (L DIV v)` MP_TAC THENL
     [MP_TAC(SPECL [`v:num`; `L:num`] DIVIDES_DIV_MULT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `coprime(w:num,v)` MP_TAC THENL
       [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `(w:num) divides L` THEN
      FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
      CONV_TAC NUMBER_RULE;
      REWRITE_TAC[num_divides] THEN
      UNDISCH_TAC `(e:int == &1) (mod &(L DIV v))` THEN
      CONV_TAC INTEGER_RULE];
    MP_TAC(ISPECL [`complex_ring`; `w:num`; `(psi:num->int->complex) w`]
      MLCHT_CHARACTER_1) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING]);;

let MLCHI_F4_CONDITION = prove
 (`!L v (s:num->bool) (psi:num->int->complex).
        ~(L = 0) /\ prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
        FINITE s /\ ~(v IN s) /\
        mlcht_character complex_ring v (psi v) /\
        (?a. coprime(a,&v) /\ ~(psi v a pow 4 = Cx(&1))) /\
        (!w. w IN s
             ==> prime w /\ w divides L /\
                 mlcht_character complex_ring w (psi w))
        ==> ?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                   e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                   (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                   ~(cproduct (v INSERT s) (\w. psi w e pow 2) =
                     cproduct (v INSERT s) (\w. psi w e' pow 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?a':int. (a * a' == &1) (mod &v)` (X_CHOOSE_TAC `a':int`)
  THENL
   [UNDISCH_TAC `coprime(a:int,&v)` THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(a':int,&v)` ASSUME_TAC THENL
   [UNDISCH_TAC `(a * a':int == &1) (mod &v)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `a:int`] MLCHT_UNITS_CRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `a':int`] MLCHT_UNITS_CRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e':int` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`e:int`; `e':int`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(e':int == &1) (mod &(L DIV v))` THEN
    UNDISCH_TAC `(e:int == &1) (mod &(L DIV v))` THEN
    CONV_TAC INTEGER_RULE;
    UNDISCH_TAC `(a * a':int == &1) (mod &v)` THEN
    UNDISCH_TAC `(e':int == a') (mod &v)` THEN
    UNDISCH_TAC `(e:int == a) (mod &v)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  MP_TAC(ISPECL [`L:num`; `v:num`; `s:num->bool`; `psi:num->int->complex`;
                 `e:int`] MLCHI_PRODUCT_AWAY) THEN
  MP_TAC(ISPECL [`L:num`; `v:num`; `s:num->bool`; `psi:num->int->complex`;
                 `e':int`] MLCHI_PRODUCT_AWAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(psi:num->int->complex) v e = psi v a /\ psi v e' = psi v a' /\
    psi v a * psi v a' = Cx(&1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
      MAP_EVERY EXISTS_TAC [`complex_ring`; `v:num`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
      MAP_EVERY EXISTS_TAC [`complex_ring`; `v:num`] THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`complex_ring`; `v:num`; `(psi:num->int->complex) v`]
        MLCHT_CHARACTER_1) THEN
      ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `!x y:int. (psi:num->int->complex) v (x * y) = psi v x * psi v y`
       (fun th -> REWRITE_TAC[GSYM th]) THENL
       [UNDISCH_TAC `mlcht_character complex_ring v (psi v)` THEN
        REWRITE_TAC[mlcht_character; COMPLEX_RING_CLAUSES] THEN SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
      MAP_EVERY EXISTS_TAC [`complex_ring`; `v:num`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(psi:num->int->complex) v a * psi v a' = Cx(&1)` THEN
  UNDISCH_TAC `~((psi:num->int->complex) v a pow 4 = Cx(&1))` THEN
  CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* The induction on the set of primes: n z = ES(f1) + cnj ES(f2) with cusp   *)
(* forms f1, f2 of weight 2 on Gamma_H(L) and a natural number n <> 0.       *)
(* Base: a class fixed by the diamonds is the restriction of a parabolic     *)
(* class of Gamma_0(L) (COHCARRIER_I_DEG_ONE_IMAGE_PARABOLIC_HOMS). Step:    *)
(* the twist R z at level L v has one prime less.                            *)
(* ========================================================================= *)

let MLCHI_GAMMA0_UNIT = prove
 (`!L (s:int^2^2).
        s IN congruence_subgroup_0 L
        ==> ring_of_int (integer_mod_ring L) (s$2$2) IN
            group_carrier(unit_group(integer_mod_ring L))`,
  GEN_TAC THEN MP_TAC(SPEC `L:num` COHCARRIER_GAMMA0_UNITS) THEN
  REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; CONGRUENCE_SUBGROUP_0]);;

let MLCHI_ES_RAW_BASE = prove
 (`!L (H:int->bool) (z:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (Cx(&1)) z)
        ==> ?f1 f2. f1 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                    f2 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                    !x. x IN cohcarrier_gamma_h L H
                        ==> z x = eperiod f1 x + cnj(eperiod f2 x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `z:int^2^2->complex`]
    MLCHI_PARABOLIC_HOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`;
                 `z:int^2^2->complex`] MLCHT_IN_H1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `SND(cohcarrier_h1 L H (ring_module complex_ring)) (Cx(&1))
       (z:int^2^2->complex) = z`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[MLCHT_H1_OPS; COMPLEX_RING_CLAUSES; COMPLEX_MUL_LID;
                ETA_AX] THEN
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN congruence_subgroup_0 L
        ==> cohcarrier_diamond_raw L H s (z:int^2^2->complex) = z`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `L:num`; `H:int->bool`;
      `ring_additive_group complex_ring`; `ring_mul complex_ring`;
      `ring_of_int (integer_mod_ring L) ((s:int^2^2)$2$2)`; `s:int^2^2`;
      `z:int^2^2->complex`] COHCARRIER_DIAMOND_EQ_RAW) THEN
    ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC MLCHI_GAMMA0_UNIT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `L:num`; `H:int->bool`;
    `ring_additive_group complex_ring`; `ring_mul complex_ring`;
    `z:int^2^2->complex`] COHCARRIER_I_DEG_ONE_IMAGE_PARABOLIC_HOMS) THEN
  ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE; MLCHT_LEVEL_LE_TOP] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                 IN_UNIV; COMPLEX_RING_OF_NUM; CX_INJ; REAL_OF_NUM_EQ;
                 MLCHT_UNITS_INDEX_NONZERO];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`L:num`; `p:int^2^2->complex`] MLCHI_ES_GAMMA0) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f1:complex->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f2:complex->complex` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `H:int->bool`] MLCHP_GAMMA_H_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_0 L`;
                 `cohcarrier_gamma_h L H`] CUSP_FORMS_MONO) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[cohcarrier_i_deg; RESTRICTION; o_THM;
                  COHCARRIER_CONJ_LOWER_1; I_THM] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(x:int^2^2) IN cohcarrier_gamma_h L H` THEN
  UNDISCH_TAC `cohcarrier_gamma_h L H SUBSET congruence_subgroup_0 L` THEN
  SET_TAC[]);;

let MLCHI_ES_RAW = prove
 (`!(vp:num->bool).
        FINITE vp
        ==> !L (H:int->bool) (psi:num->int->complex) (z:int^2^2->complex).
              ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
              (!v. v IN vp
                   ==> prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
                       mlcht_character complex_ring v (psi v) /\
                       psi v (-- &1) = Cx(&1) /\
                       (?a. coprime(a,&v) /\ ~(psi v a pow 4 = Cx(&1)))) /\
              z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                         (ring_module complex_ring) /\
              (!d. d IN group_carrier(unit_group(integer_mod_ring L))
                   ==> cohcarrier_diamond L H d z =
                       SND(cohcarrier_h1 L H (ring_module complex_ring))
                          (cproduct vp (\v. psi v d pow 2)) z)
              ==> ?f1 f2 n.
                      ~(n = 0) /\
                      f1 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                      f2 IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                      !x. x IN cohcarrier_gamma_h L H
                          ==> Cx(&n) * z x =
                              eperiod f1 x + cnj(eperiod f2 x)`,
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`L:num`; `H:int->bool`; `z:int^2^2->complex`]
      MLCHI_ES_RAW_BASE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f1:complex->complex` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f2:complex->complex` THEN
    STRIP_TAC THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[ARITH_EQ; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC
   [`L:num`; `H:int->bool`; `psi:num->int->complex`;
    `z:int^2^2->complex`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `z:int^2^2->complex`]
    MLCHI_PARABOLIC_HOMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  USE_THEN "ih" (MP_TAC o SPECL
   [`L * v:num`; `mlcht_units L v H`; `psi:num->int->complex`;
    `mlcht_twist complex_ring L v H ((psi:num->int->complex) v)
       (z:int^2^2->complex)`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[MULT_EQ_0];
      MATCH_MP_TAC MLCHT_UNITS_SUBGROUP THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:num` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `(w:num) divides L` THEN CONV_TAC NUMBER_RULE;
        DISCH_TAC THEN UNDISCH_TAC `~(w EXP 2 divides L)` THEN
        REWRITE_TAC[] THEN UNDISCH_TAC `w EXP 2 divides L * v` THEN
        SUBGOAL_THEN `coprime(w:num,v)` MP_TAC THENL
         [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[] THEN
          ASM_SMT_TAC[];
          ALL_TAC] THEN
        REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE;
        EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC MLCHT_TWIST_PARABOLIC THEN
      ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV];
      ALL_TAC] THEN
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`complex_ring`; `L:num`; `v:num`; `H:int->bool`;
      `\d:int. (psi:num->int->complex) v d pow 2 *
               cproduct s (\w. psi w d pow 2)`;
      `(psi:num->int->complex) v`; `z:int^2^2->complex`; `d:int`]
      MLCHT_F3_A_DIAMOND) THEN
    ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[COMPLEX_RING_DIV; COMPLEX_RING_POW] THEN
    SUBGOAL_THEN
     `(psi:num->int->complex) v (d rem &L) = psi v d /\
      cproduct s (\w. (psi:num->int->complex) w (d rem &L) pow 2) =
      cproduct s (\w. psi w d pow 2)`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC MLCHI_CHARACTER_REM_LEVEL THEN EXISTS_TAC `v:num` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC MLCHI_CHARACTER_REM_LEVEL THEN EXISTS_TAC `w:num` THEN
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`v:num`; `(psi:num->int->complex) v`; `d:int`]
      MLCHI_CHARACTER_NONZERO) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`L * v:num`; `d:int`] MLCHI_IN_UNITS) THEN
      ASM_REWRITE_TAC[MULT_EQ_0; GSYM INT_OF_NUM_MUL] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
      CONV_TAC INTEGER_RULE;
      ABBREV_TAC
       `pq = cproduct s (\w. (psi:num->int->complex) w d pow 2)` THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:complex->complex` (X_CHOOSE_THEN
    `h2:complex->complex` (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC MLCHI_ES_RAW_STEP THEN
  MAP_EVERY EXISTS_TAC
   [`v:num`; `(psi:num->int->complex) v`;
    `\d:int. (psi:num->int->complex) v d pow 2 *
             cproduct s (\w. psi w d pow 2)`;
    `h1:complex->complex`; `h2:complex->complex`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~((psi:num->int->complex) v a pow 4 = Cx(&1))` THEN
    ASM_REWRITE_TAC[COMPLEX_POW_ONE];
    MP_TAC(ISPECL [`L:num`; `v:num`; `s:num->bool`;
                   `psi:num->int->complex`] MLCHI_F4_CONDITION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[CPRODUCT_CLAUSES]]]);;

(* ========================================================================= *)
(* THEOREM C, structured form: chi = the product over a finite set vp of     *)
(* primes v || L of the squares of characters psi v modulo v (even, with     *)
(* psi v a pow 4 <> 1 for some a).                                           *)
(* ========================================================================= *)

let MLCHI_EICHLER_SHIMURA_TWISTS = prove
 (`!L (H:int->bool) (vp:num->bool) (psi:num->int->complex)
    (z:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        FINITE vp /\
        (!v. v IN vp
             ==> prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
                 mlcht_character complex_ring v (psi v) /\
                 psi v (-- &1) = Cx(&1) /\
                 (?a. coprime(a,&v) /\ ~(psi v a pow 4 = Cx(&1)))) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (cproduct vp (\v. psi v d pow 2)) z)
        ==> ?f f'. f IN cusp_forms_character (&2) L
                        (\n. if coprime(n,L)
                             then cproduct vp (\v. psi v (&n) pow 2)
                             else Cx(&0)) /\
                   f' IN cusp_forms_character (&2) L
                        (\n. cnj(if coprime(n,L)
                                 then cproduct vp (\v. psi v (&n) pow 2)
                                 else Cx(&0))) /\
                   !x. x IN cohcarrier_gamma_h L H
                       ==> z x = eperiod f x + cnj(eperiod f' x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `vp:num->bool` MLCHI_ES_RAW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`L:num`; `H:int->bool`; `psi:num->int->complex`;
    `z:int^2^2->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex` (X_CHOOSE_THEN
    `f2:complex->complex` (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`;
    `\n. if coprime(n,L)
         then cproduct vp (\v. (psi:num->int->complex) v (&n) pow 2)
         else Cx(&0)`;
    `z:int^2^2->complex`; `f1:complex->complex`; `f2:complex->complex`;
    `n:num`] MLCHI_ES_PROJECTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLCHI_DIRICHLET_CHARACTER_PRODUCT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`L:num`; `d:int`] MLCHI_IN_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int d):int = d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(num_of_int d,L)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[num_coprime]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* THEOREM C, canonical form. A Dirichlet character chi modulo L of odd      *)
(* order that is trivial on the residues = 1 modulo m, m a divisor of L all  *)
(* of whose primes divide L exactly once, is a product of squares of even    *)
(* characters psi v modulo the primes v of m (psi v = a power of the local   *)
(* component of chi at v, which the Chinese remainder theorem defines).      *)
(* ========================================================================= *)

let MLCHI_UNITS_CRT_NUM = prove
 (`!L v a.
        ~(L = 0) /\ prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
        coprime(a,&v)
        ==> ?u. coprime(u,L) /\ (&u:int == a) (mod &v) /\
                (&u:int == &1) (mod &(L DIV v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `a:int`] MLCHT_UNITS_CRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`L:num`; `e:int`] MLCHI_IN_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int e):int = e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  EXISTS_TAC `num_of_int e` THEN ASM_REWRITE_TAC[num_coprime]);;

(* The local component at a prime v || L: ps x = chi(e)^((n+1)/2) for e = x  *)
(* modulo v and e = 1 modulo L / v, so that ps^2 is the component of chi.    *)
let MLCHI_LOCAL_CHARACTER = prove
 (`!L (chi:num->complex) n v.
        ~(L = 0) /\ dirichlet_character L chi /\ ODD n /\
        (!d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        prime v /\ v divides L /\ ~(v EXP 2 divides L)
        ==> ?ps:int->complex.
              mlcht_character complex_ring v ps /\ ps(-- &1) = Cx(&1) /\
              (!x u. coprime(x,&v) /\ coprime(u,L) /\
                     (&u:int == x) (mod &v) /\
                     (&u:int == &1) (mod &(L DIV v))
                     ==> ps x pow 2 = chi u) /\
              (!x. coprime(x,&v) /\ ps x pow 4 = Cx(&1)
                   ==> ps x pow 2 = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (GEN `x:int`
   (SPECL [`L:num`; `v:num`; `x:int`] MLCHI_UNITS_CRT_NUM))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ee:int->num` (LABEL_TAC "ee")) THEN
  SUBGOAL_THEN
   `!x u. coprime(x,&v) /\ (&u:int == x) (mod &v) /\
          (&u:int == &1) (mod &(L DIV v))
          ==> (chi:num->complex) u = chi(ee x)`
  (LABEL_TAC "K") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHI_CHARACTER_CRT_CONG THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `v:num`] THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "ee" (MP_TAC o SPEC `x:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MAP_EVERY UNDISCH_TAC
     [`(&u:int == &1) (mod &(L DIV v))`; `(&u:int == x) (mod &v)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. coprime(x,&v)
        ==> ((chi:num->complex)(ee x) pow ((n + 1) DIV 2)) pow 2 =
            chi(ee x) /\
            chi(ee x) pow n = Cx(&1) /\ ~(chi(ee x) = Cx(&0))`
  (LABEL_TAC "F") THENL
   [X_GEN_TAC `x:int` THEN DISCH_TAC THEN
    USE_THEN "ee" (MP_TAC o SPEC `x:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLCHI_ODD_POW_HALF THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `\x:int. if coprime(x,&v)
            then (chi:num->complex)(ee x) pow ((n + 1) DIV 2)
            else Cx(&0)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[mlcht_character; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `x:int` THEN REWRITE_TAC[INT_COPRIME_LREM] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "K" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "ee" (MP_TAC o SPEC `x rem &v`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[INT_COPRIME_LREM]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MP_TAC(SPECL [`x:int`; `&v:int`] INT_REM_MOD_SELF) THEN
      CONV_TAC INTEGER_RULE;
      X_GEN_TAC `x:int` THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[COMPLEX_POW_EQ_0];
      MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN
      REWRITE_TAC[INT_COPRIME_LMUL] THEN
      ASM_CASES_TAC `coprime(x:int,&v)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
      ASM_CASES_TAC `coprime(y:int,&v)` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
      CONV_TAC SYM_CONV THEN USE_THEN "K" MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_COPRIME_LMUL] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "ee" (MP_TAC o SPEC `x:int`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
      USE_THEN "ee" (MP_TAC o SPEC `y:int`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE];
    SUBGOAL_THEN `coprime(-- &1:int,&v)` ASSUME_TAC THENL
     [CONV_TAC INTEGER_RULE; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(chi:num->complex)(ee(-- &1:int)) = Cx(&1)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MLCHI_ODD_POW_1 THEN EXISTS_TAC `n:num` THEN
      USE_THEN "F" (MP_TAC o SPEC `-- &1:int`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REWRITE_TAC[COMPLEX_POW_2] THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(MATCH_MP DIRICHLET_CHARACTER_MUL th)]) THEN
      TRANS_TAC EQ_TRANS `(chi:num->complex) 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLCHI_CHARACTER_CRT_CONG THEN
        MAP_EVERY EXISTS_TAC [`L:num`; `v:num`] THEN
        ASM_REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
        USE_THEN "ee" (MP_TAC o SPEC `-- &1:int`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC INTEGER_RULE;
        MATCH_MP_TAC DIRICHLET_CHARACTER_EQ_1 THEN EXISTS_TAC `L:num` THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[COMPLEX_POW_ONE]];
    MAP_EVERY X_GEN_TAC [`x:int`; `u:num`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "F" (MP_TAC o SPEC `x:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN CONV_TAC SYM_CONV THEN
    USE_THEN "K" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `x:int` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "F" (MP_TAC o SPEC `x:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_RING `(w:complex) pow 4 = (w pow 2) pow 2`] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC MLCHI_ODD_POW_1 THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[]]);;

(* The decomposition: vp = the primes v of m at which the component of chi   *)
(* is not trivial.                                                           *)
let MLCHI_CHARACTER_DECOMPOSITION = prove
 (`!L (chi:num->complex).
        ~(L = 0) /\ dirichlet_character L chi /\
        (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L /\
             (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
             (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1)))
        ==> ?vp (psi:num->int->complex).
              FINITE vp /\
              (!v. v IN vp
                   ==> prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
                       mlcht_character complex_ring v (psi v) /\
                       psi v (-- &1) = Cx(&1) /\
                       (?a. coprime(a,&v) /\ ~(psi v a pow 4 = Cx(&1)))) /\
              (!d. coprime(d,L)
                   ==> chi d = cproduct vp (\v. psi v (&d) pow 2))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (GEN `v:num`
   (SPECL [`L:num`; `chi:num->complex`; `n:num`; `v:num`]
     MLCHI_LOCAL_CHARACTER))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:num->int->complex` (LABEL_TAC "psi")) THEN
  ABBREV_TAC `pm = {v | prime v /\ v divides m}` THEN
  SUBGOAL_THEN `FINITE(pm:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "pm" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{d | d divides m}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `0 divides L` THEN ASM_REWRITE_TAC[DIVIDES_ZERO];
      SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!v. v IN pm ==> prime v /\ v divides L /\ ~(v EXP 2 divides L)`
  (LABEL_TAC "pm") THENL
   [EXPAND_TAC "pm" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `v:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`(v:num) divides m`; `(m:num) divides L`] THEN
      CONV_TAC NUMBER_RULE;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC
   `{v | v IN pm /\
         ?a. coprime(a,&v) /\
             ~((psi:num->int->complex) v a pow 4 = Cx(&1))}` THEN
  EXISTS_TAC `psi:num->int->complex` THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `pm:num->bool` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "pm" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "psi" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!v. v IN pm ==> coprime(&d:int,&v)` (LABEL_TAC "cop") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "pm" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    UNDISCH_TAC `coprime(d:num,L)` THEN
    REWRITE_TAC[GSYM num_coprime] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct pm (\v. (psi:num->int->complex) v (&d) pow 2)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CPRODUCT_SUPERSET THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `v:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    DISCH_THEN(LABEL_TAC "tr") THEN
    USE_THEN "pm" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "psi" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    CONJ_TAC THENL
     [USE_THEN "cop" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      USE_THEN "tr" MATCH_MP_TAC THEN USE_THEN "cop" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]]] THEN
  MP_TAC(REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] (GEN `v:num`
   (SPECL [`L:num`; `v:num`; `&d:int`] MLCHI_UNITS_CRT_NUM))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:num->num` (LABEL_TAC "uu")) THEN
  SUBGOAL_THEN
   `!v. v IN pm
        ==> coprime(uu v:num,L) /\ (&(uu v):int == &d) (mod &v) /\
            (&(uu v):int == &1) (mod &(L DIV v)) /\
            (psi:num->int->complex) v (&d) pow 2 = chi(uu v)`
  (LABEL_TAC "U") THENL
   [X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    USE_THEN "pm" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    USE_THEN "cop" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    USE_THEN "uu" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "psi" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `cproduct (pm:num->bool) (\v. (chi:num->complex)((uu:num->num) v))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "U" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]] THEN
  MP_TAC(ISPECL [`L:num`; `chi:num->complex`; `uu:num->num`; `pm:num->bool`]
    MLCHI_CHARACTER_NPRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MLCHI_CHARACTER_CONG_MODULUS THEN
  MAP_EVERY EXISTS_TAC [`L:num`; `m:num`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[COPRIME_NPRODUCT_EQ] THEN X_GEN_TAC `v:num` THEN
    DISCH_TAC THEN USE_THEN "U" (MP_TAC o SPEC `v:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONG_MOD_SQUAREFREE THEN CONJ_TAC THENL
   [REWRITE_TAC[SQUAREFREE_PRIME_DIVISOR] THEN X_GEN_TAC `w:num` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(w EXP 2 divides L)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[CONTRAPOS_THM] THEN UNDISCH_TAC `(m:num) divides L` THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  X_GEN_TAC `w:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(w:num) IN pm` ASSUME_TAC THENL
   [EXPAND_TAC "pm" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`uu:num->num`; `pm:num->bool`; `w:num`] NPRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(nproduct (pm DELETE w) uu == 1) (mod w)` MP_TAC THENL
   [SUBGOAL_THEN
     `(nproduct (pm DELETE w) uu == nproduct (pm DELETE w) (\x:num. 1))
      (mod w)`
    MP_TAC THENL [ALL_TAC; REWRITE_TAC[NPRODUCT_ONE]] THEN
    MATCH_MP_TAC CONG_NPRODUCT THEN ASM_REWRITE_TAC[FINITE_DELETE] THEN
    X_GEN_TAC `x:num` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
    USE_THEN "U" (MP_TAC o SPEC `x:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[GSYM num_congruent] THEN
    SUBGOAL_THEN `(w:num) divides (L DIV x)` MP_TAC THENL
     [MATCH_MP_TAC MLCHI_PRIME_DIVIDES_DIV THEN
      USE_THEN "pm" (MP_TAC o SPEC `x:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "pm" (MP_TAC o SPEC `w:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[];
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  USE_THEN "U" (MP_TAC o SPEC `w:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM num_congruent] THEN CONV_TAC NUMBER_RULE);;

(* ========================================================================= *)
(* THEOREM C, canonical form.                                                *)
(* ========================================================================= *)

let MLCHI_EICHLER_SHIMURA_CHARACTER = prove
 (`!L (H:int->bool) (chi:num->complex) (z:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L /\
             (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
             (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1))) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi(num_of_int d)) z)
        ==> ?f f'. f IN cusp_forms_character (&2) L chi /\
                   f' IN cusp_forms_character (&2) L (\n. cnj(chi n)) /\
                   !x. x IN cohcarrier_gamma_h L H
                       ==> z x = eperiod f x + cnj(eperiod f' x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "odd")
     (CONJUNCTS_THEN2 (LABEL_TAC "ram")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dia"))))))) THEN
  MP_TAC(SPECL [`L:num`; `chi:num->complex`]
    MLCHI_CHARACTER_DECOMPOSITION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vp:num->bool` (X_CHOOSE_THEN
   `psi:num->int->complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dec"))))) THEN
  SUBGOAL_THEN
   `!d. (if coprime(d,L)
         then cproduct vp (\v. (psi:num->int->complex) v (&d) pow 2)
         else Cx(&0)) = chi d`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:num` THEN COND_CASES_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "dec" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      CONV_TAC SYM_CONV THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`L:num`; `H:int->bool`; `vp:num->bool`; `psi:num->int->complex`;
    `z:int^2^2->complex`] MLCHI_EICHLER_SHIMURA_TWISTS) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`L:num`; `d:int`] MLCHI_IN_UNITS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(num_of_int d):int = d` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_OF_INT]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(num_of_int d,L)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[num_coprime]; ALL_TAC] THEN
  USE_THEN "dec" (MP_TAC o SPEC `num_of_int d`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* COROLLARY C1. The lifting lemma of the first section                      *)
(* (MLCHI_EIGENVECTOR_LIFT) is applied to the period map on the forms with a *)
(* character. First the facts about the classes and the period map that it   *)
(* needs.                                                                    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A class z <> 0 in the chi-part: chi is trivial on H (the diamonds of H    *)
(* fix every class of Gamma_H(L): COHCARRIER_DIAMOND_OF_MEM).                *)
(* ------------------------------------------------------------------------- *)

let MLCHI_CHARACTER_TRIVIAL_ON_H = prove
 (`!L (H:int->bool) (chi:num->complex) (z:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        z IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi(num_of_int d)) z)
        ==> !d. d IN H ==> chi(num_of_int d) = Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "dia"))))) THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `d IN group_carrier(unit_group(integer_mod_ring L))`
  ASSUME_TAC THENL [ASM_SMT_TAC[subgroup_of; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `L:num`; `H:int->bool`;
    `ring_additive_group complex_ring`; `ring_mul complex_ring`;
    `d:int`; `z:int^2^2->complex`] COHCARRIER_DIAMOND_OF_MEM) THEN
  ASM_REWRITE_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
  USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `L:num`; `H:int->bool`; `ring_module complex_ring`;
    `z:int^2^2->complex`] MLLIFT_H1_NONZERO_VALUE) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (ASSUME_TAC o REWRITE_RULE
     [ring_module; FST; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES]))) THEN
  DISCH_THEN(MP_TAC o C AP_THM `x:int^2^2`) THEN
  ASM_REWRITE_TAC[MLCHT_H1_OPS; RESTRICTION; COMPLEX_RING_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The period map on the cusp forms on Gamma_H(L), as elements of the module *)
(* of the cusp forms on Gamma_1(L): it is linear, and commutes with the      *)
(* operators T_m (m prime, not dividing L) and U_m (m dividing L).           *)
(* ------------------------------------------------------------------------- *)

let MLCHI_PERIOD_HOM_RESTRICTION = prove
 (`!G (h:complex->complex).
        G SUBSET group_carrier modular_group /\
        h holomorphic_on upper_halfplane
        ==> ml_period_hom G (RESTRICTION upper_halfplane h) =
            ml_period_hom G h`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ml_period_hom; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [SIMP_TAC[RESTRICTION]; ASM SET_TAC[]]);;

let MLCHI_PERIOD_HOM_MODULE = prove
 (`!L (H:int->bool) x y a.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        x IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
        y IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> ml_period_hom (cohcarrier_gamma_h L H) x IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
            ml_period_hom (cohcarrier_gamma_h L H)
              (group_mul
                (FST(cusp_forms_module (&2) (congruence_subgroup_1 L)))
                x y) =
            group_mul (FST(cohcarrier_h1 L H (ring_module complex_ring)))
              (ml_period_hom (cohcarrier_gamma_h L H) x)
              (ml_period_hom (cohcarrier_gamma_h L H) y) /\
            ml_period_hom (cohcarrier_gamma_h L H)
              (SND(cusp_forms_module (&2) (congruence_subgroup_1 L)) a x) =
            SND(cohcarrier_h1 L H (ring_module complex_ring)) a
              (ml_period_hom (cohcarrier_gamma_h L H) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H SUBSET group_carrier modular_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MLCHP_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MLCHP_PERIOD_HOM_IN_H1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[CUSP_FORMS_MODULE] THEN
    MP_TAC(ISPECL
     [`cohcarrier_gamma_h L H`;
      `\z:complex. (x:complex->complex) z + y z`]
     MLCHI_PERIOD_HOM_RESTRICTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`&2:int`; `cohcarrier_gamma_h L H`; `x:complex->complex`;
        `y:complex->complex`] CUSP_FORMS_ADD) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_CUSP_FORMS];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `Cx(&1)`; `Cx(&1)`; `x:complex->complex`;
      `y:complex->complex`] MLCHP_PERIOD_HOM_LINEAR) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MLLIFT_H1_OPS; ring_module; FST; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES];
    REWRITE_TAC[CUSP_FORMS_MODULE] THEN
    MP_TAC(ISPECL
     [`cohcarrier_gamma_h L H`; `\z:complex. a * (x:complex->complex) z`]
     MLCHI_PERIOD_HOM_RESTRICTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`&2:int`; `cohcarrier_gamma_h L H`; `a:complex`;
        `x:complex->complex`] CUSP_FORMS_CMUL) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_CUSP_FORMS];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`L:num`; `H:int->bool`; `a:complex`; `Cx(&0)`; `x:complex->complex`;
      `x:complex->complex`] MLCHP_PERIOD_HOM_LINEAR) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MLCHT_H1_OPS; COMPLEX_RING_CLAUSES]]);;

let MLCHI_PERIOD_HOM_HECKE_RESTRICTION = prove
 (`!L (H:int->bool) m x.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (prime m /\ ~(m divides L) \/ m divides L) /\
        x IN cusp_forms (&2) (cohcarrier_gamma_h L H)
        ==> ~(m = 0) /\
            ml_period_hom (cohcarrier_gamma_h L H)
              (RESTRICTION upper_halfplane
                 (hecke_operator_level L m (&2) x)) =
            cohcarrier_hecke_t L H m (ring_module complex_ring)
              (ml_period_hom (cohcarrier_gamma_h L H) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "m") ASSUME_TAC))) THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REMOVE_THEN "m" MP_TAC THEN
    ASM_REWRITE_TAC[PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `hecke_operator_level L m (&2) x IN
    cusp_forms (&2) (cohcarrier_gamma_h L H)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MLCHP_HECKE_OPERATOR_LEVEL_CUSP_FORMS_GAMMA_H THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`cohcarrier_gamma_h L H`; `hecke_operator_level L m (&2) x`]
   MLCHI_PERIOD_HOM_RESTRICTION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[MLCHP_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
      ASM_SMT_TAC[IN_CUSP_FORMS]];
    DISCH_THEN SUBST1_TAC] THEN
  REMOVE_THEN "m" DISJ_CASES_TAC THENL
   [MATCH_MP_TAC MLCHP_PERIOD_HOM_HECKE_T THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MLCHP_PERIOD_HOM_HECKE_U THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lifting lemma for the forms with character chi1 (trivial on H): if sw *)
(* and su are submodules of H^1 of Gamma_H(L) on which the operators T_m, m  *)
(* in ts, act as the scalars nu m modulo su, and the period class of some    *)
(* form with character chi1 lies in sw but not in su, then there is a form   *)
(* with character chi1, not zero, with T_m f = nu m f for all m in ts.       *)
(* ------------------------------------------------------------------------- *)

let MLCHI_EIGENFORM_OF_CLASS = prove
 (`!L (H:int->bool) (chi1:num->complex) (ts:num->bool) (nu:num->complex)
    (sw:(int^2^2->complex)->bool) (su:(int^2^2->complex)->bool).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (!d. d IN H ==> chi1(num_of_int d) = Cx(&1)) /\
        (!m. m IN ts ==> prime m /\ ~(m divides L) \/ m divides L) /\
        submodule complex_ring
          (cohcarrier_h1 L H (ring_module complex_ring)) sw /\
        submodule complex_ring
          (cohcarrier_h1 L H (ring_module complex_ring)) su /\
        su SUBSET sw /\
        (!m q. m IN ts /\ q IN sw
               ==> cohcarrier_hecke_t L H m (ring_module complex_ring) q IN
                   sw /\
                   group_div
                    (FST(cohcarrier_h1 L H (ring_module complex_ring)))
                    (cohcarrier_hecke_t L H m (ring_module complex_ring) q)
                    (SND(cohcarrier_h1 L H (ring_module complex_ring))
                        (nu m) q) IN su) /\
        (?f. f IN cusp_forms_character (&2) L chi1 /\
             ml_period_hom (cohcarrier_gamma_h L H) f IN sw /\
             ~(ml_period_hom (cohcarrier_gamma_h L H) f IN su))
        ==> ?f. f IN cusp_forms_character (&2) L chi1 /\
                ~(!w. w IN upper_halfplane ==> f w = Cx(&0)) /\
                !m w. m IN ts /\ w IN upper_halfplane
                      ==> hecke_operator_level L m (&2) f w = nu m * f w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 (LABEL_TAC "ts")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "st")
     (X_CHOOSE_THEN `f0:complex->complex` STRIP_ASSUME_TAC))))))))) THEN
  SUBGOAL_THEN `!m. m IN ts ==> ~(m = 0)` (LABEL_TAC "ts0") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H SUBSET group_carrier modular_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MLCHP_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC
   `s = {RESTRICTION upper_halfplane f | f |
         f IN cusp_forms_character (&2) L chi1}` THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> x IN cusp_forms_character (&2) L chi1 /\
            x IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
            x IN modular_forms (&2) (congruence_subgroup_1 L) /\
            x IN EXTENSIONAL upper_halfplane`
  (LABEL_TAC "s0") THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
      EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[RESTRICTION];
      DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
        EXISTS_TAC `chi1:num->complex` THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
        MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
        EXISTS_TAC `chi1:num->complex` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION upper_halfplane (f0:complex->complex) IN s /\
    ml_period_hom (cohcarrier_gamma_h L H)
      (RESTRICTION upper_halfplane f0) =
    ml_period_hom (cohcarrier_gamma_h L H) f0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `f0:complex->complex` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCHI_PERIOD_HOM_RESTRICTION THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`&2:int`; `L:num`; `chi1:num->complex`;
                     `f0:complex->complex`]
        CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_CUSP_FORMS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(cusp_forms_module (&2) (congruence_subgroup_1 L))`;
    `SND(cusp_forms_module (&2) (congruence_subgroup_1 L))`;
    `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
    `SND(cohcarrier_h1 L H (ring_module complex_ring))`;
    `ts:num->bool`;
    `\m f. RESTRICTION upper_halfplane (hecke_operator_level L m (&2) f)`;
    `\m. cohcarrier_hecke_t L H m (ring_module complex_ring)`;
    `nu:num->complex`;
    `ml_period_hom (cohcarrier_gamma_h L H)`;
    `s:(complex->complex)->bool`; `sw:(int^2^2->complex)->bool`;
    `su:(int^2^2->complex)->bool`] MLCHI_EIGENVECTOR_LIFT) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FIELD_COMPLEX_RING];
      REWRITE_TAC[MODULE_CUSP_FORMS_MODULE];
      MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
      MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_1 L`]
        CUSP_FORMS_MODULE_FINITE_DIMENSION) THEN
      ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
      ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE];
      EXPAND_TAC "s" THEN REWRITE_TAC[SUBMODULE_CUSP_FORMS_CHARACTER];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC MLCHP_PERIOD_HOM_IN_H1 THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`L:num`; `H:int->bool`; `x:complex->complex`;
                     `y:complex->complex`; `Cx(&0)`]
        MLCHI_PERIOD_HOM_MODULE) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`a:complex`; `x:complex->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`L:num`; `H:int->bool`; `x:complex->complex`;
                     `x:complex->complex`; `a:complex`]
        MLCHI_PERIOD_HOM_MODULE) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL_CUSP_FORMS THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`m:num`; `x:complex->complex`] THEN
      STRIP_TAC THEN CONJ_TAC THENL
       [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `hecke_operator_level L m (&2) x` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
        ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`L:num`; `H:int->bool`; `m:num`;
                       `x:complex->complex`]
          MLCHI_PERIOD_HOM_HECKE_RESTRICTION) THEN
        ASM_SIMP_TAC[]];
      USE_THEN "st" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`m:num`; `m':num`; `x:complex->complex`] THEN
      STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_RESTRICTION] THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_COMMUTE THEN ASM_SIMP_TAC[];
      EXISTS_TAC `RESTRICTION upper_halfplane (f0:complex->complex)` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
     (LABEL_TAC "ev")))) THEN
  REWRITE_TAC[CUSP_FORMS_MODULE] THEN DISCH_TAC THEN
  EXISTS_TAC `v:complex->complex` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    MAP_EVERY X_GEN_TAC [`m:num`; `w:complex`] THEN STRIP_TAC THEN
    USE_THEN "ev" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Complex conjugation of classes (the change of coefficients).              *)
(* ------------------------------------------------------------------------- *)

let MLCHI_COEFF_MAP_CNJ_CNJ = prove
 (`!M (H:int->bool) (p:int^2^2->complex).
        p IN EXTENSIONAL (cohcarrier_gamma_h M H)
        ==> cohcarrier_coeff_map M H cnj (cohcarrier_coeff_map M H cnj p) = p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
  EXISTS_TAC `cohcarrier_gamma_h M H` THEN
  ASM_REWRITE_TAC[cohcarrier_coeff_map; RESTRICTION_IN_EXTENSIONAL] THEN
  SIMP_TAC[RESTRICTION; o_THM; CNJ_CNJ]);;

let MLCHI_CHARACTER_RESTRICTIONS = prove
 (`!L (H:int->bool) (chi1:num->complex).
        (!d. d IN H ==> chi1(num_of_int d) = Cx(&1))
        ==> !x. x IN {RESTRICTION upper_halfplane f | f |
                      f IN cusp_forms_character (&2) L chi1}
                ==> x IN cusp_forms_character (&2) L chi1 /\
                    x IN cusp_forms (&2) (cohcarrier_gamma_h L H) /\
                    x IN modular_forms (&2) (congruence_subgroup_1 L) /\
                    x IN EXTENSIONAL upper_halfplane`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q /\ r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_EQ THEN
    EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[RESTRICTION];
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
      EXISTS_TAC `chi1:num->complex` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
      MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
      EXISTS_TAC `chi1:num->complex` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The conjugates of the period classes of the forms with character chi2     *)
(* (trivial on H) are a submodule of H^1 of Gamma_H(L), which the operators  *)
(* T_m (m prime, not dividing L) and U_m (m dividing L) preserve.            *)
(* ------------------------------------------------------------------------- *)

let MLCHI_CONJ_PERIOD_CLASSES = prove
 (`!L (H:int->bool) (chi2:num->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (!d. d IN H ==> chi2(num_of_int d) = Cx(&1))
        ==> submodule complex_ring
              (cohcarrier_h1 L H (ring_module complex_ring))
              (IMAGE (\x. cohcarrier_coeff_map L H cnj
                            (ml_period_hom (cohcarrier_gamma_h L H) x))
                     {RESTRICTION upper_halfplane f | f |
                      f IN cusp_forms_character (&2) L chi2}) /\
            (!m p. (prime m /\ ~(m divides L) \/ m divides L) /\
                   p IN IMAGE
                         (\x. cohcarrier_coeff_map L H cnj
                               (ml_period_hom (cohcarrier_gamma_h L H) x))
                         {RESTRICTION upper_halfplane f | f |
                          f IN cusp_forms_character (&2) L chi2}
                   ==> cohcarrier_hecke_t L H m (ring_module complex_ring)
                         p IN
                       IMAGE
                        (\x. cohcarrier_coeff_map L H cnj
                              (ml_period_hom (cohcarrier_gamma_h L H) x))
                        {RESTRICTION upper_halfplane f | f |
                         f IN cusp_forms_character (&2) L chi2})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `chi2:num->complex`]
    MLCHI_CHARACTER_RESTRICTIONS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `s = {RESTRICTION upper_halfplane f | f |
         f IN cusp_forms_character (&2) L chi2}` THEN
  DISCH_THEN(LABEL_TAC "s0") THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> ml_period_hom (cohcarrier_gamma_h L H) x IN
            group_carrier
             (FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  (LABEL_TAC "c0") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHP_PERIOD_HOM_IN_H1 THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`;
      `FST(cusp_forms_module (&2) (congruence_subgroup_1 L))`;
      `SND(cusp_forms_module (&2) (congruence_subgroup_1 L))`;
      `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
      `SND(cohcarrier_h1 L H (ring_module complex_ring))`;
      `\x. cohcarrier_coeff_map L H cnj
             (ml_period_hom (cohcarrier_gamma_h L H) x)`;
      `cnj`; `s:(complex->complex)->bool`]
     MLCHI_SUBMODULE_SEMILINEAR_IMAGE) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[MODULE_CUSP_FORMS_MODULE];
      ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE];
      EXPAND_TAC "s" THEN REWRITE_TAC[SUBMODULE_CUSP_FORMS_CHARACTER];
      X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [`complex_ring`; `complex_ring`]
        MLLIFT_COEFF_MAP_IN_H1) THEN
      EXISTS_TAC `ring_module complex_ring` THEN
      ASM_SIMP_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM];
      MAP_EVERY X_GEN_TAC [`x:complex->complex`; `y:complex->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`L:num`; `H:int->bool`; `x:complex->complex`;
                     `y:complex->complex`; `Cx(&0)`]
        MLCHI_PERIOD_HOM_MODULE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
      MP_TAC(ISPECL
       [`complex_ring`; `complex_ring`; `L:num`; `H:int->bool`;
        `ring_module complex_ring`; `ring_module complex_ring`; `cnj`]
       MLLIFT_COEFF_MAP_GROUP_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM] THEN
      DISCH_THEN(MATCH_MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_MUL) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; CNJ_CNJ];
      MAP_EVERY X_GEN_TAC [`a:complex`; `x:complex->complex`] THEN
      STRIP_TAC THEN
      MP_TAC(ISPECL [`L:num`; `H:int->bool`; `x:complex->complex`;
                     `x:complex->complex`; `a:complex`]
        MLCHI_PERIOD_HOM_MODULE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2) THEN
      MATCH_MP_TAC(ISPEC `complex_ring` MLLIFT_COEFF_MAP_SMUL) THEN
      ASM_SIMP_TAC[MODULE_RING_MODULE] THEN
      REWRITE_TAC[ring_module; SND; COMPLEX_RING_CLAUSES; CNJ_MUL]];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:complex->complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `m:num`; `x:complex->complex`]
    MLCHI_PERIOD_HOM_HECKE_RESTRICTION) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC
   `RESTRICTION upper_halfplane (hecke_operator_level L m (&2) x)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL [`complex_ring`; `complex_ring`]
      MLLIFT_COEFF_MAP_HECKE_T) THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM];
    EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `hecke_operator_level L m (&2) x` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Step A of Corollary C1, first case: z = ES(h1) + cnj ES(h2) is not a      *)
(* conjugate period class. The lifting lemma with su = the conjugate period  *)
(* classes and sw = the span of z and su.                                    *)
(* ------------------------------------------------------------------------- *)

let MLCHI_EIGENFORM_CASE_1 = prove
 (`!L (H:int->bool) (chi:num->complex) (ts:num->bool)
    (z:int^2^2->complex) (c:num->complex) h1 h2.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (!d. d IN H ==> chi(num_of_int d) = Cx(&1)) /\
        (!m. m IN ts ==> prime m /\ ~(m divides L) \/ m divides L) /\
        z IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
        (!m. m IN ts
             ==> cohcarrier_hecke_t L H m (ring_module complex_ring) z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring)) (c m) z) /\
        h1 IN cusp_forms_character (&2) L chi /\
        h2 IN cusp_forms_character (&2) L (\n. cnj(chi n)) /\
        (!x. x IN cohcarrier_gamma_h L H
             ==> z x = eperiod h1 x + cnj(eperiod h2 x)) /\
        ~(z IN IMAGE (\x. cohcarrier_coeff_map L H cnj
                            (ml_period_hom (cohcarrier_gamma_h L H) x))
                     {RESTRICTION upper_halfplane f | f |
                      f IN cusp_forms_character (&2) L (\n. cnj(chi n))})
        ==> ?f. f IN cusp_forms_character (&2) L chi /\
                ~(!w. w IN upper_halfplane ==> f w = Cx(&0)) /\
                !m w. m IN ts /\ w IN upper_halfplane
                      ==> hecke_operator_level L m (&2) f w = c m * f w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 (LABEL_TAC "ts")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "eig")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "rel") MP_TAC))))))))) THEN
  SUBGOAL_THEN `!m. m IN ts ==> ~(m = 0)` (LABEL_TAC "ts0") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN H
        ==> (\n. cnj((chi:num->complex) n)) (num_of_int d) = Cx(&1)`
  (LABEL_TAC "ker2") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CNJ_CX]; ALL_TAC] THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H SUBSET group_carrier modular_group /\
    (h2:complex->complex) holomorphic_on upper_halfplane /\
    ml_period_hom (cohcarrier_gamma_h L H) h1 IN
    group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[MLCHP_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
      MP_TAC(ISPECL [`&2:int`; `L:num`; `\n. cnj((chi:num->complex) n)`;
                     `h2:complex->complex`]
        CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_CUSP_FORMS];
      MATCH_MP_TAC MLCHP_PERIOD_HOM_IN_H1 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
      EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `\n. cnj((chi:num->complex) n)`]
    MLCHI_CONJ_PERIOD_CLASSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `bs = IMAGE (\x. cohcarrier_coeff_map L H cnj
                      (ml_period_hom (cohcarrier_gamma_h L H) x))
               {RESTRICTION upper_halfplane f | f |
                f IN cusp_forms_character (&2) L
                      (\n. cnj((chi:num->complex) n))}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bst")) THEN DISCH_TAC THEN
  ABBREV_TAC
   `b = cohcarrier_coeff_map L H cnj
          (ml_period_hom (cohcarrier_gamma_h L H) h2)` THEN
  SUBGOAL_THEN `(b:int^2^2->complex) IN bs` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["b"; "bs"] THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `RESTRICTION upper_halfplane (h2:complex->complex)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC MLCHI_PERIOD_HOM_RESTRICTION THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `h2:complex->complex` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul (FST(cohcarrier_h1 L H (ring_module complex_ring)))
              (ml_period_hom (cohcarrier_gamma_h L H) h1) b =
    (z:int^2^2->complex)`
  (LABEL_TAC "zeq") THENL
   [REWRITE_TAC[MLLIFT_H1_OPS; ring_module; FST; RING_ADDITIVE_GROUP;
                COMPLEX_RING_CLAUSES] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `cohcarrier_gamma_h L H` THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`;
                     `z:int^2^2->complex`] MLCHT_IN_H1) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
      REWRITE_TAC[RESTRICTION; ml_period_hom; cohcarrier_coeff_map;
                  o_THM] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
    `SND(cohcarrier_h1 L H (ring_module complex_ring))`; `ts:num->bool`;
    `\m. cohcarrier_hecke_t L H m (ring_module complex_ring)`;
    `c:num->complex`; `z:int^2^2->complex`;
    `bs:(int^2^2->complex)->bool`] MLCHI_SPAN_EIGEN) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MLLIFT_HECKE_T_HOMOMORPHISM THEN ASM_SIMP_TAC[];
        USE_THEN "eig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `p:int^2^2->complex` THEN DISCH_TAC THEN
        USE_THEN "bst" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sw = module_span complex_ring
          (cohcarrier_h1 L H (ring_module complex_ring))
          ((z:int^2^2->complex) INSERT bs)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st")))) THEN
  SUBGOAL_THEN
   `(b:int^2^2->complex) IN sw /\
    sw subgroup_of FST(cohcarrier_h1 L H (ring_module complex_ring)) /\
    bs subgroup_of FST(cohcarrier_h1 L H (ring_module complex_ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBMODULE_GEN; SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `chi:num->complex`; `ts:num->bool`;
    `c:num->complex`; `sw:(int^2^2->complex)->bool`;
    `bs:(int^2^2->complex)->bool`] MLCHI_EIGENFORM_OF_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `h1:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`FST(cohcarrier_h1 L H (ring_module complex_ring))`;
      `sw:(int^2^2->complex)->bool`;
      `ml_period_hom (cohcarrier_gamma_h L H) h1`;
      `b:int^2^2->complex`] IN_SUBGROUP_MUL_CANCEL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`FST(cohcarrier_h1 L H (ring_module complex_ring))`;
        `sw:(int^2^2->complex)->bool`] SUBGROUP_OF_IMP_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[]];
    DISCH_TAC THEN UNDISCH_TAC `~((z:int^2^2->complex) IN bs)` THEN
    REWRITE_TAC[] THEN USE_THEN "zeq" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Step A, second case: z = cnj ES(x2) is a conjugate period class. Then     *)
(* y = cnj z = ES(x2) is an eigenclass with the eigenvalues cnj(c m), and    *)
(* the lifting lemma with su = 0, sw = the span of y gives a form with the   *)
(* character chi2 and the eigenvalues cnj(c m).                              *)
(* ------------------------------------------------------------------------- *)

let MLCHI_EIGENFORM_CASE_2 = prove
 (`!L (H:int->bool) (chi2:num->complex) (ts:num->bool)
    (z:int^2^2->complex) (c:num->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (!d. d IN H ==> chi2(num_of_int d) = Cx(&1)) /\
        (!m. m IN ts ==> prime m /\ ~(m divides L) \/ m divides L) /\
        z IN group_carrier
              (FST(cohcarrier_h1 L H (ring_module complex_ring))) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))) /\
        (!m. m IN ts
             ==> cohcarrier_hecke_t L H m (ring_module complex_ring) z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring)) (c m) z) /\
        z IN IMAGE (\x. cohcarrier_coeff_map L H cnj
                          (ml_period_hom (cohcarrier_gamma_h L H) x))
                   {RESTRICTION upper_halfplane f | f |
                    f IN cusp_forms_character (&2) L chi2}
        ==> ?f. f IN cusp_forms_character (&2) L chi2 /\
                ~(!w. w IN upper_halfplane ==> f w = Cx(&0)) /\
                !m w. m IN ts /\ w IN upper_halfplane
                      ==> hecke_operator_level L m (&2) f w =
                          cnj(c m) * f w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ker") (CONJUNCTS_THEN2 (LABEL_TAC "ts")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eig") MP_TAC))))))) THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x2:complex->complex`
   (CONJUNCTS_THEN2 (LABEL_TAC "zx") ASSUME_TAC)) THEN
  SUBGOAL_THEN `!m. m IN ts ==> ~(m = 0)` (LABEL_TAC "ts0") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `chi2:num->complex`]
    MLCHI_CHARACTER_RESTRICTIONS) THEN
  ANTS_TAC THENL [USE_THEN "ker" ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x2:complex->complex`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN STRIP_TAC THEN
  ABBREV_TAC `y = ml_period_hom (cohcarrier_gamma_h L H) x2` THEN
  SUBGOAL_THEN
   `(y:int^2^2->complex) IN
    group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC MLCHP_PERIOD_HOM_IN_H1 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `cohcarrier_coeff_map L H cnj (z:int^2^2->complex) = y`
  (LABEL_TAC "yz") THENL
   [USE_THEN "zx" SUBST1_TAC THEN MATCH_MP_TAC MLCHI_COEFF_MAP_CNJ_CNJ THEN
    MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`;
                   `y:int^2^2->complex`] MLCHT_IN_H1) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REMOVE_THEN "zx" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!m. m IN ts
        ==> cohcarrier_hecke_t L H m (ring_module complex_ring)
              (y:int^2^2->complex) =
            SND(cohcarrier_h1 L H (ring_module complex_ring)) (cnj(c m)) y`
  (LABEL_TAC "yeig") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "yz" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPECL [`complex_ring`; `complex_ring`]
      MLLIFT_EIGEN_ASCENT) THEN
    MAP_EVERY EXISTS_TAC
     [`ring_module complex_ring`; `(c:num->complex) m`] THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM] THEN
    REWRITE_TAC[ring_module; SND; COMPLEX_RING_CLAUSES; CNJ_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~((y:int^2^2->complex) =
      group_id(FST(cohcarrier_h1 L H (ring_module complex_ring))))`
  ASSUME_TAC THENL
   [USE_THEN "yz" (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ISPEC `complex_ring` MLLIFT_COEFF_MAP_NONZERO) THEN
    EXISTS_TAC `ring_module complex_ring` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; MLCHI_CNJ_GROUP_HOMOMORPHISM;
                    CNJ_INJ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule complex_ring (cohcarrier_h1 L H (ring_module complex_ring))
      {group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`complex_ring`; `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
      `SND(cohcarrier_h1 L H (ring_module complex_ring))`]
     SUBMODULE_TRIVIAL) THEN
    REWRITE_TAC[PAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cohcarrier_h1 L H (ring_module complex_ring))`;
    `SND(cohcarrier_h1 L H (ring_module complex_ring))`; `ts:num->bool`;
    `\m. cohcarrier_hecke_t L H m (ring_module complex_ring)`;
    `\m. cnj((c:num->complex) m)`; `y:int^2^2->complex`;
    `{group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))}`]
   MLCHI_SPAN_EIGEN) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC MLLIFT_HECKE_T_HOMOMORPHISM THEN ASM_SIMP_TAC[];
        USE_THEN "yeig" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_SING] THEN X_GEN_TAC `p:int^2^2->complex` THEN
        DISCH_THEN SUBST1_TAC THEN
        MP_TAC(ISPECL [`complex_ring`; `L:num`; `H:int->bool`; `m:num`]
          MLLIFT_HECKE_T_HOMOMORPHISM) THEN
        ASM_SIMP_TAC[] THEN
        REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; group_homomorphism] THEN
        SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC
   `sw = module_span complex_ring
          (cohcarrier_h1 L H (ring_module complex_ring))
          ((y:int^2^2->complex) INSERT
           {group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))})`
  THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "st")))) THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `chi2:num->complex`; `ts:num->bool`;
    `\m. cnj((c:num->complex) m)`; `sw:(int^2^2->complex)->bool`;
    `{group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))}`]
   MLCHI_EIGENFORM_OF_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `x2:complex->complex` THEN ASM_REWRITE_TAC[IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Step A assembled: a nonzero parabolic class in the chi-part that is an    *)
(* eigenclass of the T_m, m in ts, gives a form f <> 0 with character chi    *)
(* and T_m f = c m f for m in ts.                                            *)
(* ------------------------------------------------------------------------- *)

let MLCHI_EIGENFORM_CHI = prove
 (`!L (H:int->bool) (chi:num->complex) (ts:num->bool)
    (z:int^2^2->complex) (c:num->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L /\
             (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
             (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1))) /\
        (!m. m IN ts ==> prime m /\ ~(m divides L) \/ m divides L) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi(num_of_int d)) z) /\
        (!m. m IN ts
             ==> cohcarrier_hecke_t L H m (ring_module complex_ring) z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring)) (c m) z)
        ==> ?f. f IN cusp_forms_character (&2) L chi /\
                ~(!w. w IN upper_halfplane ==> f w = Cx(&0)) /\
                !m w. m IN ts /\ w IN upper_halfplane
                      ==> hecke_operator_level L m (&2) f w = c m * f w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "odd")
   (CONJUNCTS_THEN2 (LABEL_TAC "ram") (CONJUNCTS_THEN2 (LABEL_TAC "ts")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dia") (LABEL_TAC "eig")))))))))) THEN
  SUBGOAL_THEN `!m. m IN ts ==> ~(m = 0)` (LABEL_TAC "ts0") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z IN group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `H:int->bool`; `z:int^2^2->complex`]
      MLCHI_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `chi:num->complex`;
                 `z:int^2^2->complex`] MLCHI_CHARACTER_TRIVIAL_ON_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ker")] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `chi:num->complex`;
                 `z:int^2^2->complex`] MLCHI_EICHLER_SHIMURA_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:complex->complex` (X_CHOOSE_THEN
   `h2:complex->complex` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC
   `(z:int^2^2->complex) IN
    IMAGE (\x. cohcarrier_coeff_map L H cnj
                 (ml_period_hom (cohcarrier_gamma_h L H) x))
          {RESTRICTION upper_halfplane f | f |
           f IN cusp_forms_character (&2) L
                 (\n. cnj((chi:num->complex) n))}`
  THENL
   [ALL_TAC;
    MATCH_MP_TAC MLCHI_EIGENFORM_CASE_1 THEN
    MAP_EVERY EXISTS_TAC
     [`H:int->bool`; `z:int^2^2->complex`; `h1:complex->complex`;
      `h2:complex->complex`] THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `\n. cnj((chi:num->complex) n)`; `ts:num->bool`;
    `z:int^2^2->complex`; `c:num->complex`] MLCHI_EIGENFORM_CASE_2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CNJ_CX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f2:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ev2")))) THEN
  EXISTS_TAC `\w. cnj((f2:complex->complex)(--cnj w))` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`&2:int`; `L:num`; `\n. cnj((chi:num->complex) n)`;
      `f2:complex->complex`] CUSP_FORMS_CHARACTER_CNJ) THEN
    ASM_REWRITE_TAC[CNJ_CNJ; ETA_AX];
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `--cnj w`) THEN
    UNDISCH_TAC `w IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_CNJ; REAL_NEG_NEG; CNJ_NEG;
                CNJ_CNJ; COMPLEX_NEG_NEG; CNJ_EQ_CX] THEN
    SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`m:num`; `w:complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`L:num`; `\n. cnj((chi:num->complex) n)`; `m:num`;
      `f2:complex->complex`; `cnj((c:num->complex) m)`]
     MLCHI_HECKE_EIGEN_CNJ) THEN
    ASM_SIMP_TAC[DIRICHLET_CHARACTER_CNJ; CNJ_CNJ] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The bridge to the notion of an eigenform with character: a normalized     *)
(* form with character that is an eigenfunction of all hecke_operator_level  *)
(* N n (&k), n other than 0, is a gamma1_eigenform_with. This is             *)
(* MF_BRIDGE_GAMMA1_EIGENFORM_WITH_OF_EIGENFUNCTION of                       *)
(* FLT/rds_integral.ml, with its proof, repeated here because that           *)
(* file is not among the files that this one loads.                          *)
(* ------------------------------------------------------------------------- *)

let MLCHI_GAMMA1_EIGENFORM_WITH_OF_EIGENFUNCTION = prove
 (`!N k (chi:num->complex) (f:complex->complex).
        ~(N = 0) /\ 1 <= k /\ dirichlet_character N chi /\
        f IN cusp_forms_character (&k) N chi /\
        qcoefficient (&1) f 1 = Cx(&1) /\
        (!n. ~(n = 0)
             ==> ?c. !z. z IN upper_halfplane
                         ==> hecke_operator_level N n (&k) f z = c * f z)
        ==> gamma1_eigenform_with N k chi f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `cusp_form_char k N chi f` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[cusp_form_char]; ALL_TAC] THEN
  SUBGOAL_THEN `heckerel chi k (qcoefficient (&1) f)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`N:num`; `k:num`; `chi:num->complex`; `f:complex->complex`]
      MF_BRIDGE_HECKEREL_EIGENFORM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) f 0 = Cx(&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORM_CHAR_QCOEFF_0 THEN
    MAP_EVERY EXISTS_TAC [`k:num`; `N:num`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`chi:num->complex`; `k:num`; `qcoefficient (&1) f`]
    HECKEREL_PRIME_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pm") THEN
  REWRITE_TAC[gamma1_eigenform_with] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN USE_THEN "pm" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    MAP_EVERY X_GEN_TAC [`l:num`; `n:num`] THEN STRIP_TAC THEN
    USE_THEN "pm" (MP_TAC o SPECL [`l:num`; `n:num`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(chi:num->complex) l = Cx(&0)` SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_0 th]) THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ];
      REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_RID]];
    ASM_SIMP_TAC[GAMMA1_HAS_NEBENTYPUS_IFF_CHAR]]);;

(* ------------------------------------------------------------------------- *)
(* Step B of Corollary C1: the eigenspace of the T_m, m in ts, with the      *)
(* eigenvalues c m in the forms with character chi contains a common         *)
(* eigenfunction of all T_n, n other than 0 (the T_n commute and preserve    *)
(* the eigenspace: the library's common eigenvector theorem over C).         *)
(* ------------------------------------------------------------------------- *)

let MLCHI_COMMON_EIGENFORM = prove
 (`!L (chi:num->complex) (ts:num->bool) (c:num->complex) f.
        ~(L = 0) /\ (!m. m IN ts ==> ~(m = 0)) /\
        f IN cusp_forms_character (&2) L chi /\
        ~(!w. w IN upper_halfplane ==> f w = Cx(&0)) /\
        (!m w. m IN ts /\ w IN upper_halfplane
               ==> hecke_operator_level L m (&2) f w = c m * f w)
        ==> ?v. v IN cusp_forms_character (&2) L chi /\
                ~(!w. w IN upper_halfplane ==> v w = Cx(&0)) /\
                (!n. ~(n = 0)
                     ==> ?a. !w. w IN upper_halfplane
                                 ==> hecke_operator_level L n (&2) v w =
                                     a * v w) /\
                (!m w. m IN ts /\ w IN upper_halfplane
                       ==> hecke_operator_level L m (&2) v w = c m * v w)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ts0")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "ef"))))) THEN
  MP_TAC(ISPECL [`L:num`; `{}:int->bool`; `chi:num->complex`]
    MLCHI_CHARACTER_RESTRICTIONS) THEN
  REWRITE_TAC[NOT_IN_EMPTY] THEN
  ABBREV_TAC
   `s = {RESTRICTION upper_halfplane f | f |
         f IN cusp_forms_character (&2) L chi}` THEN
  DISCH_THEN(LABEL_TAC "s0") THEN
  MP_TAC(ISPECL
   [`complex_ring`;
    `FST(cusp_forms_module (&2) (congruence_subgroup_1 L))`;
    `SND(cusp_forms_module (&2) (congruence_subgroup_1 L))`;
    `ts:num->bool`;
    `\m (x:complex->complex).
        RESTRICTION upper_halfplane (hecke_operator_level L m (&2) x)`;
    `c:num->complex`; `s:(complex->complex)->bool`]
   MLCHI_EIGENSPACE_SUBMODULE) THEN
  REWRITE_TAC[PAIR] THEN ANTS_TAC THENL
   [REWRITE_TAC[MODULE_CUSP_FORMS_MODULE] THEN CONJ_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[SUBMODULE_CUSP_FORMS_CHARACTER];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      MATCH_MP_TAC MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL_CUSP_FORMS THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `u = {x | x IN s /\
             !m. m IN ts
                 ==> RESTRICTION upper_halfplane
                       (hecke_operator_level L m (&2) x) =
                     SND(cusp_forms_module (&2) (congruence_subgroup_1 L))
                        (c m) x}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `RESTRICTION upper_halfplane (f:complex->complex) IN u`
  ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      EXISTS_TAC `f:complex->complex` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_RESTRICTION; RESTRICTION]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(RESTRICTION upper_halfplane (f:complex->complex) =
      group_id(FST(cusp_forms_module (&2) (congruence_subgroup_1 L))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `cusp_forms_module (&2) (congruence_subgroup_1 L)`;
    `{(\x:complex->complex.
         RESTRICTION upper_halfplane (hecke_operator_level L n (&2) x)) |
      n | ~(n = 0)}`;
    `u:(complex->complex)->bool`]
   MODULE_ENDOMORPHISMS_COMMON_EIGENVECTOR_SUBMODULE) THEN
  ASM_REWRITE_TAC[ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING;
                  MODULE_CUSP_FORMS_MODULE] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_FREE_MODULE_IMP_FINITELY_GENERATED THEN
      MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_1 L`]
        CUSP_FORMS_MODULE_FINITE_DIMENSION) THEN
      ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_1;
                   FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_1];
      DISCH_THEN(MP_TAC o SPEC
        `RESTRICTION upper_halfplane (f:complex->complex)` o
        GEN_REWRITE_RULE I [EXTENSION]) THEN
      ASM_REWRITE_TAC[IN_SING];
      REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC MODULE_HOMOMORPHISM_HECKE_OPERATOR_LEVEL_CUSP_FORMS THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `x:complex->complex` THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "xe")) THEN
      CONJ_TAC THENL
       [EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        EXISTS_TAC `hecke_operator_level L n (&2) x` THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC HECKE_OPERATOR_LEVEL_CUSP_FORMS_CHARACTER THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN
      USE_THEN "xe" (MP_TAC o SPEC `m:num`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
      DISCH_TAC THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_RESTRICTION; RESTRICTION] THEN
      TRANS_TAC EQ_TRANS
       `hecke_operator_level L n (&2) (hecke_operator_level L m (&2) x) w`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_COMMUTE THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      TRANS_TAC EQ_TRANS
       `hecke_operator_level L n (&2)
          (\z. c (m:num) * (x:complex->complex) z) w`
      THEN CONJ_TAC THENL
       [MATCH_MP_TAC HECKE_OPERATOR_LEVEL_EQ THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL]];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      X_GEN_TAC `n':num` THEN DISCH_TAC THEN
      X_GEN_TAC `x:complex->complex` THEN EXPAND_TAC "u" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_RESTRICTION] THEN
      MATCH_MP_TAC HECKE_OPERATOR_LEVEL_COMMUTE THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex->complex`
   (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "all")))) THEN
  REWRITE_TAC[CUSP_FORMS_MODULE] THEN DISCH_TAC THEN
  EXPAND_TAC "u" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ve")) THEN
  EXISTS_TAC `v:complex->complex` THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EXTENSIONAL_EQ THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; RESTRICTION];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    USE_THEN "all" (MP_TAC o SPEC
     `\x:complex->complex.
        RESTRICTION upper_halfplane (hecke_operator_level L n (&2) x)`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:complex` THEN SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`m:num`; `w:complex`] THEN STRIP_TAC THEN
    USE_THEN "ve" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Normalization: a common eigenfunction v <> 0 of all T_n has a_1(v) <> 0;  *)
(* f = v / a_1(v) is an eigenform in the sense of gamma1_eigenform_with, and *)
(* its coefficient a_m(f) is the eigenvalue of T_m.                          *)
(* ------------------------------------------------------------------------- *)

let MLCHI_NORMALIZED_EIGENFORM = prove
 (`!L (chi:num->complex) (ts:num->bool) (c:num->complex) v.
        ~(L = 0) /\ dirichlet_character L chi /\
        (!m. m IN ts ==> ~(m = 0)) /\
        v IN cusp_forms_character (&2) L chi /\
        ~(!w. w IN upper_halfplane ==> v w = Cx(&0)) /\
        (!n. ~(n = 0)
             ==> ?a. !w. w IN upper_halfplane
                         ==> hecke_operator_level L n (&2) v w = a * v w) /\
        (!m w. m IN ts /\ w IN upper_halfplane
               ==> hecke_operator_level L m (&2) v w = c m * v w)
        ==> ?f. gamma1_eigenform_with L 2 chi f /\
                !m. m IN ts ==> qcoefficient (&1) f m = c m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "ts0") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `lam:num->complex` (LABEL_TAC "lam") o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])
     (LABEL_TAC "ev"))))))) THEN
  SUBGOAL_THEN
   `v IN cusp_forms (&2) (congruence_subgroup_1 L) /\
    v IN modular_forms (&2) (congruence_subgroup_1 L)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    REWRITE_TAC[CUSP_FORMS_IMP_MODULAR_FORMS] THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(qcoefficient (&1) (v:complex->complex) 1 = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`L:num`; `&2:int`; `v:complex->complex`;
                   `lam:num->complex`]
      HECKE_EIGENFUNCTION_LEVEL_QCOEFFICIENT_EQ_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`&2:int`; `congruence_subgroup_1 L`;
                   `v:complex->complex`] CUSP_FORMS_QCOEFFICIENT_0) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `a1 = qcoefficient (&1) (v:complex->complex) 1` THEN
  SUBGOAL_THEN
   `(\z. inv a1 * (v:complex->complex) z) IN
    cusp_forms_character (&2) L chi`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CHARACTER_CMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. inv a1 * (v:complex->complex) z) IN
    modular_forms (&2) (congruence_subgroup_1 L)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN
    MATCH_MP_TAC CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS THEN
    EXISTS_TAC `chi:num->complex` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n w. ~(n = 0) /\ w IN upper_halfplane
          ==> hecke_operator_level L n (&2)
                (\z. inv a1 * (v:complex->complex) z) w =
              lam n * (inv a1 * v w)`
  (LABEL_TAC "ev1") THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HECKE_OPERATOR_LEVEL_CMUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (\z. inv a1 * (v:complex->complex) z) 1 = Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&2:int`; `congruence_subgroup_1 L`; `inv a1:complex`;
      `v:complex->complex`; `1`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC COMPLEX_MUL_LINV THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN ts
        ==> qcoefficient (&1) (\z. inv a1 * (v:complex->complex) z) m = c m`
  (LABEL_TAC "cf") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:num`; `m:num`; `&2:int`; `\z. inv a1 * (v:complex->complex) z`]
     QCOEFFICIENT_HECKE_OPERATOR_LEVEL_AT_1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1)
        (\z. c (m:num) * (\z. inv a1 * (v:complex->complex) z) z) 1` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`L:num`; `m:num`; `&2:int`; `inv a1:complex`; `v:complex->complex`]
       HECKE_OPERATOR_LEVEL_CMUL) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[] THEN
      USE_THEN "ev" (MP_TAC o SPECL [`m:num`; `w:complex`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
      MP_TAC(ISPECL
       [`&2:int`; `congruence_subgroup_1 L`; `(c:num->complex) m`;
        `\z. inv a1 * (v:complex->complex) z`; `1`]
       QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      ASM_REWRITE_TAC[SL2_T_IN_CONGRUENCE_SUBGROUP_1; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  EXISTS_TAC `\z. inv a1 * (v:complex->complex) z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MLCHI_GAMMA1_EIGENFORM_WITH_OF_EIGENFUNCTION THEN
    ASM_REWRITE_TAC[ARITH] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    EXISTS_TAC `(lam:num->complex) n` THEN X_GEN_TAC `w:complex` THEN
    DISCH_TAC THEN USE_THEN "ev1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    USE_THEN "cf" ACCEPT_TAC]);;

(* ========================================================================= *)
(* COROLLARY C1, general form (it carries U_m for the divisors m of L): the  *)
(* system of a nonzero parabolic class in the chi-part is the system of a    *)
(* normalized eigenform with character chi.                                  *)
(* ========================================================================= *)

let MLCHI_DICT_CHI_GEN = prove
 (`!L (H:int->bool) (chi:num->complex) (ts:num->bool)
    (z:int^2^2->complex) (c:num->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L /\
             (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
             (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1))) /\
        (!m. m IN ts ==> prime m /\ ~(m divides L) \/ m divides L) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi(num_of_int d)) z) /\
        (!m. m IN ts
             ==> cohcarrier_hecke_t L H m (ring_module complex_ring) z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring)) (c m) z)
        ==> ?f. gamma1_eigenform_with L 2 chi f /\
                !m. m IN ts ==> qcoefficient (&1) f m = c m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "odd")
   (CONJUNCTS_THEN2 (LABEL_TAC "ram") (CONJUNCTS_THEN2 (LABEL_TAC "ts")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dia") (LABEL_TAC "eig")))))))))) THEN
  SUBGOAL_THEN `!m. m IN ts ==> ~(m = 0)` (LABEL_TAC "ts0") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `chi:num->complex`; `ts:num->bool`;
    `z:int^2^2->complex`; `c:num->complex`] MLCHI_EIGENFORM_CHI) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f0:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`L:num`; `chi:num->complex`; `ts:num->bool`; `c:num->complex`;
    `f0:complex->complex`] MLCHI_COMMON_EIGENFORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:complex->complex` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MLCHI_NORMALIZED_EIGENFORM THEN
  EXISTS_TAC `v:complex->complex` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* COROLLARY C1 for classes over any field. Changes of coefficients          *)
(* (cohcarrier_coeff_map) commute with the diamonds and preserve             *)
(* parabolic classes; a system of T_m and of diamonds with values in a       *)
(* subfield descends to the subfield.                                        *)
(* ========================================================================= *)

let MLCHI_PARABOLIC_HOMS_GEN = prove
 (`!(r:R ring) M (H:int->bool) (mo:B group#(R->B->B)) x.
        H subgroup_of unit_group(integer_mod_ring M) /\ module r mo
        ==> (x IN period_parabolic_homs (cohcarrier_gamma_h M H) mo <=>
             x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
             !y. y IN cohcarrier_gamma_h M H /\
                 ring_matrix_trace integer_ring y pow 2 = &4
                 ==> x y = group_id(FST mo))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `mo:B group#(R->B->B)`] CARRIER_COHCARRIER_H1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[period_parabolic_homs; period_parabolic_hom; IN_ELIM_THM;
              CONJ_ASSOC]);;

let MLCHI_COEFF_MAP_DIAMOND = prove
 (`!(r:R ring) (r':P ring) M (H:int->bool) (mo:B group#(R->B->B))
    (mo':C group#(P->C->C)) (rho:B->C) x d.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        x IN group_carrier(FST(cohcarrier_h1 M H mo)) /\
        d IN group_carrier(unit_group(integer_mod_ring M))
        ==> cohcarrier_diamond M H d (cohcarrier_coeff_map M H rho x) =
            cohcarrier_coeff_map M H rho (cohcarrier_diamond M H d x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `r':P ring`; `M:num`; `H:int->bool`; `{}:num->bool`;
    `mo:B group#(R->B->B)`; `mo':C group#(P->C->C)`; `rho:B->C`;
    `x:int^2^2->B`; `(INR d):num+int`] MLLIFT_COEFF_MAP_OP_FAMILY) THEN
  ASM_REWRITE_TAC[COHCARRIER_OP_FAMILY] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MLLIFT_GENS]);;

let MLCHI_COEFF_MAP_PARABOLIC = prove
 (`!(r:R ring) (r':P ring) M (H:int->bool) (mo:B group#(R->B->B))
    (mo':C group#(P->C->C)) (rho:B->C) x.
        H subgroup_of unit_group(integer_mod_ring M) /\
        module r mo /\ module r' mo' /\
        group_homomorphism (FST mo,FST mo') rho /\
        x IN period_parabolic_homs (cohcarrier_gamma_h M H) mo
        ==> cohcarrier_coeff_map M H rho x IN
            period_parabolic_homs (cohcarrier_gamma_h M H) mo'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `M:num`; `H:int->bool`;
                 `mo:B group#(R->B->B)`; `x:int^2^2->B`]
    MLCHI_PARABOLIC_HOMS_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r':P ring`; `M:num`; `H:int->bool`;
                 `mo':C group#(P->C->C)`;
                 `cohcarrier_coeff_map M H (rho:B->C) x`]
    MLCHI_PARABOLIC_HOMS_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`r:R ring`; `r':P ring`] MLLIFT_COEFF_MAP_IN_H1) THEN
    EXISTS_TAC `mo:B group#(R->B->B)` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `y:int^2^2` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[cohcarrier_coeff_map; RESTRICTION; o_THM] THEN
    ASM_SMT_TAC[group_homomorphism]]);;

(* The descent of a system of T_l (l in s) and of diamonds from a field k'   *)
(* to a subfield k that contains the values, for parabolic classes (the      *)
(* argument of MLLIFT_EIGEN_DESCENT of FLT/ml_aut_lift.ml, with the          *)
(* diamonds and the parabolicity carried along).                             *)
let MLCHI_EIGEN_DESCENT_DIA = prove
 (`!M (H:int->bool) (k:A ring) (k':B ring) (j:A->B) (s:num->bool)
    (c:num->A) (ed:int->A) x'.
        ~(M = 0) /\ H subgroup_of unit_group(integer_mod_ring M) /\
        field k /\ ring_homomorphism (k,k') j /\
        (!l. l IN s ==> ~(l = 0) /\ c l IN ring_carrier k) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> ed d IN ring_carrier k) /\
        x' IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                    (ring_module k') /\
        ~(x' = group_id(FST(cohcarrier_h1 M H (ring_module k')))) /\
        (!l. l IN s
             ==> cohcarrier_hecke_t M H l (ring_module k') x' =
                 SND(cohcarrier_h1 M H (ring_module k')) (j(c l)) x') /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring M))
             ==> cohcarrier_diamond M H d x' =
                 SND(cohcarrier_h1 M H (ring_module k')) (j(ed d)) x')
        ==> ?x. x IN period_parabolic_homs (cohcarrier_gamma_h M H)
                                           (ring_module k) /\
                ~(x = group_id(FST(cohcarrier_h1 M H (ring_module k)))) /\
                (!l. l IN s
                     ==> cohcarrier_hecke_t M H l (ring_module k) x =
                         SND(cohcarrier_h1 M H (ring_module k)) (c l) x) /\
                (!d. d IN group_carrier(unit_group(integer_mod_ring M))
                     ==> cohcarrier_diamond M H d x =
                         SND(cohcarrier_h1 M H (ring_module k)) (ed d) x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cs") (CONJUNCTS_THEN2 (LABEL_TAC "eds")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "eig") (LABEL_TAC "dia")))))))))) THEN
  MP_TAC(ISPECL [`k':B ring`; `M:num`; `H:int->bool`;
                 `ring_module (k':B ring)`; `x':int^2^2->B`]
    MLCHI_PARABOLIC_HOMS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "par")) THEN
  MP_TAC(ISPECL [`M:num`; `H:int->bool`; `k:A ring`; `k':B ring`;
                 `j:A->B`; `x':int^2^2->B`] MLLIFT_FUNCTIONAL_ON_VALUES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `uu:B->bool` (X_CHOOSE_THEN `fu:B->A`
   (X_CHOOSE_THEN `z0:int^2^2` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `cohcarrier_coeff_map M H (fu:B->A) x'` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`k:A ring`; `k:A ring`]
      MLCHI_COEFF_MAP_PARABOLIC) THEN
    EXISTS_TAC
     `(subgroup_generated (ring_additive_group (k':B ring)) uu,
       (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; FST; RING_MODULE_FST_SND] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `M:num`; `H:int->bool`;
      `(subgroup_generated (ring_additive_group (k':B ring)) uu,
        (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)`;
      `x':int^2^2->B`] MLCHI_PARABOLIC_HOMS_GEN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FST; CONJUNCT2 SUBGROUP_GENERATED] THEN
    USE_THEN "par" MP_TAC THEN REWRITE_TAC[RING_MODULE_FST_SND];
    DISCH_THEN(MP_TAC o C AP_THM `z0:int^2^2`) THEN
    ASM_REWRITE_TAC[MLLIFT_H1_OPS; cohcarrier_coeff_map; RESTRICTION;
                    o_THM; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[FIELD_NONTRIVIAL];
    X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(INST_TYPE [`:A`,`:R`] MLLIFT_EIGEN_ASCENT) THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `k:A ring`;
      `(subgroup_generated (ring_additive_group (k':B ring)) uu,
        (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)`;
      `(c:num->A) l`] THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; FST; SND; RING_MODULE_FST_SND] THEN
    MP_TAC(ISPECL
     [`k':B ring`; `k:A ring`; `M:num`; `H:int->bool`; `l:num`;
      `ring_additive_group (k':B ring)`; `ring_mul (k':B ring)`;
      `uu:B->bool`; `(\a v. ring_mul k' ((j:A->B) a) v):A->B->B`;
      `x':int^2^2->B`] MLLIFT_HECKE_T_SUBGROUP) THEN
    ASM_SIMP_TAC[GSYM ring_module; MODULE_RING_MODULE] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[ring_module; COHCARRIER_H1_OPS];
    ALL_TAC] THEN
  X_GEN_TAC `d:int` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `k:A ring`; `M:num`; `H:int->bool`;
    `(subgroup_generated (ring_additive_group (k':B ring)) uu,
      (\a v. ring_mul k' ((j:A->B) a) v)):B group#(A->B->B)`;
    `ring_module (k:A ring)`; `fu:B->A`; `x':int^2^2->B`; `d:int`]
   MLCHI_COEFF_MAP_DIAMOND) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE; FST; RING_MODULE_FST_SND] THEN
  DISCH_THEN SUBST1_TAC THEN
  USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `SND(cohcarrier_h1 M H (ring_module (k':B ring))) ((j:A->B) (ed (d:int)))
       (x':int^2^2->B) =
    SND(cohcarrier_h1 M H
         (subgroup_generated (ring_additive_group (k':B ring)) uu,
          (\a v. ring_mul k' ((j:A->B) a) v)))
       (ed d) x'`
  SUBST1_TAC THENL
   [REWRITE_TAC[ring_module; COHCARRIER_H1_OPS]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `k:A ring` MLLIFT_COEFF_MAP_SMUL) THEN
  ASM_REWRITE_TAC[FST; SND; RING_MODULE_FST_SND] THEN
  X_GEN_TAC `v:B` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* COROLLARY C1 for a class over any field kf whose system factors through   *)
(* a field k0 with homomorphisms j : k0 -> kf and j' : k0 -> complex_ring:   *)
(* descend the class to k0, extend the coefficients to C along j'.           *)
(* ========================================================================= *)

let MLCHI_DICT_CHI_FIELD = prove
 (`!L (H:int->bool) (chi:num->complex) (ts:num->bool)
   (k0:A ring) (kf:B ring) (j:A->B) (j':A->complex) (e0:int->A) (c0:num->A)
   (z:int^2^2->B).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L /\
             (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
             (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1))) /\
        field k0 /\ field kf /\
        ring_homomorphism(k0,kf) j /\ ring_homomorphism(k0,complex_ring) j' /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> e0 d IN ring_carrier k0 /\ j'(e0 d) = chi(num_of_int d)) /\
        (!m. m IN ts
             ==> (prime m /\ ~(m divides L) \/ m divides L) /\
                 c0 m IN ring_carrier k0) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H) (ring_module kf) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module kf)))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module kf)) (j(e0 d)) z) /\
        (!m. m IN ts
             ==> cohcarrier_hecke_t L H m (ring_module kf) z =
                 SND(cohcarrier_h1 L H (ring_module kf)) (j(c0 m)) z)
        ==> ?f. gamma1_eigenform_with L 2 chi f /\
                !m. m IN ts ==> qcoefficient (&1) f m = j'(c0 m)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "odd")
   (CONJUNCTS_THEN2 (LABEL_TAC "ram") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "e0")
   (CONJUNCTS_THEN2 (LABEL_TAC "ts") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dia")
     (LABEL_TAC "eig"))))))))))))))) THEN
  SUBGOAL_THEN
   `!m. m IN ts ==> ~(m = 0) /\ (c0:num->A) m IN ring_carrier k0`
  (LABEL_TAC "ts0") THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[PRIME_0; DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `k0:A ring`; `kf:B ring`; `j:A->B`;
    `ts:num->bool`; `c0:num->A`; `e0:int->A`; `z:int^2^2->B`]
   MLCHI_EIGEN_DESCENT_DIA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2->A`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "xe") (LABEL_TAC "xd"))))) THEN
  MP_TAC(ISPECL [`k0:A ring`; `L:num`; `H:int->bool`;
                 `ring_module (k0:A ring)`; `x:int^2^2->A`]
    MLCHI_PARABOLIC_HOMS_GEN) THEN
  ASM_REWRITE_TAC[MODULE_RING_MODULE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (ring_additive_group (k0:A ring),ring_additive_group complex_ring)
     (j':A->complex)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN ring_carrier (k0:A ring) /\ v IN ring_carrier k0 /\
          (j':A->complex) u = j' v
          ==> u = v`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k0:A ring`; `complex_ring`; `j':A->complex`]
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM) THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_COMPLEX_RING;
                 ring_monomorphism];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `chi:num->complex`; `ts:num->bool`;
    `cohcarrier_coeff_map L H (j':A->complex) x`;
    `\m:num. (j':A->complex) ((c0:num->A) m)`] MLCHI_DICT_CHI_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    USE_THEN "ts" (MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC(ISPECL [`k0:A ring`; `complex_ring`]
      MLCHI_COEFF_MAP_PARABOLIC) THEN
    EXISTS_TAC `ring_module (k0:A ring)` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND];
    MATCH_MP_TAC(ISPEC `k0:A ring` MLLIFT_COEFF_MAP_NONZERO) THEN
    EXISTS_TAC `ring_module (k0:A ring)` THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP];
    X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`k0:A ring`; `complex_ring`; `L:num`; `H:int->bool`;
      `ring_module (k0:A ring)`; `ring_module complex_ring`;
      `j':A->complex`; `x:int^2^2->A`; `d:int`]
     MLCHI_COEFF_MAP_DIAMOND) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "xd" (MP_TAC o SPEC `d:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "e0" (MP_TAC o SPEC `d:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    MATCH_MP_TAC(ISPEC `k0:A ring` MLLIFT_COEFF_MAP_SMUL) THEN
    ASM_REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                    RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `complex_ring`; `j':A->complex`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`k0:A ring`; `complex_ring`]
      MLLIFT_EIGEN_ASCENT) THEN
    MAP_EVERY EXISTS_TAC [`ring_module (k0:A ring)`; `(c0:num->A) m`] THEN
    ASM_SIMP_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND;
                 RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES] THEN
    X_GEN_TAC `v:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k0:A ring`; `complex_ring`; `j':A->complex`]
      RING_HOMOMORPHISM_MUL) THEN
    ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* THE TWISTED SYSTEM for a finite set vp of primes, over any field of       *)
(* characteristic 0: the twist operators of the primes of vp, one after the  *)
(* other, carry a class with the diamonds prod psi_v^2 to a class of         *)
(* Gamma_0(L prod vp) with trivial diamonds and the eigenvalues              *)
(* c_l / prod psi_v(l).                                                      *)
(* ========================================================================= *)

let MLCHI_CHARACTER_REM_LEVEL_FIELD = prove
 (`!(k:K ring) L w (psi:int->K) d.
        mlcht_character k w psi /\ w divides L
        ==> psi(d rem &L) = psi d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `w:num`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`d:int`; `&L:int`] INT_REM_MOD_SELF) THEN
  UNDISCH_TAC `(w:num) divides L` THEN REWRITE_TAC[num_divides] THEN
  CONV_TAC INTEGER_RULE);;

let MLCHI_PRODUCT_AWAY_FIELD = prove
 (`!(k:K ring) L v (s:num->bool) (psi:num->int->K) e.
        field k /\ prime v /\ v divides L /\ ~(v IN s) /\
        (e:int == &1) (mod &(L DIV v)) /\
        (!w. w IN s
             ==> prime w /\ w divides L /\ mlcht_character k w (psi w))
        ==> ring_product k s (\w. ring_pow k (psi w e) 2) = ring_1 k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN
  X_GEN_TAC `w:num` THEN REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(psi:num->int->K) w e = ring_1 k` SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(psi:num->int->K) w (&1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `w:num`] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`L:num`; `v:num`; `w:num`] MLCHI_PRIME_DIVIDES_DIV) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[num_divides] THEN
      UNDISCH_TAC `(e:int == &1) (mod &(L DIV v))` THEN
      CONV_TAC INTEGER_RULE;
      MATCH_MP_TAC MLCHT_CHARACTER_1 THEN EXISTS_TAC `w:num` THEN
      ASM_REWRITE_TAC[ETA_AX]];
    REWRITE_TAC[RING_POW_ONE]]);;

let MLCHI_F4_CONDITION_FIELD = prove
 (`!(k:K ring) L v (s:num->bool) (psi:num->int->K).
        field k /\ ~(L = 0) /\ prime v /\ v divides L /\
        ~(v EXP 2 divides L) /\ FINITE s /\ ~(v IN s) /\
        mlcht_character k v (psi v) /\
        (?a. coprime(a,&v) /\ ~(ring_pow k (psi v a) 4 = ring_1 k)) /\
        (!w. w IN s
             ==> prime w /\ w divides L /\ mlcht_character k w (psi w))
        ==> ?e e'. e IN group_carrier(unit_group(integer_mod_ring L)) /\
                   e' IN group_carrier(unit_group(integer_mod_ring L)) /\
                   (e' == e) (mod &(L DIV v)) /\ (e * e' == &1) (mod &v) /\
                   ~(ring_mul k (ring_pow k (psi v e) 2)
                       (ring_product k s (\w. ring_pow k (psi w e) 2)) =
                     ring_mul k (ring_pow k (psi v e') 2)
                       (ring_product k s (\w. ring_pow k (psi w e') 2)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:num`; `(psi:num->int->K) v`]
    MLCHT_CHARACTER_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `a:int`] MLCHT_UNITS_CRT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?a':int. (a * a' == &1) (mod &v)` (X_CHOOSE_TAC `a':int`)
  THENL
   [UNDISCH_TAC `coprime(a:int,&v)` THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  MP_TAC(SPECL [`L:num`; `v:num`; `a':int`] MLCHT_UNITS_CRT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE;
    DISCH_THEN(X_CHOOSE_THEN `e':int` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `(psi:num->int->K) v e = psi v a /\ psi v e' = psi v a' /\
    ring_mul k (psi v a) (psi v a') = ring_1 k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `v:num`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `v:num`] THEN ASM_REWRITE_TAC[];
      TRANS_TAC EQ_TRANS `(psi:num->int->K) v (a * a')` THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      TRANS_TAC EQ_TRANS `(psi:num->int->K) v (&1)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC MLCHT_CHARACTER_CONG THEN
        MAP_EVERY EXISTS_TAC [`k:K ring`; `v:num`] THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`e:int`; `e':int`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(e:int == &1) (mod &(L DIV v))`;
      `(e':int == &1) (mod &(L DIV v))`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(e:int == a) (mod &v)`; `(e':int == a') (mod &v)`;
      `(a * a':int == &1) (mod &v)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `s:num->bool`;
                 `psi:num->int->K`; `e:int`] MLCHI_PRODUCT_AWAY_FIELD) THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `s:num->bool`;
                 `psi:num->int->K`; `e':int`] MLCHI_PRODUCT_AWAY_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[RING_MUL_RID; RING_POW] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ring_pow k ((psi:num->int->K) v a) 4 = ring_1 k)` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MLCHT_FIELD_SQUARES_LEMMA THEN
  EXISTS_TAC `(psi:num->int->K) v a'` THEN ASM_REWRITE_TAC[]);;

(* The induction on the set of primes. Base: a class with trivial diamonds   *)
(* descends to Gamma_0 (MLCHT_DESCENT_CLASS). Step: the twist at one         *)
(* prime (MLCHT_TWISTED_CLASS), whose class has the diamonds of the other    *)
(* primes at the level L v.                                                  *)
let MLCHI_TWISTED_CLASSES_LEMMA = prove
 (`!(k:K ring) (psi:num->int->K).
        field k /\ ring_char k = 0
        ==> !vp. FINITE vp
                 ==> !L (H:int->bool) (z:int^2^2->K).
                        ~(L = 0) /\
                        H subgroup_of unit_group(integer_mod_ring L) /\
                        (!v. v IN vp
                             ==> prime v /\ v divides L /\
                                 ~(v EXP 2 divides L) /\
                                 mlcht_character k v (psi v) /\
                                 psi v (-- &1) = ring_1 k /\
                                 (?a. coprime(a,&v) /\
                                      ~(ring_pow k (psi v a) 4 =
                                        ring_1 k))) /\
                        z IN group_carrier
                              (FST(cohcarrier_h1 L H (ring_module k))) /\
                        ~(z = group_id
                               (FST(cohcarrier_h1 L H (ring_module k)))) /\
                        (!d. d IN group_carrier
                                   (unit_group(integer_mod_ring L))
                             ==> cohcarrier_diamond L H d z =
                                 SND(cohcarrier_h1 L H (ring_module k))
                                    (ring_product k vp
                                       (\v. ring_pow k (psi v d) 2)) z)
                        ==> ?x. x IN group_carrier
                                 (FST(cohcarrier_h1 (L * nproduct vp (\v. v))
                                   (group_carrier(unit_group
                                     (integer_mod_ring
                                       (L * nproduct vp (\v. v)))))
                                   (ring_module k))) /\
                                ~(x = group_id
                                 (FST(cohcarrier_h1 (L * nproduct vp (\v. v))
                                   (group_carrier(unit_group
                                     (integer_mod_ring
                                       (L * nproduct vp (\v. v)))))
                                   (ring_module k)))) /\
                                !l c. prime l /\
                                      ~(l divides L * nproduct vp (\v. v)) /\
                                      c IN ring_carrier k /\
                                      cohcarrier_hecke_t L H l
                                        (ring_module k) z =
                                      SND(cohcarrier_h1 L H (ring_module k))
                                         c z
                                      ==> cohcarrier_hecke_t
                                            (L * nproduct vp (\v. v))
                                            (group_carrier(unit_group
                                              (integer_mod_ring
                                                (L * nproduct vp (\v. v)))))
                                            l (ring_module k) x =
                                          SND(cohcarrier_h1
                                               (L * nproduct vp (\v. v))
                                               (group_carrier(unit_group
                                                 (integer_mod_ring
                                                  (L * nproduct vp
                                                         (\v. v)))))
                                               (ring_module k))
                                             (ring_div k c
                                               (ring_product k vp
                                                 (\v. psi v (&l)))) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; NPRODUCT_CLAUSES; RING_PRODUCT_CLAUSES;
                MULT_CLAUSES] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:K ring`; `L:num`; `H:int->bool`; `z:int^2^2->K`]
      MLCHT_DESCENT_CLASS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:int` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `d:int`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`k:K ring`; `cohcarrier_h1 L H (ring_module (k:K ring))`]
        MODULE_1_SMUL_GEN) THEN
      ASM_SIMP_TAC[MODULE_COHCARRIER_H1; MODULE_RING_MODULE];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2->K` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num`; `c:K`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_DIV_1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PRIME_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`v:num`; `s:num->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`L:num`; `H:int->bool`; `z:int^2^2->K`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "vp") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dia")))))) THEN
  USE_THEN "vp" (MP_TAC o SPEC `v:num`) THEN REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> prime w /\ w divides L /\ ~(w EXP 2 divides L) /\
            mlcht_character k w ((psi:num->int->K) w) /\
            psi w (-- &1) = ring_1 k /\
            (?a. coprime(a,&w) /\ ~(ring_pow k (psi w a) 4 = ring_1 k))`
  (LABEL_TAC "sp") THENL
   [X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    USE_THEN "vp" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[IN_INSERT]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(v = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[PRIME_0]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [mlcht_character]) THEN
  SUBGOAL_THEN `?b. coprime(b,&v) /\ ~((psi:num->int->K) v b = ring_1 k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `a:int` STRIP_ASSUME_TAC o
      check (is_exists o concl)) THEN
    EXISTS_TAC `a:int` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(ring_pow k ((psi:num->int->K) v a) 4 = ring_1 k)` THEN
    ASM_REWRITE_TAC[RING_POW_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(unit_group(integer_mod_ring L))
        ==> cohcarrier_diamond L H d (z:int^2^2->K) =
            SND(cohcarrier_h1 L H (ring_module k))
               (ring_mul k (ring_pow k ((psi:num->int->K) v d) 2)
                  (ring_product k s (\w. ring_pow k (psi w d) 2))) z`
  (LABEL_TAC "dia2") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    USE_THEN "dia" (MP_TAC o SPEC `d:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; RING_POW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `L:num`; `v:num`; `s:num->bool`;
                 `psi:num->int->K`] MLCHI_F4_CONDITION_FIELD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(LABEL_TAC "f4")] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `L:num`; `v:num`; `H:int->bool`;
    `\d:int. ring_mul k (ring_pow k ((psi:num->int->K) v d) 2)
               (ring_product k s (\w. ring_pow k (psi w d) 2))`;
    `(psi:num->int->K) v`; `z:int^2^2->K`] MLCHT_TWISTED_CLASS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RING_MUL; RING_POW; RING_PRODUCT];
    ALL_TAC] THEN
  ABBREV_TAC
   `y = mlcht_twist k L v H ((psi:num->int->K) v) (z:int^2^2->K)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "hk") (LABEL_TAC "dm")))) THEN
  SUBGOAL_THEN
   `!d. d IN group_carrier(unit_group(integer_mod_ring (L * v)))
        ==> cohcarrier_diamond (L * v) (mlcht_units L v H) d
              (y:int^2^2->K) =
            SND(cohcarrier_h1 (L * v) (mlcht_units L v H) (ring_module k))
               (ring_product k s
                  (\w. ring_pow k ((psi:num->int->K) w d) 2)) y`
  (LABEL_TAC "dm2") THENL
   [X_GEN_TAC `d:int` THEN DISCH_TAC THEN
    USE_THEN "dm" (MP_TAC o SPEC `d:int`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `(psi:num->int->K) v (d rem &L) = psi v d` SUBST1_TAC THENL
     [MATCH_MP_TAC MLCHI_CHARACTER_REM_LEVEL_FIELD THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `v:num`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product k s
        (\w. ring_pow k ((psi:num->int->K) w (d rem &L)) 2) =
      ring_product k s (\w. ring_pow k (psi w d) 2)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `w:num` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC MLCHI_CHARACTER_REM_LEVEL_FIELD THEN
      MAP_EVERY EXISTS_TAC [`k:K ring`; `w:num`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MLCHI_FIELD_DIV_SQUARE THEN
    ASM_REWRITE_TAC[RING_PRODUCT] THEN
    UNDISCH_TAC
     `d IN group_carrier(unit_group(integer_mod_ring (L * v)))` THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; INTEGER_MOD_RING_UNIT;
                GSYM INT_OF_NUM_MUL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REMOVE_THEN "dm" (K ALL_TAC) THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL
   [`L * v:num`; `mlcht_units L v (H:int->bool)`; `y:int^2^2->K`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MULT_EQ_0; MLCHT_UNITS_SUBGROUP] THEN
    X_GEN_TAC `w:num` THEN DISCH_TAC THEN
    USE_THEN "sp" (MP_TAC o SPEC `w:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(w:num) divides L` THEN CONV_TAC NUMBER_RULE;
      UNDISCH_TAC `~(w EXP 2 divides L)` THEN
      REWRITE_TAC[CONTRAPOS_THM; EXP_2] THEN
      SUBGOAL_THEN `coprime(w:num,v)` MP_TAC THENL
       [MATCH_MP_TAC DISTINCT_PRIME_COPRIME THEN ASM_REWRITE_TAC[] THEN
        ASM_SMT_TAC[];
        CONV_TAC NUMBER_RULE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NPRODUCT_CLAUSES; MULT_ASSOC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2->K` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "xt"))) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`l:num`; `c:K`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((l:num) divides L * v)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product k (v INSERT s) (\v. (psi:num->int->K) v (&l)) =
    ring_mul k (psi v (&l)) (ring_product k s (\w. psi w (&l)))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_DIV_DIV_MUL; RING_PRODUCT] THEN
  USE_THEN "xt" MATCH_MP_TAC THEN ASM_SIMP_TAC[RING_DIV] THEN
  USE_THEN "hk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MLCHI_TWISTED_CLASSES = prove
 (`!(k:K ring) (vp:num->bool) (psi:num->int->K) L (H:int->bool)
   (z:int^2^2->K).
        field k /\ ring_char k = 0 /\ ~(L = 0) /\
        H subgroup_of unit_group(integer_mod_ring L) /\ FINITE vp /\
        (!v. v IN vp
             ==> prime v /\ v divides L /\ ~(v EXP 2 divides L) /\
                 mlcht_character k v (psi v) /\
                 psi v (-- &1) = ring_1 k /\
                 (?a. coprime(a,&v) /\
                      ~(ring_pow k (psi v a) 4 = ring_1 k))) /\
        z IN group_carrier(FST(cohcarrier_h1 L H (ring_module k))) /\
        ~(z = group_id(FST(cohcarrier_h1 L H (ring_module k)))) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module k))
                    (ring_product k vp (\v. ring_pow k (psi v d) 2)) z)
        ==> ?x. x IN group_carrier(FST(cohcarrier_h1 (L * nproduct vp (\v. v))
                   (group_carrier(unit_group
                      (integer_mod_ring (L * nproduct vp (\v. v)))))
                   (ring_module k))) /\
                ~(x = group_id(FST(cohcarrier_h1 (L * nproduct vp (\v. v))
                   (group_carrier(unit_group
                      (integer_mod_ring (L * nproduct vp (\v. v)))))
                   (ring_module k)))) /\
                !l c. prime l /\ ~(l divides L * nproduct vp (\v. v)) /\
                      c IN ring_carrier k /\
                      cohcarrier_hecke_t L H l (ring_module k) z =
                      SND(cohcarrier_h1 L H (ring_module k)) c z
                      ==> cohcarrier_hecke_t (L * nproduct vp (\v. v))
                            (group_carrier(unit_group
                               (integer_mod_ring (L * nproduct vp (\v. v)))))
                            l (ring_module k) x =
                          SND(cohcarrier_h1 (L * nproduct vp (\v. v))
                               (group_carrier(unit_group
                                 (integer_mod_ring (L * nproduct vp (\v. v)))))
                               (ring_module k))
                             (ring_div k c
                                (ring_product k vp (\v. psi v (&l)))) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `psi:num->int->K`]
    MLCHI_TWISTED_CLASSES_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vp:num->bool`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* COROLLARY C2: the classes of the chi-part of the parabolic classes are    *)
(* combinations of period classes of the members of any finite spanning      *)
(* sets b1 of the forms with character chi and b2 of those with character    *)
(* cnj chi (the second ones conjugated).                                     *)
(* ========================================================================= *)

let MLCHI_PERIOD_EXPANSION = prove
 (`!L (H:int->bool) (chi1:num->complex) (b:(complex->complex)->bool)
    (a:(complex->complex)->complex) f x.
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        (!d. d IN H ==> chi1(num_of_int d) = Cx(&1)) /\
        FINITE b /\
        (!h. h IN b ==> h IN cusp_forms_character (&2) L chi1) /\
        f IN cusp_forms_character (&2) L chi1 /\
        (!w. w IN upper_halfplane ==> f w = vsum b (\h. a h * h w)) /\
        x IN cohcarrier_gamma_h L H
        ==> eperiod f x = vsum b (\h. a h * eperiod h x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `cohcarrier_gamma_h L H SUBSET group_carrier modular_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MLCHP_GAMMA_H_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `eperiod
     (\w. vsum b (\h. (a:(complex->complex)->complex) h * h w)) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EPERIOD_UHP_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`&2:int`; `L:num`; `chi1:num->complex`;
                     `f:complex->complex`]
        CUSP_FORMS_CHARACTER_IMP_CUSP_FORMS) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_CUSP_FORMS];
      ASM_SMT_TAC[SUBSET]];
    MP_TAC(ISPECL
     [`b:(complex->complex)->bool`; `\h:complex->complex. h`;
      `a:(complex->complex)->complex`; `cohcarrier_gamma_h L H`;
      `x:int^2^2`] MLCHI_PERIOD_VSUM) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MLCHP_CUSP_FORMS_CHARACTER_GAMMA_H THEN
    EXISTS_TAC `chi1:num->complex` THEN ASM_SIMP_TAC[]]);;

let MLCHI_PARABOLIC_CHI_SPAN = prove
 (`!L (H:int->bool) (chi:num->complex)
   (b1:(complex->complex)->bool) (b2:(complex->complex)->bool)
   (z:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L /\
             (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
             (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1))) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi(num_of_int d)) z) /\
        FINITE b1 /\ FINITE b2 /\
        (!h. h IN b1 ==> h IN cusp_forms_character (&2) L chi) /\
        (!h. h IN b2 ==> h IN cusp_forms_character (&2) L (\n. cnj(chi n))) /\
        (!f. f IN cusp_forms_character (&2) L chi
             ==> ?a. !w. w IN upper_halfplane
                         ==> f w = vsum b1 (\h. a h * h w)) /\
        (!f. f IN cusp_forms_character (&2) L (\n. cnj(chi n))
             ==> ?a. !w. w IN upper_halfplane
                         ==> f w = vsum b2 (\h. a h * h w))
        ==> ?a1 a2. !x. x IN cohcarrier_gamma_h L H
                        ==> z x = vsum b1 (\h. a1 h * eperiod h x) +
                                  cnj(vsum b2 (\h. a2 h * eperiod h x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "odd")
   (CONJUNCTS_THEN2 (LABEL_TAC "ram") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dia") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "b1")
   (CONJUNCTS_THEN2 (LABEL_TAC "b2") (CONJUNCTS_THEN2 (LABEL_TAC "e1")
     (LABEL_TAC "e2"))))))))))))) THEN
  SUBGOAL_THEN
   `z IN group_carrier(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`L:num`; `H:int->bool`; `z:int^2^2->complex`]
      MLCHI_PARABOLIC_HOMS) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(z:int^2^2->complex) =
    group_id(FST(cohcarrier_h1 L H (ring_module complex_ring)))`
  THENL
   [MAP_EVERY EXISTS_TAC
     [`\h:complex->complex. Cx(&0)`; `\h:complex->complex. Cx(&0)`] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[MLCHT_H1_OPS; RESTRICTION; COMPLEX_RING_CLAUSES;
                    COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; CNJ_CX; COMPLEX_ADD_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `chi:num->complex`;
                 `z:int^2^2->complex`] MLCHI_CHARACTER_TRIVIAL_ON_H) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "ker")] THEN
  MP_TAC(ISPECL [`L:num`; `H:int->bool`; `chi:num->complex`;
                 `z:int^2^2->complex`] MLCHI_EICHLER_SHIMURA_CHARACTER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f1:complex->complex` (X_CHOOSE_THEN
   `f2:complex->complex` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rel"))))) THEN
  USE_THEN "e1" (MP_TAC o SPEC `f1:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:(complex->complex)->complex`
    (LABEL_TAC "x1")) THEN
  USE_THEN "e2" (MP_TAC o SPEC `f2:complex->complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:(complex->complex)->complex`
    (LABEL_TAC "x2")) THEN
  MAP_EVERY EXISTS_TAC
   [`a1:(complex->complex)->complex`; `a2:(complex->complex)->complex`] THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  USE_THEN "rel" (MP_TAC o SPEC `x:int^2^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [MATCH_MP_TAC MLCHI_PERIOD_EXPANSION THEN
    MAP_EVERY EXISTS_TAC [`L:num`; `H:int->bool`; `chi:num->complex`] THEN
    ASM_REWRITE_TAC[];
    AP_TERM_TAC THEN MATCH_MP_TAC MLCHI_PERIOD_EXPANSION THEN
    MAP_EVERY EXISTS_TAC
     [`L:num`; `H:int->bool`; `\n. cnj((chi:num->complex) n)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CNJ_CX]]);;

(* The unconditional case: eigenbases for the T_m with m prime to L (the     *)
(* library's CUSP_FORMS_CHARACTER_HECKE_EIGENBASIS).                         *)
let MLCHI_PARABOLIC_CHI_EIGENBASIS = prove
 (`!L (H:int->bool) (chi:num->complex) (z:int^2^2->complex).
        ~(L = 0) /\ H subgroup_of unit_group(integer_mod_ring L) /\
        dirichlet_character L chi /\
        (?n. ODD n /\ !d. coprime(d,L) ==> chi d pow n = Cx(&1)) /\
        (?m. m divides L /\
             (!v. prime v /\ v divides m ==> ~(v EXP 2 divides L)) /\
             (!d. coprime(d,L) /\ (d == 1) (mod m) ==> chi d = Cx(&1))) /\
        z IN period_parabolic_homs (cohcarrier_gamma_h L H)
                                   (ring_module complex_ring) /\
        (!d. d IN group_carrier(unit_group(integer_mod_ring L))
             ==> cohcarrier_diamond L H d z =
                 SND(cohcarrier_h1 L H (ring_module complex_ring))
                    (chi(num_of_int d)) z)
        ==> ?b1 b2 a1 a2.
              FINITE b1 /\ FINITE b2 /\
              (!h. h IN b1
                   ==> h IN cusp_forms_character (&2) L chi /\
                       ~(!w. w IN upper_halfplane ==> h w = Cx(&0)) /\
                       !m. ~(m = 0) /\ coprime(m,L)
                           ==> ?e. !w. w IN upper_halfplane
                                       ==> hecke_operator_level L m (&2) h w =
                                           e * h w) /\
              (!h. h IN b2
                   ==> h IN cusp_forms_character (&2) L (\n. cnj(chi n)) /\
                       ~(!w. w IN upper_halfplane ==> h w = Cx(&0)) /\
                       !m. ~(m = 0) /\ coprime(m,L)
                           ==> ?e. !w. w IN upper_halfplane
                                       ==> hecke_operator_level L m (&2) h w =
                                           e * h w) /\
              !x. x IN cohcarrier_gamma_h L H
                  ==> z x = vsum b1 (\h. a1 h * eperiod h x) +
                            cnj(vsum b2 (\h. a2 h * eperiod h x))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`L:num`; `&2:int`; `chi:num->complex`]
    CUSP_FORMS_CHARACTER_HECKE_EIGENBASIS) THEN
  MP_TAC(ISPECL [`L:num`; `&2:int`; `\n. cnj((chi:num->complex) n)`]
    CUSP_FORMS_CHARACTER_HECKE_EIGENBASIS) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "n2")
   (CONJUNCTS_THEN2 (LABEL_TAC "t2") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "x2")
     (K ALL_TAC)))))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(complex->complex)->bool`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "n1")
   (CONJUNCTS_THEN2 (LABEL_TAC "t1") (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "x1")
     (K ALL_TAC)))))))))) THEN
  MP_TAC(ISPECL
   [`L:num`; `H:int->bool`; `chi:num->complex`;
    `b1:(complex->complex)->bool`; `b2:(complex->complex)->bool`;
    `z:int^2^2->complex`] MLCHI_PARABOLIC_CHI_SPAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      EXISTS_TAC
       `\h:complex->complex.
          petersson_product_on (congruence_subgroup_1 L) (&2) f h /
          petersson_product_on (congruence_subgroup_1 L) (&2) h h` THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "x1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
      EXISTS_TAC
       `\h:complex->complex.
          petersson_product_on (congruence_subgroup_1 L) (&2) f h /
          petersson_product_on (congruence_subgroup_1 L) (&2) h h` THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "x2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a1:(complex->complex)->complex`
   (X_CHOOSE_THEN `a2:(complex->complex)->complex` ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`b1:(complex->complex)->bool`; `b2:(complex->complex)->bool`;
    `a1:(complex->complex)->complex`; `a2:(complex->complex)->complex`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "n1" (MP_TAC o SPEC `h:complex->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    USE_THEN "t1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    USE_THEN "n2" (MP_TAC o SPEC `h:complex->complex`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
    USE_THEN "t2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* End of the file: the interface and type_invention_error as they were.     *)
(* ------------------------------------------------------------------------- *)

the_interface := ml_aut_chi_saved_interface;;
type_invention_error := ml_aut_chi_saved_tie;;
