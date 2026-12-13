(* ========================================================================= *)
(* Proposition A: the type of a newform at a prime whose square divides the  *)
(* level.                                                                    *)
(*                                                                           *)
(* Let f be a newform of weight k and level n q^2, q a prime not dividing n, *)
(* with the character c modulo n. The functions PHI_f(z) on the pairs of     *)
(* distinct lines modulo q (mgs_phi of FLT/mg_s_defs.ml) span, with          *)
(* their translates under GL2(Z/q), the type of f at q (mgs_type). The type  *)
(* is irreducible, occurs once in the functions on the pairs and is not the  *)
(* trivial module (MG_S_PROP_A). It contains the functions PHI, at the level *)
(* n d, of the sums over e dividing d of the forms f(e z), for d prime to q  *)
(* (MG_S_PROP_A_OLD).                                                        *)
(*                                                                           *)
(* The proof of the first statement. For an equivariant endomorphism e of    *)
(* the functions on a torus set modulo m, h(z) = e(PHI_f(z)) at the base     *)
(* point is a linear combination of the functions f(z/m) | s^-1 with s in    *)
(* Gamma_0(n), and g(z) = h(m z) is a cusp form of level n m^2 with the      *)
(* character of f and with T_l g = a_l(f) g for all l prime to m n, where    *)
(* a_l(f) is the coefficient of f. By multiplicity one g is a multiple of f, *)
(* so that e(PHI_f(z)) = d PHI_f(z) with d independent of z (MGSA_KEY).      *)
(* With equivariant retractions (Maschke) this gives the statements on the   *)
(* submodules and on the homomorphisms. The type is not trivial because      *)
(* otherwise f(z/q) would be a form of level n, and f would be old.          *)
(* ========================================================================= *)

let mg_s_typea_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/mg_s_phi.ml";;
needs "100/dirichlet_lemmas.ml";;
type_invention_error := mg_s_typea_saved_tie;;

let mg_s_typea_saved_interface = !the_interface;;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The module of the complex functions on a torus set: the action, finite    *)
(* sums in submodules and under homomorphisms, the expansion of a            *)
(* homomorphism along the indicator functions of the points.                 *)
(* ------------------------------------------------------------------------- *)

let MGSA_FUN_ACT = prove
 (`!m (xs:P->bool) a s (ph:P->complex) x.
        x IN xs
        ==> mgs_fun_act m a xs s ph x =
            ph (a (group_inv (general_linear_group (integer_mod_ring m)) s)
                  x)`,
  SIMP_TAC[mgs_fun_act; RESTRICTION; MLSHAP_GL_INV]);;

let MGSA_FUN_MODULE = prove
 (`!m (xs:P->bool) a x0.
        mgs_torus_set m xs a x0
        ==> group_module complex_ring
              (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs)`,
  REWRITE_TAC[mgs_torus_set] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_PERMUTATION_FUNCTIONS THEN
  EXISTS_TAC `a:int^2^2->P->P` THEN
  ASM_REWRITE_TAC[mgs_fun_act; MLSHAP_GL_INV]);;

let MGSA_IN_CARRIER = prove
 (`!(xs:P->bool) (fn:P->complex).
        RESTRICTION xs fn IN
      group_carrier(FST(product_module xs (\x:P. ring_module complex_ring)))`,
  REWRITE_TAC[PERMUTATION_MODULE_CARRIER; COMPLEX_RING_CLAUSES; IN_UNIV;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let MGSA_PHI_IN_CARRIER = prove
 (`!m n k c (xs:P->bool) a x0 f z.
        mgs_phi m n k c xs a x0 f z IN
      group_carrier(FST(product_module xs (\x:P. ring_module complex_ring)))`,
  REWRITE_TAC[mgs_phi; MGSA_IN_CARRIER]);;

let MGSA_SUBMODULE_VSUM = prove
 (`!(xs:P->bool) wt (fam:I->P->complex) s.
        submodule complex_ring
          (product_module xs (\x:P. ring_module complex_ring)) wt /\
        FINITE s /\ (!i. i IN s ==> fam i IN wt)
        ==> RESTRICTION xs (\x. vsum s (\i. fam i x)) IN wt`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBMODULE_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o CONJUNCT1) MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `s:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `RESTRICTION xs (\x:P. (fam:I->P->complex) j x + vsum s (\i. fam i x)) =
    group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
      (fam j) (RESTRICTION xs (\x. vsum s (\i. fam i x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "ih" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let MGSA_HOM_VSUM = prove
 (`!(xs:P->bool) e (fam:I->P->complex) s.
        group_homomorphism
          (FST(product_module xs (\x:P. ring_module complex_ring)),
           FST(product_module xs (\x:P. ring_module complex_ring))) e /\
        FINITE s /\
        (!i. i IN s
             ==> fam i IN
                 group_carrier
                  (FST(product_module xs (\x:P. ring_module complex_ring))))
        ==> e (RESTRICTION xs (\x. vsum s (\i. fam i x))) =
            RESTRICTION xs (\x. vsum s (\i. e (fam i) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") MP_TAC) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:I->bool`,`s:I->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    USE_THEN "hom" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
      REWRITE_RULE[group_homomorphism]) THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:I`; `s:I->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  REMOVE_THEN "ih" (fun th ->
    FIRST_ASSUM(LABEL_TAC "ihe" o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `RESTRICTION xs (\x:P. (fam:I->P->complex) j x + vsum s (\i. fam i x)) =
    group_mul (FST(product_module xs (\x:P. ring_module complex_ring)))
      (fam j) (RESTRICTION xs (\x. vsum s (\i. fam i x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  USE_THEN "hom" (MP_TAC o SPECL
   [`(fam:I->P->complex) j`;
    `RESTRICTION xs (\x:P. vsum s (\i:I. (fam:I->P->complex) i x))`] o
    last o CONJUNCTS o REWRITE_RULE[group_homomorphism]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MGSA_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "ihe" SUBST1_TAC THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
              RESTRICTION_EXTENSION] THEN
  SIMP_TAC[RESTRICTION]);;

let MGSA_HOM_EXPAND = prove
 (`!(xs:P->bool) e ph y.
        FINITE xs /\
        module_homomorphism complex_ring
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring)) e /\
        ph IN group_carrier
               (FST(product_module xs (\x:P. ring_module complex_ring))) /\
        y IN xs
        ==> e ph y =
            vsum xs (\x. ph x *
                         e (RESTRICTION xs
                             (\w. if w = x then Cx(&1) else Cx(&0))) y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MODULE_HOMOMORPHISM_GEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "lin"))
   (CONJUNCTS_THEN2 (LABEL_TAC "ph") ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `(ph:P->complex) =
    RESTRICTION xs
     (\w. vsum xs
           (\x. SND(product_module xs (\x:P. ring_module complex_ring))
                 (ph x)
                 (RESTRICTION xs (\w. if w = x then Cx(&1) else Cx(&0)))
                 w))`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th])
  THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    USE_THEN "ph" (STRIP_ASSUME_TAC o
      REWRITE_RULE[PERMUTATION_MODULE_CARRIER]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:P` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    ASM_SIMP_TAC[RESTRICTION] THEN
    TRANS_TAC EQ_TRANS
     `vsum xs (\x:P. if x = w then (ph:P->complex) w else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ASM_CASES_TAC `w:P = x` THENL
       [ASM_REWRITE_TAC[COMPLEX_MUL_RID];
        ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_VEC_0]];
      REWRITE_TAC[VSUM_DELTA] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`xs:P->bool`; `e:(P->complex)->(P->complex)`;
    `\x:P. SND(product_module xs (\x:P. ring_module complex_ring))
            ((ph:P->complex) x)
            (RESTRICTION xs (\w. if w = x then Cx(&1) else Cx(&0)))`;
    `xs:P->bool`] MGSA_HOM_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  USE_THEN "lin" (MP_TAC o SPECL
   [`(ph:P->complex) x`;
    `RESTRICTION xs (\w:P. if w = x then Cx(&1) else Cx(&0))`]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; MGSA_IN_CARRIER] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
  ASM_SIMP_TAC[RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* The old part: the sums of the forms f(e z), e dividing d.                 *)
(* ------------------------------------------------------------------------- *)

(* The slash of f(e z) by an element y of Gamma_0(n e) is the slash of f by  *)
(* y' = diag(e,1) y diag(e,1)^-1, taken at e z.                              *)
let MGSA_DILATION_CONJ = prove
 (`!n e y.
        ~(e = 0) /\ y IN congruence_subgroup_0 (n * e)
        ==> ?y'. y' IN congruence_subgroup_0 n /\
                 y'$1$1 = y$1$1 /\ y'$2$2 = y$2$2 /\
                 ring_matrix_mul integer_ring
                   (ring_mat2 (&e) (&0) (&0) (&1)) y =
                 ring_matrix_mul integer_ring
                   y' (ring_mat2 (&e) (&0) (&0) (&1)) /\
                 !k f z. z IN upper_halfplane
                         ==> modular_slash k y (\z. f(Cx(&e) * z)) z =
                             modular_slash k y' f (Cx(&e) * z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `y':int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP CONGRUENCE_SUBGROUP_0_DILATION) THEN
  EXISTS_TAC `y':int^2^2` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_matrix_det integer_ring (y:int^2^2) = &1 /\
    ring_matrix_det integer_ring (y':int^2^2) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `ring_mat2 (&e) (&0) (&0) (&1):int^2^2`; `y:int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  MP_TAC(ISPECL
   [`k:int`; `y':int^2^2`; `ring_mat2 (&e) (&0) (&0) (&1):int^2^2`;
    `f:complex->complex`; `z:complex`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[MODULAR_SLASH_DILATION; INTEGER_MATRIX_DET_MAT2;
                  INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT;
                  LT_NZ; ARITH_EQ] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[]);;

(* The law of the sum of the forms f(e z), e dividing d, on Gamma_0(nn d).   *)
let MGSA_OLD_LAW = prove
 (`!nn k (chi:int->complex) f d cf fo.
        ~(d = 0) /\
        (!y t. y IN congruence_subgroup_0 nn /\ t IN upper_halfplane
               ==> modular_slash k y f t = chi(y$2$2) * f t) /\
        (!z. z IN upper_halfplane
             ==> fo z = vsum {e | e divides d} (\e. cf e * f(Cx(&e) * z)))
        ==> !y t. y IN congruence_subgroup_0 (nn * d) /\
                  t IN upper_halfplane
                  ==> modular_slash k y fo t = chi(y$2$2) * fo t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "law") (LABEL_TAC "fo"))) THEN
  MAP_EVERY X_GEN_TAC [`y:int^2^2`; `t:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN `fractional_linear y t IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {e | e divides d}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH] THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL;
               GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(e = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides d` THEN
    ASM_REWRITE_TAC[DIVIDES_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPECL [`nn:num`; `e:num`; `y:int^2^2`] MGSA_DILATION_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `congruence_subgroup_0 (nn * d) SUBSET congruence_subgroup_0 (nn * e)`
    MP_TAC THENL
     [REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET] THEN
      UNDISCH_TAC `e divides d` THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC)
       (MP_TAC o SPECL [`k:int`; `f:complex->complex`; `t:complex`])))))) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "law" (MP_TAC o SPECL [`y':int^2^2`; `Cx(&e) * t`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[MODULAR_SLASH] THEN
  DISCH_THEN(fun th ->
    REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM complex_div; th]) THEN
  CONV_TAC COMPLEX_RING);;

(* The function PHI of the sum of the forms f(e z) at the level n d, at a    *)
(* point x, is the sum of the values of the functions PHI of f at the level  *)
(* n at e z and at the points diag(e,1) x.                                   *)
let MGSA_OLD_POINT = prove
 (`!q n k c f d cf fo c2 z x.
        prime q /\ ~(n = 0) /\ ~(q divides n) /\
        dirichlet_character n c /\
        (!y t. y IN congruence_subgroup_0 (n * q EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        ~(d = 0) /\ coprime(d,q) /\
        (!j. coprime(j,n * d) ==> c2 j = c j) /\
        (!z. z IN upper_halfplane
             ==> fo z = vsum {e | e divides d} (\e. cf e * f(Cx(&e) * z))) /\
        z IN upper_halfplane /\ x IN ml_line_pairs q
        ==> mgs_phi q (n * d) k c2 (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) fo z x =
            vsum {e | e divides d}
             (\e. cf e *
                  mgs_phi q n k c (ml_line_pairs q) (mgs_pairs_act q)
                    (ml_line_pairs_base q) f (Cx(&e) * z)
                    (mgs_pairs_act q
                      (ring_matrix_map (ring_of_int (integer_mod_ring q))
                        (ring_mat2 (&e) (&0) (&0) (&1))) x))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c2")
      (CONJUNCTS_THEN2 (LABEL_TAC "fo") (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `coprime(q:num,d)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[COPRIME_SYM] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(q = 0) /\ coprime(q,n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n * d = 0) /\ coprime(q,n * d)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; COPRIME_RMUL]; ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "tor")] THEN
  MP_TAC(ISPECL
   [`q:num`; `n * d:num`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `x:(int^2->bool)#(int^2->bool)`]
   MGSP_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier modular_group /\
    group_inv modular_group s IN group_carrier modular_group /\
    group_inv modular_group s IN congruence_subgroup_0 (n * d)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `congruence_subgroup_0 (n * d)`;
                   `s:int^2^2`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 (n * d)` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n * q EXP 2`; `k:int`; `\y:int. (c:num->complex)(num_of_int(y rem &n))`;
    `f:complex->complex`; `d:num`; `cf:num->complex`; `fo:complex->complex`]
   MGSA_OLD_LAW) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(n * q EXP 2) * d = (n * d) * q EXP 2` SUBST1_TAC THENL
   [REWRITE_TAC[MULT_AC]; DISCH_THEN(LABEL_TAC "lawo")] THEN
  MP_TAC(ISPECL
   [`q:num`; `n * d:num`; `n:num`; `k:int`; `c:num->complex`;
    `c2:num->complex`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `fo:complex->complex`; `s:int^2^2`;
    `z:complex`] MGSP_PHI_VALUE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear (group_inv modular_group s) z IN upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH] THEN
  SUBGOAL_THEN
   `fo (fractional_linear (group_inv modular_group s) z / Cx(&q)) =
    vsum {e | e divides d}
         (\e. cf e *
              f(Cx(&e) *
                fractional_linear (group_inv modular_group s) z / Cx(&q)))`
  SUBST1_TAC THENL
   [REMOVE_THEN "fo" MATCH_MP_TAC THEN
    MATCH_MP_TAC MGSP_DIV_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {e | e divides d}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_DIVISORS]; ALL_TAC] THEN
  ASM_SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL;
               GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `e:num` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(e = 0) /\ coprime(q,e)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides d` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      UNDISCH_TAC `coprime(q:num,d)` THEN UNDISCH_TAC `e divides d` THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `e:num`; `group_inv modular_group (s:int^2^2)`]
    MGSA_DILATION_CONJ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `congruence_subgroup_0 (n * d) SUBSET congruence_subgroup_0 (n * e)`
    MP_TAC THENL
     [REWRITE_TAC[CONGRUENCE_SUBGROUP_0_SUBSET] THEN
      UNDISCH_TAC `e divides d` THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y':int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "y11") (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "mat")
       (LABEL_TAC "sl" o SPECL
         [`k:int`; `\t:complex. (f:complex->complex)(t / Cx(&q))`;
          `z:complex`])))))) THEN
  SUBGOAL_THEN
   `(y':int^2^2) IN group_carrier modular_group /\
    group_inv modular_group y' IN group_carrier modular_group /\
    group_inv modular_group y' IN congruence_subgroup_0 n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`modular_group`; `congruence_subgroup_0 n`;
                   `y':int^2^2`] IN_SUBGROUP_INV) THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC `(y':int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`q:num`; `ring_mat2 (&e) (&0) (&0) (&1):int^2^2`; `y':int^2^2`;
    `group_inv modular_group (s:int^2^2)`] MGSP_CONJ_BASE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MGSP_RED_DIAG_FIX THEN
    ASM_REWRITE_TAC[COPRIME_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `n:num`; `k:int`; `c:num->complex`;
    `c:num->complex`; `ml_line_pairs q`; `mgs_pairs_act q`;
    `ml_line_pairs_base q`; `f:complex->complex`;
    `group_inv modular_group (y':int^2^2)`; `Cx(&e) * z`]
   MGSP_PHI_VALUE_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE; DIVIDES_REFL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GROUP_INV_INV; MODULAR_GROUP_INV_COMPONENT] THEN
  REMOVE_THEN "sl" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MODULAR_SLASH; complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* A submodule stable under the group holds the combinations of translates   *)
(* of its elements.                                                          *)
let MGSA_SUBMODULE_COMBINATION = prove
 (`!m (xs:P->bool) a x0 wt (s:I->bool) cf gf yf.
        mgs_torus_set m xs a x0 /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        FINITE s /\
        (!i. i IN s
             ==> gf i IN group_carrier
                          (general_linear_group (integer_mod_ring m)) /\
                 yf i IN wt)
        ==> RESTRICTION xs
             (\x. vsum s (\i. cf i * yf i (a (gf i) x))) IN wt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2
   (LABEL_TAC "wt") (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "el")))) THEN
  USE_THEN "wt" (ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[group_submodule]) THEN
  USE_THEN "wt" (LABEL_TAC "act" o CONJUNCT2 o
    REWRITE_RULE[group_submodule]) THEN
  USE_THEN "wt" (LABEL_TAC "smul" o CONJUNCT2 o CONJUNCT1 o
    REWRITE_RULE[group_submodule; SUBMODULE_GEN]) THEN
  SUBGOAL_THEN
   `RESTRICTION xs
     (\x:P. vsum s (\i:I. cf i * (yf:I->P->complex) i (a (gf i) x))) =
    RESTRICTION xs
     (\x. vsum s
       (\i. SND(product_module xs (\x:P. ring_module complex_ring)) (cf i)
              (mgs_fun_act m a xs
                (group_inv (general_linear_group (integer_mod_ring m))
                           (gf i))
                (yf i)) x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `x:P` THEN
    DISCH_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `i:I` THEN
    DISCH_TAC THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
    REMOVE_THEN "el" (MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RESTRICTION; MGSA_FUN_ACT; GROUP_INV_INV];
    ALL_TAC] THEN
  MATCH_MP_TAC MGSA_SUBMODULE_VSUM THEN ASM_REWRITE_TAC[ETA_AX] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  REMOVE_THEN "el" (MP_TAC o SPEC `i:I`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN USE_THEN "smul" MATCH_MP_TAC THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  USE_THEN "act" MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_INV]);;

let MG_S_PROP_A_OLD = prove
 (`!q n k c f d cf fo c2.
     prime q /\ ~(n = 0) /\ ~(q divides n) /\ &1 <= k /\
     dirichlet_character n c /\
     f IN hecke_newforms k (n * q EXP 2) /\
     (!y t. y IN congruence_subgroup_0 (n * q EXP 2) /\ t IN upper_halfplane
       ==> modular_slash k y f t = c(num_of_int(y$2$2 rem &(n))) * f t) /\
     ~(d = 0) /\ coprime(d,q) /\
     (!j. coprime(j,n * d) ==> c2 j = c j) /\
     (!z. z IN upper_halfplane
          ==> fo z = vsum {e | e divides d} (\e. cf e * f(Cx(&e) * z)))
     ==> !z. z IN upper_halfplane
             ==> mgs_phi q (n * d) k c2 (ml_line_pairs q) (mgs_pairs_act q)
               (ml_line_pairs_base q) fo z IN
                 mgs_type q n k c (ml_line_pairs q) (mgs_pairs_act q)
                   (ml_line_pairs_base q) f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "c2")
        (LABEL_TAC "fo"))))))))))) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[mgs_type; IN_INTERS; IN_ELIM_THM] THEN
  X_GEN_TAC `wt:((int^2->bool)#(int^2->bool)->complex)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "wt") (LABEL_TAC "inwt")) THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "tor")] THEN
  SUBGOAL_THEN
   `mgs_phi q (n * d) k c2 (ml_line_pairs q) (mgs_pairs_act q)
      (ml_line_pairs_base q) fo z =
    RESTRICTION (ml_line_pairs q)
     (\x. vsum {e | e divides d}
           (\e. cf e *
                mgs_phi q n k c (ml_line_pairs q) (mgs_pairs_act q)
                  (ml_line_pairs_base q) f (Cx(&e) * z)
                  (mgs_pairs_act q
                    (ring_matrix_map (ring_of_int (integer_mod_ring q))
                      (ring_mat2 (&e) (&0) (&0) (&1))) x)))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[RESTRICTION_UNIQUE] THEN
    MP_TAC(ISPECL
     [`q:num`; `n * d:num`; `k:int`; `c2:num->complex`; `ml_line_pairs q`;
      `mgs_pairs_act q`; `ml_line_pairs_base q`; `fo:complex->complex`;
      `z:complex`] MGSA_PHI_IN_CARRIER) THEN
    REWRITE_TAC[PERMUTATION_MODULE_CARRIER] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
    X_GEN_TAC `x:(int^2->bool)#(int^2->bool)` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MGSA_OLD_POINT THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`; `ml_line_pairs_base q`;
    `wt:((int^2->bool)#(int^2->bool)->complex)->bool`;
    `{e:num | e divides d}`; `cf:num->complex`;
    `\e:num. ring_matrix_map (ring_of_int (integer_mod_ring q))
              (ring_mat2 (&e) (&0) (&0) (&1)):int^2^2`;
    `\e:num. mgs_phi q n k c (ml_line_pairs q) (mgs_pairs_act q)
              (ml_line_pairs_base q) f (Cx(&e) * z)`]
   MGSA_SUBMODULE_COMBINATION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_DIVISORS; IN_ELIM_THM] THEN
  X_GEN_TAC `e:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(e = 0) /\ coprime(q,e)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `0 divides d` THEN
      ASM_REWRITE_TAC[DIVIDES_ZERO];
      UNDISCH_TAC `coprime(d:num,q)` THEN UNDISCH_TAC `e divides d` THEN
      CONV_TAC NUMBER_RULE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`q:num`; `e:num`; `1`] MGSP_RED_DIAG_FIX) THEN
    ASM_REWRITE_TAC[COPRIME_1] THEN SIMP_TAC[];
    USE_THEN "inwt" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]]);;

(* ------------------------------------------------------------------------- *)
(* The dilated representatives [a, m b; 0, d] of the Hecke operator T_l, for *)
(* l prime to m: they reduce to diagonal matrices modulo m, and right        *)
(* multiplication by Gamma_0(n) permutes them up to Gamma_0(n) on the left.  *)
(* ------------------------------------------------------------------------- *)

let MGSA_TW = prove
 (`!m l. ~(l = 0) /\ coprime(l,m)
         ==> ?tw. tw permutes hecke_matrices l /\
                  !gh. gh IN hecke_matrices l
                      ==> (tw gh)$1$1 = gh$1$1 /\
                          ?t. ring_mat2 (gh$1$1) (&m * gh$1$2) (&0) (gh$2$2) =
                              ring_matrix_mul integer_ring
                                (ring_mat2 (&1) t (&0) (&1)) (tw gh)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\gh:int^2^2.
        if gh IN hecke_matrices l
        then ring_mat2 (gh$1$1) ((&m * gh$1$2) rem gh$2$2) (&0) (gh$2$2)
        else gh` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `l:num` FINITE_HECKE_MATRICES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC I [MATCH_MP PERMUTES_FINITE_INJECTIVE th]) THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[];
      X_GEN_TAC `gh:int^2^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
       (X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC)) o
       GEN_REWRITE_RULE I [IN_HECKE_MATRICES]) THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
      SUBGOAL_THEN `~(a = 0) /\ ~(d = 0)` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[MULT_CLAUSES]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_HECKE_MATRICES_MAT2] THEN
      ASM_SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_OF_NUM_LT; INT_OF_NUM_EQ;
                   INT_OF_NUM_MUL; LT_NZ];
      MAP_EVERY X_GEN_TAC [`g1:int^2^2`; `g2:int^2^2`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(g2:int^2^2) IN hecke_matrices l` THEN
      UNDISCH_TAC `(g1:int^2^2) IN hecke_matrices l` THEN
      REWRITE_TAC[IN_HECKE_MATRICES] THEN
      DISCH_THEN(X_CHOOSE_THEN `a1:num` (X_CHOOSE_THEN `b1:num`
       (X_CHOOSE_THEN `d1:num` STRIP_ASSUME_TAC))) THEN
      DISCH_THEN(X_CHOOSE_THEN `a2:num` (X_CHOOSE_THEN `b2:num`
       (X_CHOOSE_THEN `d2:num` STRIP_ASSUME_TAC))) THEN
      ASM_REWRITE_TAC[RING_MAT2_COMPONENT; RING_MAT2_EQ; INT_OF_NUM_EQ] THEN
      DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC
       (CONJUNCTS_THEN2 MP_TAC SUBST_ALL_TAC)) THEN
      REWRITE_TAC[INT_REM_EQ; INT_OF_NUM_MUL; GSYM num_congruent] THEN
      DISCH_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `d2:num` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `coprime(m:num,d2)` MP_TAC THENL
       [UNDISCH_TAC `coprime(l:num,m)` THEN EXPAND_TAC "l" THEN
        CONV_TAC NUMBER_RULE;
        UNDISCH_TAC `(m * b1 == m * b2) (mod d2)` THEN
        CONV_TAC NUMBER_RULE]];
    X_GEN_TAC `gh:int^2^2` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT] THEN
    EXISTS_TAC `(&m * (gh:int^2^2)$1$2) div gh$2$2` THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ] THEN
    MP_TAC(SPECL [`&m * (gh:int^2^2)$1$2`; `(gh:int^2^2)$2$2`]
      INT_DIVISION_SIMP) THEN
    CONV_TAC INT_RING]);;

let MGSA_UNIP_22 = prove
 (`!(hz:int^2^2) t1 t2.
        (ring_matrix_mul integer_ring
          (ring_matrix_mul integer_ring (ring_mat2 (&1) t1 (&0) (&1)) hz)
          (ring_mat2 (&1) t2 (&0) (&1)))$2$2 =
        hz$2$1 * t2 + hz$2$2`,
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2;
              RING_MAT2_COMPONENT] THEN
  CONV_TAC INT_RING);;

let MGSA_DIL_PERMUTES = prove
 (`!m n l s.
        ~(l = 0) /\ coprime(l,m) /\ coprime(l,n) /\
        s IN congruence_subgroup_0 n
        ==> ?p. p permutes hecke_matrices l /\
                !gh. gh IN hecke_matrices l
                    ==> ?h. h IN congruence_subgroup_0 n /\
                            (h$2$2 * gh$1$1 == (p gh)$1$1 * s$2$2) (mod &n) /\
                            ring_matrix_mul integer_ring
                              (ring_mat2 (gh$1$1) (&m * gh$1$2) (&0) (gh$2$2))
                              s =
                            ring_matrix_mul integer_ring h
                              (ring_mat2 ((p gh)$1$1) (&m * (p gh)$1$2) (&0)
                                         ((p gh)$2$2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `l:num`] MGSA_TW) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tw:int^2^2->int^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "twp") (LABEL_TAC "tw"))) THEN
  SUBGOAL_THEN `!gh:int^2^2. gh IN hecke_matrices l ==> coprime(gh$1$1,&n)`
  (LABEL_TAC "cop") THENL
   [GEN_TAC THEN REWRITE_TAC[IN_HECKE_MATRICES] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; GSYM num_coprime] THEN
    UNDISCH_TAC `coprime(l:num,n)` THEN EXPAND_TAC "l" THEN
    CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{gh:int^2^2 | gh IN hecke_matrices l /\ coprime(gh$1$1,&n)} =
    hecke_matrices l`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `l:num`; `s:int^2^2`]
    HECKE_MATRICES_LEVEL_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p0:int^2^2->int^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "p0p") (LABEL_TAC "p0"))) THEN
  EXISTS_TAC `inverse (tw:int^2^2->int^2^2) o (p0:int^2^2->int^2^2) o tw` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PERMUTES_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC PERMUTES_COMPOSE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PERMUTES_INVERSE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `gh:int^2^2` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(tw:int^2^2->int^2^2) gh IN hecke_matrices l /\
    (p0:int^2^2->int^2^2) (tw gh) IN hecke_matrices l /\
    inverse tw (p0 (tw gh)) IN hecke_matrices l /\
    tw (inverse tw (p0 (tw gh))) = p0 (tw gh)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "twp" (fun th -> REWRITE_TAC
     [MATCH_MP PERMUTES_IN_IMAGE th;
      MATCH_MP PERMUTES_IN_IMAGE (MATCH_MP PERMUTES_INVERSE th);
      MATCH_MP PERMUTES_INVERSES th]) THEN
    USE_THEN "p0p" (fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
    USE_THEN "twp" (fun th ->
      REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `g2:int^2^2 = inverse (tw:int^2^2->int^2^2) (p0 (tw (gh:int^2^2)))` THEN
  USE_THEN "p0" (MP_TAC o SPEC `(tw:int^2^2->int^2^2) gh`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "cop" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hz:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "cg") (LABEL_TAC "E0")))) THEN
  REMOVE_THEN "tw" (fun th ->
    MP_TAC(SPEC `g2:int^2^2` th) THEN MP_TAC(SPEC `gh:int^2^2` th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1")
   (X_CHOOSE_THEN `t1:int` (LABEL_TAC "d1"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a2")
   (X_CHOOSE_THEN `t2:int` (LABEL_TAC "d2"))) THEN
  EXISTS_TAC
   `ring_matrix_mul integer_ring
      (ring_matrix_mul integer_ring (ring_mat2 (&1) t1 (&0) (&1)) hz)
      (ring_mat2 (&1) (--t2) (&0) (&1)):int^2^2` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM MODULAR_GROUP_MUL] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                CONGRUENCE_SUBGROUP_0_TRANSLATION] THEN
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN
    ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                    CONGRUENCE_SUBGROUP_0_TRANSLATION];
    REWRITE_TAC[MGSA_UNIP_22] THEN
    USE_THEN "a1" (SUBST1_TAC o SYM) THEN
    USE_THEN "a2" (SUBST1_TAC o SYM) THEN
    USE_THEN "cg" MP_TAC THEN
    UNDISCH_TAC `(hz:int^2^2) IN congruence_subgroup_0 n` THEN
    REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC INTEGER_RULE;
    USE_THEN "d1" SUBST1_TAC THEN USE_THEN "d2" SUBST1_TAC THEN
    REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN
    USE_THEN "E0" SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
    SUBGOAL_THEN
     `ring_matrix_mul integer_ring
        (ring_mat2 (&1) (--t2) (&0) (&1)) (ring_mat2 (&1) t2 (&0) (&1)) =
      ring_matrix_1 integer_ring`
    SUBST1_TAC THENL
     [REWRITE_TAC[INTEGER_MATRIX_MUL_MAT2; INTEGER_MATRIX_1_MAT2;
                  RING_MAT2_EQ] THEN
      INT_ARITH_TAC;
      REWRITE_TAC[INTEGER_MATRIX_MUL_LID]]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke relation T_l f = a_l f of a newform of level n m^2, for l prime *)
(* to m n, in terms of f(t/m) and the dilated representatives.               *)
(* ------------------------------------------------------------------------- *)

let MGSA_HECKE_DILATE = prove
 (`!m n k c f l t.
        ~(m = 0) /\ ~(n = 0) /\ dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        ~(l = 0) /\ coprime(l,m * n) /\ t IN upper_halfplane
        ==> vsum (hecke_matrices l)
              (\b. c(num_of_int(b$1$1)) *
                   modular_slash k
                     (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))
                     (\w. f(w / Cx(&m))) t) =
            qcoefficient (&1) f l / complex_zpow (Cx(&l)) (k - &1) *
            f(t / Cx(&m))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  SUBGOAL_THEN
   `~(n * m EXP 2 = 0) /\ n divides n * m EXP 2 /\ coprime(l,n * m EXP 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN REWRITE_TAC[EXP_2] THEN
    UNDISCH_TAC `coprime(l,m * n)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?cn. dirichlet_character (n * m EXP 2) cn /\
         !j. coprime(j,n * m EXP 2) ==> cn j = (c:num->complex) j`
  (X_CHOOSE_THEN `cn:num->complex`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cn"))) THENL
   [EXISTS_TAC
     `\j. if coprime(j,n * m EXP 2) then (c:num->complex) j else Cx(&0)` THEN
    SIMP_TAC[] THEN MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `f IN modular_forms_character k (n * m EXP 2) cn`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HECKE_NEWFORMS_IMP_MODULAR_FORMS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:int^2^2`; `w:complex`] THEN STRIP_TAC THEN
    USE_THEN "law" (MP_TAC o SPECL [`y:int^2^2`; `w:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`n * m EXP 2`; `y:int^2^2`]
      CONGRUENCE_SUBGROUP_0_COPRIME) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `t / Cx(&m) IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC MGSP_DIV_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n * m EXP 2`; `l:num`; `k:int`; `cn:num->complex`;
    `f:complex->complex`; `t / Cx(&m)`] HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`n * m EXP 2`; `l:num`; `k:int`; `f:complex->complex`; `t / Cx(&m)`]
   HECKE_OPERATOR_LEVEL_HECKE_NEWFORMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(LABEL_TAC "hk") THEN
  SUBGOAL_THEN
   `vsum (hecke_matrices l)
      (\b. c(num_of_int(b$1$1)) *
           modular_slash k (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))
                         (\w. f(w / Cx(&m))) t) =
    vsum (hecke_matrices l)
      (\gh. cn(num_of_int(gh$1$1)) * modular_slash k gh f (t / Cx(&m)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int^2^2` THEN
    REWRITE_TAC[IN_HECKE_MATRICES] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:num` (X_CHOOSE_THEN `b1:num`
      (X_CHOOSE_THEN `d1:num` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
    SUBGOAL_THEN `(cn:num->complex) a1 = c a1` SUBST1_TAC THENL
     [USE_THEN "cn" MATCH_MP_TAC THEN
      UNDISCH_TAC `coprime(l,n * m EXP 2)` THEN EXPAND_TAC "l" THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
                INT_OF_NUM_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    SUBGOAL_THEN `~(Cx(&m) = Cx(&0)) /\ ~(Cx(&d1) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(l = 0)` THEN EXPAND_TAC "l" THEN
      SIMP_TAC[MULT_EQ_0; DE_MORGAN_THM];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(complex_zpow (Cx(&l)) (k - &1) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    USE_THEN "hk" MP_TAC THEN
    SPEC_TAC
     (`vsum (hecke_matrices l)
         (\gh. (cn:num->complex)(num_of_int(gh$1$1)) *
               modular_slash k gh f (t / Cx(&m)))`,
      `vs:complex`) THEN
    GEN_TAC THEN CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts: reductions of integer matrices, the dilated              *)
(* representatives modulo m, a congruence of character values, a             *)
(* conjugation of matrices, sums over a permuted set.                        *)
(* ------------------------------------------------------------------------- *)

let MGSA_RED_IN_GL = prove
 (`!m (gh:int^2^2).
        coprime(ring_matrix_det integer_ring gh,&m)
        ==> ring_matrix_map (ring_of_int (integer_mod_ring m)) gh IN
            group_carrier(general_linear_group (integer_mod_ring m))`,
  GEN_TAC THEN REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_DET_MAT2] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[RING_MATRIX_MAP_MAT2; IN_GENERAL_LINEAR_GROUP_MAT2; RING_OF_INT;
              GSYM RING_OF_INT_MUL; GSYM RING_OF_INT_SUB] THEN
  REWRITE_TAC[INTEGER_MOD_RING_UNIT; RING_OF_INT] THEN
  ASM_REWRITE_TAC[INTEGER_MOD_RING_OF_INT; INT_COPRIME_LREM]);;

let MGSA_DIL_DET = prove
 (`!m l (b:int^2^2).
        b IN hecke_matrices l
        ==> ring_matrix_det integer_ring
              (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2)) = &l`,
  REWRITE_TAC[IN_HECKE_MATRICES] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[RING_MAT2_COMPONENT; INTEGER_MATRIX_DET_MAT2;
                  INT_MUL_RZERO; INT_SUB_RZERO; INT_OF_NUM_MUL]);;

let MGSA_DIL_RED = prove
 (`!m (xs:P->bool) a x0 l (b:int^2^2).
        mgs_torus_set m xs a x0 /\ coprime(l,m) /\ b IN hecke_matrices l
        ==> ring_matrix_map (ring_of_int (integer_mod_ring m))
              (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2)) IN
            group_carrier(general_linear_group (integer_mod_ring m)) /\
            a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))) x0 = x0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor")
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MGSA_RED_IN_GL THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MGSA_DIL_DET th]) THEN
    ASM_REWRITE_TAC[GSYM num_coprime];
    DISCH_TAC THEN
    USE_THEN "tor" (MP_TAC o SPEC
     `ring_matrix_map (ring_of_int (integer_mod_ring m))
        (ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2)):int^2^2` o
      last o CONJUNCTS o REWRITE_RULE[mgs_torus_set]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[MGSP_RED_OFFDIAGONAL; RING_MAT2_COMPONENT] THEN
    CONV_TAC INTEGER_RULE]);;

let MGSA_CHAR_CONG = prove
 (`!n c x1 y1 x2 y2.
        ~(n = 0) /\ dirichlet_character n c /\
        &(num_of_int y1) = y1 /\ &(num_of_int x2) = x2 /\
        (x1 * y1 == x2 * y2) (mod &n)
        ==> c(num_of_int y1) * c(num_of_int(x1 rem &n)) =
            c(num_of_int(y2 rem &n)) * c(num_of_int x2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `c(num_of_int(y1 rem &n)) = (c:num->complex)(num_of_int y1) /\
    c(num_of_int(x2 rem &n)) = c(num_of_int x2)`
  (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
   [CONJ_TAC THEN MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `y1:int`; `x1:int`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL) THEN
  MP_TAC(SPECL [`n:num`; `c:num->complex`; `y2:int`; `x2:int`]
    DIRICHLET_CHARACTER_NUM_OF_INT_REM_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  UNDISCH_TAC `(x1 * y1 == x2 * y2) (mod (&n:int))` THEN
  CONV_TAC INTEGER_RULE);;

let MGSA_CONJ_INV = prove
 (`!(u:int^2^2) (v:int^2^2) (h:int^2^2) (s:int^2^2).
        h IN group_carrier modular_group /\
        s IN group_carrier modular_group /\
        ring_matrix_mul integer_ring u s = ring_matrix_mul integer_ring h v
        ==> ring_matrix_mul integer_ring (group_inv modular_group h) u =
            ring_matrix_mul integer_ring v (group_inv modular_group s)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_matrix_mul integer_ring (group_inv modular_group h)
      (ring_matrix_mul integer_ring
        (ring_matrix_mul integer_ring (u:int^2^2) s)
        (group_inv modular_group s)):int^2^2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM INTEGER_MATRIX_MUL_ASSOC] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`modular_group`; `s:int^2^2`] GROUP_MUL_RINV) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_MUL; MODULAR_GROUP_ID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_MATRIX_MUL_RID];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[INTEGER_MATRIX_MUL_ASSOC] THEN
    MP_TAC(ISPECL [`modular_group`; `h:int^2^2`] GROUP_MUL_LINV) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_MUL; MODULAR_GROUP_ID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[INTEGER_MATRIX_MUL_LID]]);;

let MGSA_VSUM_PERMUTE = prove
 (`!(p:A->A) s (fn:A->complex).
        FINITE s /\ p permutes s
        ==> vsum s (\x. fn (p x)) = vsum s fn`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:A->A`; `fn:A->complex`; `s:A->bool`] VSUM_IMAGE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PERMUTES_INJECTIVE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP PERMUTES_IMAGE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke relation for the functions PHI: the sum over the dilated        *)
(* representatives b of c(a_b) times the slash by b of PHI(.)(b x), at w, is *)
(* (a_l / l^(k-1)) PHI(w)(x).                                                *)
(* ------------------------------------------------------------------------- *)

let MGSA_PHI_HECKE = prove
 (`!m n k c (xs:P->bool) a x0 f l w x.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        ~(l = 0) /\ coprime(l,m * n) /\ w IN upper_halfplane /\ x IN xs
        ==> vsum (hecke_matrices l)
              (\b. c(num_of_int(b$1$1)) *
                   modular_slash k
                     (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))
                     (\t. mgs_phi m n k c xs a x0 f t
                            (a (ring_matrix_map
                                 (ring_of_int (integer_mod_ring m))
                                 (ring_mat2 (b$1$1) (&m * b$1$2) (&0)
                                            (b$2$2))) x)) w) =
            qcoefficient (&1) f l / complex_zpow (Cx(&l)) (k - &1) *
            mgs_phi m n k c xs a x0 f w x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `coprime(l:num,m) /\ coprime(l,n)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(l,m * n)` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(hecke_matrices l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `x:P`]
   MGSP_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN
   `(s:int^2^2) IN group_carrier modular_group /\
    group_inv modular_group s IN group_carrier modular_group`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    SIMP_TAC[GROUP_INV] THEN
    UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `n:num`; `k:int`; `c:num->complex`; `c:num->complex`;
    `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `s:int^2^2`; `w:complex`] MGSP_PHI_VALUE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`m:num`; `n:num`; `l:num`; `s:int^2^2`]
    MGSA_DIL_PERMUTES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2`
   (CONJUNCTS_THEN2 (LABEL_TAC "perm") (LABEL_TAC "pdec"))) THEN
  MP_TAC(SPEC `m:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
  DISCH_THEN(LABEL_TAC "rin" o CONJUNCT1) THEN
  USE_THEN "tor" (LABEL_TAC "amul" o el 3 o CONJUNCTS o
    REWRITE_RULE[mgs_torus_set; group_action]) THEN
  USE_THEN "tor" (ASSUME_TAC o el 4 o CONJUNCTS o
    REWRITE_RULE[mgs_torus_set; group_action]) THEN
  SUBGOAL_THEN
   `!b. b IN hecke_matrices l
        ==> c(num_of_int(b$1$1)) *
            modular_slash k (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))
              (\t. mgs_phi m n k c (xs:P->bool) a x0 f t
                    (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                         (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2)))
                       (a (ring_matrix_map
                            (ring_of_int (integer_mod_ring m)) s) x0))) w =
            c(num_of_int(s$2$2 rem &n)) *
            c(num_of_int(((p:int^2^2->int^2^2) b)$1$1)) *
            modular_slash k (group_inv modular_group s)
              (modular_slash k
                (ring_mat2 ((p b)$1$1) (&m * (p b)$1$2) (&0) ((p b)$2$2))
                (\t. f(t / Cx(&m)))) w`
  (LABEL_TAC "term") THENL
   [X_GEN_TAC `b:int^2^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:int^2^2->int^2^2) b IN hecke_matrices l`
    ASSUME_TAC THENL
     [USE_THEN "perm" (fun th ->
        REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    REMOVE_THEN "pdec" (MP_TAC o SPEC `b:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `h:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "cg") (LABEL_TAC "E0")))) THEN
    ABBREV_TAC `b2:int^2^2 = (p:int^2^2->int^2^2) b` THEN
    SUBGOAL_THEN
     `(h:int^2^2) IN group_carrier modular_group /\
      group_inv modular_group h IN group_carrier modular_group`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
      SIMP_TAC[GROUP_INV] THEN
      UNDISCH_TAC `(h:int^2^2) IN congruence_subgroup_0 n` THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `l:num`;
      `b2:int^2^2`] MGSA_DIL_RED) THEN
    MP_TAC(ISPECL
     [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `l:num`;
      `b:int^2^2`] MGSA_DIL_RED) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a:int^2^2->P->P)
        (ring_matrix_map (ring_of_int (integer_mod_ring m))
          (ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2)))
        (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
             (s:int^2^2)) x0) =
      a (ring_matrix_map (ring_of_int (integer_mod_ring m)) (h:int^2^2)) x0`
    SUBST1_TAC THENL
     [USE_THEN "amul" (MP_TAC o SPECL
       [`ring_matrix_map (ring_of_int (integer_mod_ring m))
          (ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2)):int^2^2`;
        `ring_matrix_map (ring_of_int (integer_mod_ring m))
          (s:int^2^2):int^2^2`; `x0:P`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "rin" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP; GSYM MGSP_RED_MATRIX_MUL] THEN
      USE_THEN "E0" SUBST1_TAC THEN REWRITE_TAC[MGSP_RED_MATRIX_MUL] THEN
      USE_THEN "amul" (MP_TAC o SPECL
       [`ring_matrix_map (ring_of_int (integer_mod_ring m))
          (h:int^2^2):int^2^2`;
        `ring_matrix_map (ring_of_int (integer_mod_ring m))
          (ring_mat2 ((b2:int^2^2)$1$1) (&m * b2$1$2) (&0) (b2$2$2))
         :int^2^2`;
        `x0:P`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN USE_THEN "rin" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[GENERAL_LINEAR_GROUP] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_matrix_det integer_ring
        (ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2)) = &l /\
      ring_matrix_det integer_ring
        (ring_mat2 ((b2:int^2^2)$1$1) (&m * b2$1$2) (&0) (b2$2$2)) = &l /\
      ring_matrix_det integer_ring (group_inv modular_group (h:int^2^2)) =
      &1 /\
      ring_matrix_det integer_ring (group_inv modular_group (s:int^2^2)) =
      &1`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[MGSA_DIL_DET; GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `fractional_linear
        (ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2)) w IN
      upper_halfplane`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `modular_slash k (ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2))
        (\t. mgs_phi m n k c (xs:P->bool) a x0 f t
               (a (ring_matrix_map (ring_of_int (integer_mod_ring m))
                    (h:int^2^2)) x0)) w =
      c(num_of_int(h$2$2 rem &n)) *
      modular_slash k (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))
        (modular_slash k (group_inv modular_group h) (\t. f(t / Cx(&m)))) w`
    SUBST1_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [MODULAR_SLASH] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [MODULAR_SLASH] THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`m:num`; `n:num`; `n:num`; `k:int`; `c:num->complex`;
        `c:num->complex`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
        `f:complex->complex`; `h:int^2^2`;
        `fractional_linear
          (ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2)) w`]
       MGSP_PHI_VALUE_GEN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[DIVIDES_REFL]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[complex_div; COMPLEX_MUL_ASSOC];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2):int^2^2`;
      `ring_mat2 ((b2:int^2^2)$1$1) (&m * b2$1$2) (&0) (b2$2$2):int^2^2`;
      `h:int^2^2`; `s:int^2^2`] MGSA_CONJ_INV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "E1")] THEN
    MP_TAC(ISPECL
     [`k:int`;
      `ring_mat2 ((b2:int^2^2)$1$1) (&m * b2$1$2) (&0) (b2$2$2):int^2^2`;
      `group_inv modular_group (s:int^2^2)`;
      `\t:complex. (f:complex->complex)(t / Cx(&m))`; `w:complex`]
     MODULAR_SLASH_MUL) THEN
    MP_TAC(ISPECL
     [`k:int`; `group_inv modular_group (h:int^2^2)`;
      `ring_mat2 ((b:int^2^2)$1$1) (&m * b$1$2) (&0) (b$2$2):int^2^2`;
      `\t:complex. (f:complex->complex)(t / Cx(&m))`; `w:complex`]
     MODULAR_SLASH_MUL) THEN
    ASM_REWRITE_TAC[INT_OF_NUM_LT; LT_NZ; ARITH] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC MGSA_CHAR_CONG THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`l:num`; `b2:int^2^2`] HECKE_MATRICES_NUM_OF_INT) THEN
    MP_TAC(SPECL [`l:num`; `b:int^2^2`] HECKE_MATRICES_NUM_OF_INT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum (hecke_matrices l)
      (\b. c(num_of_int((s:int^2^2)$2$2 rem &n)) *
           c(num_of_int(((p:int^2^2->int^2^2) b)$1$1)) *
           modular_slash k (group_inv modular_group s)
             (modular_slash k
               (ring_mat2 ((p b)$1$1) (&m * (p b)$1$2) (&0) ((p b)$2$2))
               (\t. f(t / Cx(&m)))) w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int^2^2` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "term" MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`p:int^2^2->int^2^2`; `hecke_matrices l`;
    `\gh:int^2^2. c(num_of_int((s:int^2^2)$2$2 rem &n)) *
                 c(num_of_int(gh$1$1)) *
                 modular_slash k (group_inv modular_group s)
                   (modular_slash k
                     (ring_mat2 (gh$1$1) (&m * gh$1$2) (&0) (gh$2$2))
                     (\t. f(t / Cx(&m)))) w`]
   MGSA_VSUM_PERMUTE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `vsum (hecke_matrices l)
      (\gh. c(num_of_int((s:int^2^2)$2$2 rem &n)) *
           c(num_of_int(gh$1$1)) *
           modular_slash k (group_inv modular_group s)
             (modular_slash k (ring_mat2 (gh$1$1) (&m * gh$1$2) (&0) (gh$2$2))
                (\t. f(t / Cx(&m)))) w) =
    c(num_of_int(s$2$2 rem &n)) *
    modular_slash k (group_inv modular_group s)
      (\t. vsum (hecke_matrices l)
            (\gh. c(num_of_int(gh$1$1)) *
                 modular_slash k
                   (ring_mat2 (gh$1$1) (&m * gh$1$2) (&0) (gh$2$2))
                   (\t. f(t / Cx(&m))) t)) w`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[MODULAR_SLASH_VSUM; MODULAR_SLASH_CMUL;
                 VSUM_COMPLEX_LMUL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash k (group_inv modular_group (s:int^2^2))
      (\t. vsum (hecke_matrices l)
            (\gh. c(num_of_int(gh$1$1)) *
                 modular_slash k
                   (ring_mat2 (gh$1$1) (&m * gh$1$2) (&0) (gh$2$2))
                   (\t. f(t / Cx(&m))) t)) w =
    modular_slash k (group_inv modular_group s)
      (\t. qcoefficient (&1) f l / complex_zpow (Cx(&l)) (k - &1) *
           f(t / Cx(&m))) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MODULAR_SLASH_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MGSA_HECKE_DILATE THEN EXISTS_TAC `n:num` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[MODULAR_SLASH_CMUL] THEN REWRITE_TAC[COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* An equivariant endomorphism e of the functions on a torus set, applied to *)
(* PHI and evaluated at the base point: h(z) = e(PHI(z))(x0). Its law under  *)
(* the elements of Gamma_0(n) that are diagonal modulo m.                    *)
(* ------------------------------------------------------------------------- *)

let MGSA_H_LAW = prove
 (`!m n k c (xs:P->bool) a x0 f e u w.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e /\
        u IN congruence_subgroup_0 n /\
        &m divides u$1$2 /\ &m divides u$2$1 /\ w IN upper_halfplane
        ==> e (mgs_phi m n k c xs a x0 f (fractional_linear u w)) x0 =
            complex_zpow (automorphy_factor u w) k *
            c(num_of_int(u$2$2 rem &n)) *
            e (mgs_phi m n k c xs a x0 f w) x0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "law")
     (CONJUNCTS_THEN2 (LABEL_TAC "ehom") (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  USE_THEN "ehom" (fun th ->
    let th1 = REWRITE_RULE[group_module_homomorphism;
                           MODULE_HOMOMORPHISM_GEN] th in
    LABEL_TAC "lin" (CONJUNCT2(CONJUNCT1 th1)) THEN
    LABEL_TAC "eqv" (CONJUNCT2 th1)) THEN
  SUBGOAL_THEN `(u:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `m:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `u:int^2^2` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `u:int^2^2` (CONJUNCT2(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rinv") THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(last(CONJUNCTS th)) THEN
    MP_TAC(SPEC `u:int^2^2` (el 3 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `mgs_phi m n k c (xs:P->bool) a x0 f (fractional_linear u w) =
    SND(product_module xs (\x:P. ring_module complex_ring))
     (complex_zpow (automorphy_factor u w) k * c(num_of_int(u$2$2 rem &n)))
     (mgs_fun_act m a xs
       (ring_matrix_map (ring_of_int (integer_mod_ring m)) u)
       (mgs_phi m n k c xs a x0 f w))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
      PERMUTATION_MODULE_EQ) THEN
    REWRITE_TAC[MGSA_PHI_IN_CARRIER] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                MGSA_IN_CARRIER] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; MGSA_FUN_ACT] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `n:num`; `k:int`; `c:num->complex`;
      `c:num->complex`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `f:complex->complex`; `u:int^2^2`; `w:complex`; `x:P`]
     MGSP_PHI_EQUIVARIANT_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_REFL]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rinv" SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_fun_act m a xs (ring_matrix_map (ring_of_int (integer_mod_ring m)) u)
      (mgs_phi m n k c (xs:P->bool) a x0 f w) IN
    group_carrier(FST(product_module xs (\x:P. ring_module complex_ring)))`
  ASSUME_TAC THENL [REWRITE_TAC[mgs_fun_act; MGSA_IN_CARRIER]; ALL_TAC] THEN
  REMOVE_THEN "lin" (MP_TAC o SPECL
   [`complex_zpow (automorphy_factor u w) k *
     (c:num->complex)(num_of_int(u$2$2 rem &n))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs
       (ring_matrix_map (ring_of_int (integer_mod_ring m)) u)
       (mgs_phi m n k c (xs:P->bool) a x0 f w)`]) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "eqv" (MP_TAC o SPECL
   [`ring_matrix_map (ring_of_int (integer_mod_ring m))
      (u:int^2^2):int^2^2`;
    `mgs_phi m n k c (xs:P->bool) a x0 f w`]) THEN
  ASM_REWRITE_TAC[MGSA_PHI_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES] THEN
  ASM_SIMP_TAC[RESTRICTION; MGSA_FUN_ACT] THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `xs:P->bool`; `a:int^2^2->P->P`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (u:int^2^2):int^2^2`; `x0:P`] GROUP_ACTION_LINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "tor" (ACCEPT_TAC o el 1 o CONJUNCTS o
      REWRITE_RULE[mgs_torus_set]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The function g(z) = h(m z) is a cusp form of level n m^2 with the         *)
(* character c.                                                              *)
(* ------------------------------------------------------------------------- *)

(* The functions (f(t/m) | s)(m z), s in the modular group, satisfy the      *)
(* conditions at the cusps: they are multiples of slashes of f by integer    *)
(* matrices of determinant m^2.                                              *)
let MGSA_SLASH_CUSP = prove
 (`!m k grp f s.
        ~(m = 0) /\ f IN cusp_forms k grp /\
        s IN group_carrier modular_group
        ==> (\z. modular_slash k s (\t. f(t / Cx(&m))) (Cx(&m) * z)) IN
            cusp_forms k {}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_matrix_det integer_ring (s:int^2^2) = &1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM IN_MODULAR_GROUP]; ALL_TAC] THEN
  MATCH_MP_TAC CUSP_FORMS_EQ THEN
  EXISTS_TAC
   `\z. complex_zpow (Cx(&m)) k *
        modular_slash k
          (ring_matrix_mul integer_ring
            (ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m)) s)
            (ring_mat2 (&m) (&0) (&0) (&1))) f z` THEN
  REWRITE_TAC[EMPTY_SUBSET] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
    EXISTS_TAC `grp:int^2^2->bool` THEN
    ASM_REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; INTEGER_MATRIX_DET_MUL;
                    INTEGER_MATRIX_DET_MAT2] THEN
    REWRITE_TAC[INT_MUL_LID; INT_MUL_RID; INT_MUL_LZERO; INT_SUB_RZERO;
                INT_OF_NUM_MUL; INT_OF_NUM_LT; LT_NZ; MULT_EQ_0] THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `Cx(&m) * z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`;
    `ring_matrix_mul integer_ring (ring_mat2 (&1) (&0) (&0) (&m))
       (s:int^2^2)`;
    `ring_mat2 (&m) (&0) (&0) (&1):int^2^2`; `f:complex->complex`;
    `z:complex`] MODULAR_SLASH_MUL) THEN
  MP_TAC(ISPECL
   [`k:int`; `ring_mat2 (&1) (&0) (&0) (&m):int^2^2`; `s:int^2^2`;
    `f:complex->complex`; `Cx(&m) * z`] MODULAR_SLASH_MUL) THEN
  ASM_REWRITE_TAC[INTEGER_MATRIX_DET_MUL; INTEGER_MATRIX_DET_MAT2;
                  MODULAR_SLASH_DILATION; INT_MUL_LID; INT_MUL_RID;
                  INT_MUL_LZERO; INT_SUB_RZERO; INT_OF_NUM_LT; LT_NZ;
                  ARITH] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `modular_slash k (ring_mat2 (&1) (&0) (&0) (&m)) f =
    \t. inv(complex_zpow (Cx(&m)) k) * f(t / Cx(&m))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
                COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH_CMUL; COMPLEX_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `complex_zpow (Cx(&m)) k * inv(complex_zpow (Cx(&m)) k) = Cx(&1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COMPLEX_MUL_RINV THEN
    REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

let MGSA_DIAG_CONJ_12 = prove
 (`!e (y:int^2^2) (y':int^2^2).
        ring_matrix_mul integer_ring (ring_mat2 (&e) (&0) (&0) (&1)) y =
        ring_matrix_mul integer_ring y' (ring_mat2 (&e) (&0) (&0) (&1))
        ==> y'$1$2 = &e * y$1$2`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_RING_MAT2; INTEGER_MATRIX_MUL_MAT2; RING_MAT2_EQ;
              RING_MAT2_COMPONENT] THEN
  CONV_TAC INT_RING);;

let MGSA_G_FORM = prove
 (`!m n k c (xs:P->bool) a x0 f e.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e
        ==> (\z. e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0) IN
            cusp_forms k (congruence_subgroup_1 (n * m EXP 2)) /\
            (!y z. y IN congruence_subgroup_0 (n * m EXP 2) /\
                   z IN upper_halfplane
                   ==> modular_slash k y
                         (\z. e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0)
                         z =
                       c(num_of_int(y$2$2 rem &n)) *
                       e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (LABEL_TAC "ehom")))))))) THEN
  SUBGOAL_THEN
   `!y z. y IN congruence_subgroup_0 (n * m EXP 2) /\ z IN upper_halfplane
          ==> modular_slash k y
                (\z. e (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z))
                       x0) z =
              c(num_of_int(y$2$2 rem &n)) *
              e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0`
  (LABEL_TAC "glaw") THENL
   [MAP_EVERY X_GEN_TAC [`y:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`n * m:num`; `m:num`; `y:int^2^2`] MGSA_DILATION_CONJ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_0 (n * m EXP 2)` THEN
      REWRITE_TAC[EXP_2; MULT_ASSOC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y':int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "y22")
       (CONJUNCTS_THEN2 (LABEL_TAC "mat")
         (MP_TAC o ISPECL
           [`k:int`;
            `\w. (e:(P->complex)->(P->complex))
                   (mgs_phi m n k c (xs:P->bool) a x0 f w) x0`;
            `z:complex`])))))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `Cx(&m) * z IN upper_halfplane` ASSUME_TAC THENL
     [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(y':int^2^2) IN congruence_subgroup_0 n /\
      &m divides y'$1$2 /\ &m divides y'$2$1`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `(y':int^2^2) IN congruence_subgroup_0 (n * m)` THEN
        REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; GSYM INT_OF_NUM_MUL] THEN
        MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
        CONV_TAC INTEGER_RULE;
        USE_THEN "mat" (SUBST1_TAC o MATCH_MP MGSA_DIAG_CONJ_12) THEN
        CONV_TAC INTEGER_RULE;
        UNDISCH_TAC `(y':int^2^2) IN congruence_subgroup_0 (n * m)` THEN
        REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_0; GSYM INT_OF_NUM_MUL] THEN
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
      `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
      `e:(P->complex)->(P->complex)`; `y':int^2^2`; `Cx(&m) * z`]
     MGSA_H_LAW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH] THEN DISCH_THEN SUBST1_TAC THEN
    USE_THEN "y22" SUBST1_TAC THEN
    SUBGOAL_THEN
     `~(complex_zpow (automorphy_factor y' (Cx(&m) * z)) k = Cx(&0))`
    MP_TAC THENL
     [REWRITE_TAC[COMPLEX_ZPOW_EQ_0; DE_MORGAN_THM] THEN DISJ1_TAC THEN
      MATCH_MP_TAC AUTOMORPHY_FACTOR_NONZERO THEN
      ASM_REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN
      UNDISCH_TAC `(y':int^2^2) IN congruence_subgroup_0 n` THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0; IN_MODULAR_GROUP; INT_OF_NUM_EQ;
               ARITH];
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  USE_THEN "tor" (ASSUME_TAC o el 0 o CONJUNCTS o
    REWRITE_RULE[mgs_torus_set]) THEN
  USE_THEN "ehom" (ASSUME_TAC o CONJUNCT1 o
    REWRITE_RULE[group_module_homomorphism]) THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
  SUBGOAL_THEN
   `(\z. e (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z)) (x0:P)) IN
    cusp_forms k {}`
  (LABEL_TAC "c0") THENL
   [MATCH_MP_TAC CUSP_FORMS_EQ THEN
    EXISTS_TAC
     `\z. vsum (xs:P->bool)
           (\x. (e (RESTRICTION xs (\w:P. if w = x then Cx(&1) else Cx(&0)))
                   (x0:P) *
                 c(num_of_int((mgs_lift m n a x0 x)$2$2 rem &n))) *
                modular_slash k
                  (group_inv modular_group (mgs_lift m n a x0 x))
                  (\t. f(t / Cx(&m))) (Cx(&m) * z))` THEN
    REWRITE_TAC[EMPTY_SUBSET] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`k:int`; `{}:int^2^2->bool`;
        `\(x:P) (z:complex).
             (e (RESTRICTION xs (\w:P. if w = x then Cx(&1) else Cx(&0)))
                (x0:P) *
              c(num_of_int((mgs_lift m n a x0 x)$2$2 rem &n))) *
             modular_slash k
               (group_inv modular_group (mgs_lift m n a x0 x))
               (\t. f(t / Cx(&m))) (Cx(&m) * z)`;
        `xs:P->bool`] CUSP_FORMS_VSUM) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
      MATCH_MP_TAC CUSP_FORMS_CMUL THEN
      MATCH_MP_TAC MGSA_SLASH_CUSP THEN
      EXISTS_TAC `congruence_subgroup_1 (n * m EXP 2)` THEN
      ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS] THEN
      MATCH_MP_TAC GROUP_INV THEN
      MP_TAC(ISPECL
       [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `x:P`]
       MGSP_LIFT) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`xs:P->bool`; `e:(P->complex)->(P->complex)`;
      `mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z)`; `x0:P`]
     MGSA_HOM_EXPAND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[MGSA_PHI_IN_CARRIER]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    REWRITE_TAC[mgs_phi] THEN
    ASM_REWRITE_TAC[RESTRICTION; GSYM modular_group] THEN
    REWRITE_TAC[COMPLEX_MUL_AC];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "glaw" ACCEPT_TAC] THEN
  USE_THEN "c0" (STRIP_ASSUME_TAC o
    REWRITE_RULE[IN_CUSP_FORMS; NOT_IN_EMPTY]) THEN
  ASM_REWRITE_TAC[IN_CUSP_FORMS] THEN
  MAP_EVERY X_GEN_TAC [`y:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
  USE_THEN "glaw" (MP_TAC o SPECL [`y:int^2^2`; `z:complex`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_1 (n * m EXP 2)` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1; IN_CONGRUENCE_SUBGROUP_0];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `c(num_of_int((y:int^2^2)$2$2 rem &n)) = Cx(&1)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(c:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_1 (n * m EXP 2)` THEN
      REWRITE_TAC[IN_CONGRUENCE_SUBGROUP_1; GSYM INT_OF_NUM_MUL] THEN
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN CONV_TAC INTEGER_RULE;
      ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_1]];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The Hecke relation for h and for g.                                       *)
(* ------------------------------------------------------------------------- *)

let MGSA_INDUCED = prove
 (`!n nn c.
        ~(nn = 0) /\ n divides nn /\ dirichlet_character n c
        ==> ?cn. dirichlet_character nn cn /\
                 (!j. coprime(j,nn) ==> cn j = c j) /\
                 (!y. y IN congruence_subgroup_0 nn
                      ==> cn(num_of_int(y$2$2 rem &nn)) =
                          c(num_of_int(y$2$2 rem &n)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\j. if coprime(j,nn) then (c:num->complex) j else Cx(&0)` THEN
  MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_MULTIPLE THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    SIMP_TAC[];
    STRIP_TAC THEN X_GEN_TAC `y:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIRICHLET_CHARACTER_INDUCED_NUM_OF_INT_REM THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`nn:num`; `y:int^2^2`] CONGRUENCE_SUBGROUP_0_COPRIME) THEN
    ASM_SIMP_TAC[]]);;

let MGSA_SMUL_AT = prove
 (`!(xs:P->bool) cv (y:P->complex) x.
        x IN xs
        ==> SND(product_module xs (\x:P. ring_module complex_ring)) cv y x =
            cv * y x`,
  SIMP_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
           RESTRICTION]);;

let MGSA_H_HECKE = prove
 (`!m n k c (xs:P->bool) a x0 f e l w.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e /\
        ~(l = 0) /\ coprime(l,m * n) /\ w IN upper_halfplane
        ==> vsum (hecke_matrices l)
              (\b. c(num_of_int(b$1$1)) *
                   modular_slash k
                     (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))
                     (\t. e (mgs_phi m n k c xs a x0 f t) x0) w) =
            qcoefficient (&1) f l / complex_zpow (Cx(&l)) (k - &1) *
            e (mgs_phi m n k c xs a x0 f w) x0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 (LABEL_TAC "ehom")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  USE_THEN "ehom" (fun th ->
    let th1 = REWRITE_RULE[group_module_homomorphism;
                           MODULE_HOMOMORPHISM_GEN] th in
    LABEL_TAC "hom" (CONJUNCT1(CONJUNCT1 th1)) THEN
    LABEL_TAC "lin" (CONJUNCT2(CONJUNCT1 th1)) THEN
    LABEL_TAC "eqv" (CONJUNCT2 th1)) THEN
  SUBGOAL_THEN `coprime(l:num,m)` ASSUME_TAC THENL
   [UNDISCH_TAC `coprime(l,m * n)` THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(hecke_matrices l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_HECKE_MATRICES]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
  SUBGOAL_THEN
   `RESTRICTION xs
     (\x:P. vsum (hecke_matrices l)
       (\b. SND(product_module xs (\x:P. ring_module complex_ring))
             (c(num_of_int(b$1$1)) *
              inv(complex_zpow
                   (automorphy_factor
                     (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2)) w) k))
             (mgs_fun_act m a xs
               (group_inv (general_linear_group (integer_mod_ring m))
                 (ring_matrix_map (ring_of_int (integer_mod_ring m))
                   (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))))
               (mgs_phi m n k c xs a x0 f
                 (fractional_linear
                   (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2)) w))) x)) =
    SND(product_module xs (\x:P. ring_module complex_ring))
     (qcoefficient (&1) f l / complex_zpow (Cx(&l)) (k - &1))
     (mgs_phi m n k c xs a x0 f w)`
  (LABEL_TAC "vec") THENL
   [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
      `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`; `l:num`;
      `w:complex`; `x:P`] MGSA_PHI_HECKE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `l:num`;
      `b:int^2^2`] MGSA_DIL_RED) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    REWRITE_TAC[MODULAR_SLASH] THEN
    ASM_SIMP_TAC[RESTRICTION; MGSA_FUN_ACT; GROUP_INV_INV] THEN
    REWRITE_TAC[complex_div; COMPLEX_MUL_AC];
    ALL_TAC] THEN
  REMOVE_THEN "vec" (MP_TAC o C AP_THM `x0:P` o
    AP_TERM `e:(P->complex)->(P->complex)`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MGSA_HOM_VSUM o
    rator o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER; ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "lin" (MP_TAC o SPECL
   [`qcoefficient (&1) f l / complex_zpow (Cx(&l)) (k - &1)`;
    `mgs_phi m n k c (xs:P->bool) a x0 f w`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; MGSA_PHI_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[MGSA_SMUL_AT; RESTRICTION] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int^2^2` THEN DISCH_TAC THEN
  REWRITE_TAC[ETA_AX] THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `l:num`;
    `b:int^2^2`] MGSA_DIL_RED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "lin" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o rator o rand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; mgs_fun_act;
                MGSA_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "eqv" (fun th ->
    W(MP_TAC o PART_MATCH (lhand o rand) th o rand o rator o rand o snd))
  THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_INV; MGSA_PHI_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[MODULAR_SLASH] THEN
  ASM_SIMP_TAC[MGSA_SMUL_AT; MGSA_FUN_ACT; GROUP_INV_INV] THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_AC]);;

let MGSA_G_HECKE = prove
 (`!m n k c (xs:P->bool) a x0 f e l z.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e /\
        ~(l = 0) /\ coprime(l,m * n) /\ z IN upper_halfplane
        ==> hecke_operator_level (n * m EXP 2) l k
              (\z. e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0) z =
            qcoefficient (&1) f l *
            e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 (LABEL_TAC "ehom")
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN
   `~(n * m EXP 2 = 0) /\ n divides n * m EXP 2 /\ coprime(l,n * m EXP 2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN REWRITE_TAC[EXP_2] THEN
    UNDISCH_TAC `coprime(l,m * n)` THEN CONV_TAC NUMBER_RULE;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `n * m EXP 2`; `c:num->complex`] MGSA_INDUCED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cn:num->complex` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "cn") (LABEL_TAC "cny")))) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `e:(P->complex)->(P->complex)`] MGSA_G_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "glaw")) THEN
  SUBGOAL_THEN
   `(\z. e (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z)) (x0:P)) IN
    modular_forms_character k (n * m EXP 2) cn`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_MODULAR_FORMS_CHARACTER] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_IMP_MODULAR_FORMS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`y:int^2^2`; `v:complex`] THEN STRIP_TAC THEN
    REMOVE_THEN "cny" (MP_TAC o SPEC `y:int^2^2`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "glaw" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`n * m EXP 2`; `l:num`; `k:int`; `cn:num->complex`;
    `\z. (e:(P->complex)->(P->complex))
           (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z)) x0`;
    `z:complex`] HECKE_OPERATOR_LEVEL_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `Cx(&m) * z IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DILATION_IN_UPPER_HALFPLANE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `e:(P->complex)->(P->complex)`; `l:num`; `Cx(&m) * z`]
   MGSA_H_HECKE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (hecke_matrices l)
      (\b. c(num_of_int(b$1$1)) *
           modular_slash k (ring_mat2 (b$1$1) (&m * b$1$2) (&0) (b$2$2))
             (\t. e (mgs_phi m n k c (xs:P->bool) a x0 f t) (x0:P))
             (Cx(&m) * z)) =
    vsum (hecke_matrices l)
      (\b. (cn:num->complex)(num_of_int(b$1$1)) *
           modular_slash k b
             (\z. e (mgs_phi m n k c xs a x0 f (Cx(&m) * z)) x0) z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `b:int^2^2` THEN
    REWRITE_TAC[IN_HECKE_MATRICES] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:num` (X_CHOOSE_THEN `b1:num`
      (X_CHOOSE_THEN `d1:num` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[RING_MAT2_COMPONENT; NUM_OF_INT_OF_NUM] THEN
    SUBGOAL_THEN `(cn:num->complex) a1 = c a1` SUBST1_TAC THENL
     [USE_THEN "cn" MATCH_MP_TAC THEN
      UNDISCH_TAC `coprime(l,n * m EXP 2)` THEN EXPAND_TAC "l" THEN
      CONV_TAC NUMBER_RULE;
      ALL_TAC] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
                INT_OF_NUM_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(complex_zpow (Cx(&l)) (k - &1) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC
   (`vsum (hecke_matrices l)
       (\b. (cn:num->complex)(num_of_int(b$1$1)) *
            modular_slash k b
              (\z. (e:(P->complex)->(P->complex))
                     (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z))
                     x0) z)`,
    `vs:complex`) THEN
  GEN_TAC THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The key statement: an equivariant endomorphism multiplies the functions   *)
(* PHI_f(z) by one constant.                                                 *)
(* ------------------------------------------------------------------------- *)

(* The value of e(PHI(u w)) at the point u x0, for u in Gamma_0(n).          *)
let MGSA_HOM_TRANSLATE = prove
 (`!m n k c (xs:P->bool) a x0 f e u w.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e /\
        u IN congruence_subgroup_0 n /\ w IN upper_halfplane
        ==> e (mgs_phi m n k c xs a x0 f (fractional_linear u w))
              (a (ring_matrix_map (ring_of_int (integer_mod_ring m)) u) x0) =
            complex_zpow (automorphy_factor u w) k *
            c(num_of_int(u$2$2 rem &n)) *
            e (mgs_phi m n k c xs a x0 f w) x0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "law")
     (CONJUNCTS_THEN2 (LABEL_TAC "ehom") (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)))))))) THEN
  USE_THEN "ehom" (fun th ->
    let th1 = REWRITE_RULE[group_module_homomorphism;
                           MODULE_HOMOMORPHISM_GEN] th in
    LABEL_TAC "lin" (CONJUNCT2(CONJUNCT1 th1)) THEN
    LABEL_TAC "eqv" (CONJUNCT2 th1)) THEN
  SUBGOAL_THEN `(u:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `(u:int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(SPEC `m:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `u:int^2^2` (CONJUNCT1 th)) THEN
    MP_TAC(SPEC `u:int^2^2` (CONJUNCT2(CONJUNCT2 th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "rinv") THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(last(CONJUNCTS th)) THEN
    MP_TAC(SPECL [`u:int^2^2`; `x0:P`] (el 0 (CONJUNCTS th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `mgs_phi m n k c (xs:P->bool) a x0 f (fractional_linear u w) =
    SND(product_module xs (\x:P. ring_module complex_ring))
     (complex_zpow (automorphy_factor u w) k * c(num_of_int(u$2$2 rem &n)))
     (mgs_fun_act m a xs
       (ring_matrix_map (ring_of_int (integer_mod_ring m)) u)
       (mgs_phi m n k c xs a x0 f w))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
      PERMUTATION_MODULE_EQ) THEN
    REWRITE_TAC[MGSA_PHI_IN_CARRIER] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                MGSA_IN_CARRIER] THEN
    X_GEN_TAC `x:P` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RESTRICTION; MGSA_FUN_ACT] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `n:num`; `k:int`; `c:num->complex`;
      `c:num->complex`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `f:complex->complex`; `u:int^2^2`; `w:complex`; `x:P`]
     MGSP_PHI_EQUIVARIANT_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_REFL]; DISCH_THEN SUBST1_TAC] THEN
    USE_THEN "rinv" SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `mgs_fun_act m a xs (ring_matrix_map (ring_of_int (integer_mod_ring m)) u)
      (mgs_phi m n k c (xs:P->bool) a x0 f w) IN
    group_carrier(FST(product_module xs (\x:P. ring_module complex_ring)))`
  ASSUME_TAC THENL [REWRITE_TAC[mgs_fun_act; MGSA_IN_CARRIER]; ALL_TAC] THEN
  REMOVE_THEN "lin" (MP_TAC o SPECL
   [`complex_zpow (automorphy_factor u w) k *
     (c:num->complex)(num_of_int(u$2$2 rem &n))`;
    `mgs_fun_act m (a:int^2^2->P->P) xs
       (ring_matrix_map (ring_of_int (integer_mod_ring m)) u)
       (mgs_phi m n k c (xs:P->bool) a x0 f w)`]) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "eqv" (MP_TAC o SPECL
   [`ring_matrix_map (ring_of_int (integer_mod_ring m))
      (u:int^2^2):int^2^2`;
    `mgs_phi m n k c (xs:P->bool) a x0 f w`]) THEN
  ASM_REWRITE_TAC[MGSA_PHI_IN_CARRIER] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[MGSA_SMUL_AT; MGSA_FUN_ACT] THEN
  MP_TAC(ISPECL
   [`general_linear_group (integer_mod_ring m):(int^2^2)group`;
    `xs:P->bool`; `a:int^2^2->P->P`;
    `ring_matrix_map (ring_of_int (integer_mod_ring m))
      (u:int^2^2):int^2^2`; `x0:P`] GROUP_ACTION_LINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "tor" (ACCEPT_TAC o el 1 o CONJUNCTS o
      REWRITE_RULE[mgs_torus_set]);
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC]);;

(* The value of PHI_f(w) at the base point is f(w/m).                        *)
let MGSA_PHI_BASE = prove
 (`!m n k c (xs:P->bool) a x0 f w.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        w IN upper_halfplane
        ==> mgs_phi m n k c xs a x0 f w x0 = f(w / Cx(&m))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "law")
      ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `group_id modular_group IN congruence_subgroup_0 n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `n:num`; `k:int`; `c:num->complex`; `c:num->complex`;
    `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `group_id modular_group`; `w:complex`] MGSP_PHI_VALUE_GEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[DIVIDES_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
    MGSP_RED_ACTION) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `group_id modular_group` o el 3 o CONJUNCTS) THEN
  REWRITE_TAC[GROUP_ID; GROUP_INV_ID; MODULAR_GROUP_ID; MODULAR_SLASH_ID] THEN
  REWRITE_TAC[INTEGER_MATRIX_1_MAT2; RING_MAT2_COMPONENT; INT_DIVIDES_0] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(c:num->complex)(num_of_int(&1 rem &n)) = Cx(&1)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `(c:num->complex) 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
      ASM_REWRITE_TAC[INT_CONG_REFL];
      ASM_MESON_TAC[DIRICHLET_CHARACTER_EQ_1]];
    REWRITE_TAC[COMPLEX_MUL_LID]]);;

let MGSA_KEY = prove
 (`!m n k c (xs:P->bool) a x0 f e.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e
        ==> ?dv. !z. z IN upper_halfplane
                     ==> e (mgs_phi m n k c xs a x0 f z) =
                         SND(product_module xs
                              (\x:P. ring_module complex_ring))
                            dv (mgs_phi m n k c xs a x0 f z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (LABEL_TAC "ehom")))))))) THEN
  SUBGOAL_THEN `~(n * m EXP 2 = 0) /\ ~(m * n = 0)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`n * m EXP 2`; `k:int`; `m * n:num`; `f:complex->complex`;
    `\z. (e:(P->complex)->(P->complex))
           (mgs_phi m n k c (xs:P->bool) a x0 f (Cx(&m) * z)) x0`]
   HECKE_NEWFORMS_EIGENSPACE_MULTIPLICITY_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
        `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
        `e:(P->complex)->(P->complex)`] MGSA_G_FORM) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`l:num`; `z:complex`] THEN STRIP_TAC THEN
      MATCH_MP_TAC MGSA_G_HECKE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dv:complex`
   (LABEL_TAC "gz" o REWRITE_RULE[])) THEN
  EXISTS_TAC `dv:complex` THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> (e:(P->complex)->(P->complex))
              (mgs_phi m n k c (xs:P->bool) a x0 f w) x0 =
            dv * f(w / Cx(&m))`
  (LABEL_TAC "hz") THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REMOVE_THEN "gz" (MP_TAC o SPEC `w / Cx(&m)`) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC MGSP_DIV_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `Cx(&m) * w / Cx(&m) = w` SUBST1_TAC THENL
     [MATCH_MP_TAC COMPLEX_DIV_LMUL THEN
      ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ];
      REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "ehom" (ASSUME_TAC o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN]) THEN
  MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
    PERMUTATION_MODULE_EQ) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[MGSA_PHI_IN_CARRIER];
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER];
    ALL_TAC] THEN
  X_GEN_TAC `x:P` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`; `x:P`]
   MGSP_TRANSITIVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:int^2^2`
   (CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM))) THEN
  SUBGOAL_THEN `(s:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 n` THEN
    SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear (group_inv modular_group (s:int^2^2)) z IN
    upper_halfplane /\
    fractional_linear s (fractional_linear (group_inv modular_group s) z) =
    z`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_INV; GROUP_INV;
                 FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`; `\y:P->complex. y`;
    `s:int^2^2`; `fractional_linear (group_inv modular_group (s:int^2^2)) z`]
   MGSA_HOM_TRANSLATE) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `e:(P->complex)->(P->complex)`;
    `s:int^2^2`; `fractional_linear (group_inv modular_group (s:int^2^2)) z`]
   MGSA_HOM_TRANSLATE) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN SUBST1_TAC THEN
  REMOVE_THEN "hz" (MP_TAC o SPEC
   `fractional_linear (group_inv modular_group (s:int^2^2)) z`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[MGSA_SMUL_AT; th]) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `fractional_linear (group_inv modular_group (s:int^2^2)) z`]
   MGSA_PHI_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ------------------------------------------------------------------------- *)
(* The type of f: a submodule, the smallest with the functions PHI_f(z);     *)
(* equivariant retractions (Maschke); the equalizer of an equivariant        *)
(* endomorphism and a scalar.                                                *)
(* ------------------------------------------------------------------------- *)

let MGSA_TYPE_SUBMODULE = prove
 (`!m n k c (xs:P->bool) a x0 f.
        mgs_torus_set m xs a x0
        ==> group_submodule complex_ring
              (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs)
              (mgs_type m n k c xs a x0 f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MGSA_FUN_MODULE) THEN
  REWRITE_TAC[mgs_type] THEN GEN_REWRITE_TAC I [group_submodule] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBMODULE_INTERS THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN CONJ_TAC THENL
     [SIMP_TAC[group_submodule]; ALL_TAC] THEN
    EXISTS_TAC
     `group_carrier
       (FST(product_module xs (\x:P. ring_module complex_ring)))` THEN
    REWRITE_TAC[MGSA_PHI_IN_CARRIER] THEN
    FIRST_ASSUM(ACCEPT_TAC o CONJUNCT2 o MATCH_MP GROUP_SUBMODULE_TRIVIAL);
    REWRITE_TAC[IN_INTERS; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`gm:int^2^2`; `y:P->complex`] THEN STRIP_TAC THEN
    X_GEN_TAC `wt:(P->complex)->bool` THEN STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [group_submodule]) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let MGSA_TYPE_MIN = prove
 (`!m n k c (xs:P->bool) a x0 f wt.
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) wt /\
        (!z. z IN upper_halfplane ==> mgs_phi m n k c xs a x0 f z IN wt)
        ==> mgs_type m n k c xs a x0 f SUBSET wt`,
  REWRITE_TAC[mgs_type; SUBSET; IN_INTERS; IN_ELIM_THM] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let MGSA_TYPE_PHI = prove
 (`!m n k c (xs:P->bool) a x0 f z.
        z IN upper_halfplane
        ==> mgs_phi m n k c xs a x0 f z IN mgs_type m n k c xs a x0 f`,
  REWRITE_TAC[mgs_type; IN_INTERS; IN_ELIM_THM] THEN MESON_TAC[]);;

let MGSA_RETRACTION = prove
 (`!m (xs:P->bool) a x0 s.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) s
        ==> ?r. group_module_homomorphism complex_ring
                  (general_linear_group (integer_mod_ring m))
                  (product_module xs (\x:P. ring_module complex_ring),
                   product_module xs (\x:P. ring_module complex_ring))
                  (mgs_fun_act m a xs,mgs_fun_act m a xs) r /\
                (!x. x IN group_carrier
                           (FST(product_module xs
                                 (\x:P. ring_module complex_ring)))
                     ==> r x IN s) /\
                (!x. x IN s ==> r x = x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MODULE_EQUIVARIANT_RETRACTION THEN
  ASM_REWRITE_TAC[FIELD_COMPLEX_RING; COMPLEX_RING_OF_NUM;
                  COMPLEX_RING_CLAUSES; CX_INJ; REAL_OF_NUM_EQ] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier
     (general_linear_group (integer_mod_ring m):(int^2^2)group))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GENERAL_LINEAR_GROUP THEN
    ASM_REWRITE_TAC[FINITE_INTEGER_MOD_RING];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY] THEN
  MATCH_MP_TAC MGSA_FUN_MODULE THEN EXISTS_TAC `x0:P` THEN
  ASM_REWRITE_TAC[]);;

let MGSA_EQUALIZER = prove
 (`!m (xs:P->bool) a x0 e dv.
        mgs_torus_set m xs a x0 /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e
        ==> group_submodule complex_ring
              (general_linear_group (integer_mod_ring m))
              (product_module xs (\x:P. ring_module complex_ring))
              (mgs_fun_act m a xs)
              {y | y IN group_carrier
                         (FST(product_module xs
                               (\x:P. ring_module complex_ring))) /\
                   e y = SND(product_module xs
                              (\x:P. ring_module complex_ring)) dv y}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (LABEL_TAC "ehom")) THEN
  USE_THEN "tor" (ASSUME_TAC o MATCH_MP MGSA_FUN_MODULE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  DISCH_THEN(fun th ->
    LABEL_TAC "acl" (el 1 (CONJUNCTS th)) THEN
    LABEL_TAC "asm" (last (CONJUNCTS th))) THEN
  USE_THEN "ehom" (STRIP_ASSUME_TAC o
    REWRITE_RULE[group_module_homomorphism; MODULE_HOMOMORPHISM_GEN;
                 group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
  REWRITE_TAC[group_submodule; SUBMODULE_GEN; subgroup_of; SUBSET;
              IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[];
    REWRITE_TAC[GROUP_ID];
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; COMPLEX_MUL_RZERO];
    X_GEN_TAC `y:P->complex` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[GROUP_INV] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`y1:P->complex`; `y2:P->complex`] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[GROUP_MUL] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`b:complex`; `y:P->complex`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; MGSA_IN_CARRIER];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`gm:int^2^2`; `y:P->complex`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]]);;

(* An equivariant endomorphism of the functions is a scalar on the type.     *)
let MGSA_TYPE_SCALAR = prove
 (`!m n k c (xs:P->bool) a x0 f e.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e
        ==> ?dv. !y. y IN mgs_type m n k c xs a x0 f
                     ==> e y =
                         SND(product_module xs
                              (\x:P. ring_module complex_ring)) dv y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `dv:complex` (LABEL_TAC "key") o
    MATCH_MP MGSA_KEY) THEN
  EXISTS_TAC `dv:complex` THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `{y | y IN group_carrier
               (FST(product_module xs (\x:P. ring_module complex_ring))) /\
          (e:(P->complex)->(P->complex)) y =
          SND(product_module xs (\x:P. ring_module complex_ring)) dv y}`]
   MGSA_TYPE_MIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MGSA_EQUALIZER THEN EXISTS_TAC `x0:P` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; MGSA_PHI_IN_CARRIER] THEN
      USE_THEN "key" ACCEPT_TAC];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

(* A submodule inside the type is zero or the type.                          *)
let MGSA_TYPE_IRREDUCIBLE = prove
 (`!m n k c (xs:P->bool) a x0 f s.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_submodule complex_ring
          (general_linear_group (integer_mod_ring m))
          (product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs) s /\
        s SUBSET mgs_type m n k c xs a x0 f
        ==> s = {group_id
                  (FST(product_module xs (\x:P. ring_module complex_ring)))} \/
            s = mgs_type m n k c xs a x0 f`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (CONJUNCTS_THEN2 (LABEL_TAC "sub")
       (LABEL_TAC "sw"))))))))) THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `s:(P->complex)->bool`] MGSA_RETRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(P->complex)->(P->complex)`
   (CONJUNCTS_THEN2 (LABEL_TAC "rhom") (CONJUNCTS_THEN2 (LABEL_TAC "rin")
     (LABEL_TAC "rid")))) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `r:(P->complex)->(P->complex)`] MGSA_TYPE_SCALAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dv:complex` (LABEL_TAC "sc")) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`]
   MGSA_TYPE_SUBMODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "wsub")] THEN
  ASM_CASES_TAC `dv = Cx(&0)` THENL
   [DISJ1_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN
    X_GEN_TAC `y:P->complex` THEN EQ_TAC THENL
     [DISCH_TAC THEN
      USE_THEN "rid" (MP_TAC o SPEC `y:P->complex`) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      USE_THEN "sc" (MP_TAC o SPEC `y:P->complex`) THEN
      ANTS_TAC THENL
       [USE_THEN "sw" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                  COMPLEX_MUL_LZERO];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC IN_SUBGROUP_ID THEN
      USE_THEN "sub" (ACCEPT_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP)];
    ALL_TAC] THEN
  DISJ2_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  CONJ_TAC THENL [USE_THEN "sw" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:P->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:P->complex) IN
    group_carrier(FST(product_module xs (\x:P. ring_module complex_ring)))`
  ASSUME_TAC THENL
   [USE_THEN "wsub" (MP_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[subgroup_of; SUBSET] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:P->complex) =
    SND(product_module xs (\x:P. ring_module complex_ring)) (inv dv) (r y)`
  SUBST1_TAC THENL
   [USE_THEN "sc" (MP_TAC o SPEC `y:P->complex`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC(ISPECL [`xs:P->bool`; `complex_ring`]
      PERMUTATION_MODULE_EQ) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[PERMUTATION_MODULE_OPERATIONS; COMPLEX_RING_CLAUSES;
                MGSA_IN_CARRIER] THEN
    SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
    UNDISCH_TAC `~(dv = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  USE_THEN "sub" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1 o
    REWRITE_RULE[group_submodule; SUBMODULE_GEN]) THEN
  REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  USE_THEN "rin" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The type occurs once: an equivariant map of it into the functions is a    *)
(* scalar.                                                                   *)
let MGSA_TYPE_ONCE = prove
 (`!m n k c (xs:P->bool) a x0 f e.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        group_module_homomorphism complex_ring
          (general_linear_group (integer_mod_ring m))
          ((subgroup_generated
             (FST(product_module xs (\x:P. ring_module complex_ring)))
             (mgs_type m n k c xs a x0 f),
            SND(product_module xs (\x:P. ring_module complex_ring))),
           product_module xs (\x:P. ring_module complex_ring))
          (mgs_fun_act m a xs,mgs_fun_act m a xs) e
        ==> ?d. !y. y IN mgs_type m n k c xs a x0 f
                    ==> e y =
                        SND(product_module xs
                             (\x:P. ring_module complex_ring)) d y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") (LABEL_TAC "ehom")))))))) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`]
   MGSA_TYPE_SUBMODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "wsub")] THEN
  MP_TAC(ISPECL
   [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
    `mgs_type m n k c (xs:P->bool) a x0 f`] MGSA_RETRACTION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rw:(P->complex)->(P->complex)`
   (CONJUNCTS_THEN2 (LABEL_TAC "rwhom") (CONJUNCTS_THEN2 (LABEL_TAC "rwin")
     (LABEL_TAC "rwid")))) THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
    `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`;
    `(e:(P->complex)->(P->complex)) o (rw:(P->complex)->(P->complex))`]
   MGSA_TYPE_SCALAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ISPECL
     [`complex_ring`;
      `general_linear_group (integer_mod_ring m):(int^2^2)group`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `(subgroup_generated
         (FST(product_module xs (\x:P. ring_module complex_ring)))
         (mgs_type m n k c xs a x0 f),
        SND(product_module xs (\x:P. ring_module complex_ring)))`;
      `product_module xs (\x:P. ring_module complex_ring)`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->(P->complex)`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->(P->complex)`;
      `mgs_fun_act m (a:int^2^2->P->P) xs:int^2^2->(P->complex)->(P->complex)`;
      `rw:(P->complex)->(P->complex)`; `e:(P->complex)->(P->complex)`]
     GROUP_MODULE_HOMOMORPHISM_COMPOSE) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC GROUP_MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `dv:complex` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:P->complex` THEN
  ASM_CASES_TAC `(y:P->complex) IN mgs_type m n k c xs a x0 f` THEN
  ASM_REWRITE_TAC[o_THM] THEN ASM_SIMP_TAC[]);;

(* The type is not the trivial module: otherwise f(t/m) would be invariant   *)
(* under Gamma_1(n), and f(z) = f((m z)/m) would be an old form.             *)
let MGSA_TYPE_NONTRIVIAL = prove
 (`!m n k c (xs:P->bool) a x0 f.
        mgs_torus_set m xs a x0 /\ ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        dirichlet_character n c /\
        f IN hecke_newforms k (n * m EXP 2) /\
        (!y t. y IN congruence_subgroup_0 (n * m EXP 2) /\
               t IN upper_halfplane
               ==> modular_slash k y f t =
                   c(num_of_int(y$2$2 rem &n)) * f t) /\
        ~(m = 1)
        ==> ~(!s y. s IN group_carrier
                          (general_linear_group (integer_mod_ring m)) /\
                    y IN mgs_type m n k c xs a x0 f
                    ==> mgs_fun_act m a xs s y = y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "tor") (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "law") ASSUME_TAC))))))) THEN
  DISCH_THEN(LABEL_TAC "triv") THEN
  SUBGOAL_THEN
   `!s z. s IN congruence_subgroup_0 n /\ z IN upper_halfplane
          ==> c(num_of_int(s$2$2 rem &n)) *
              modular_slash k (group_inv modular_group s)
                (\t. f(t / Cx(&m))) z = f(z / Cx(&m))`
  (LABEL_TAC "fl") THENL
   [MAP_EVERY X_GEN_TAC [`s:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(s:int^2^2) IN group_carrier modular_group`
    ASSUME_TAC THENL
     [UNDISCH_TAC `(s:int^2^2) IN congruence_subgroup_0 n` THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    MP_TAC(SPEC `m:num` MGSP_RED) THEN REWRITE_TAC[GSYM modular_group] THEN
    DISCH_THEN(MP_TAC o SPEC `s:int^2^2` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`m:num`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`]
      MGSP_RED_ACTION) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(ASSUME_TAC o last o CONJUNCTS)] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `n:num`; `k:int`; `c:num->complex`;
      `c:num->complex`; `xs:P->bool`; `a:int^2^2->P->P`; `x0:P`;
      `f:complex->complex`; `s:int^2^2`; `z:complex`]
     MGSP_PHI_VALUE_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[DIVIDES_REFL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`m:num`; `n:num`; `k:int`; `c:num->complex`; `xs:P->bool`;
      `a:int^2^2->P->P`; `x0:P`; `f:complex->complex`; `z:complex`]
     MGSA_PHI_BASE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REMOVE_THEN "triv" (MP_TAC o SPECL
     [`group_inv (general_linear_group (integer_mod_ring m))
         (ring_matrix_map (ring_of_int (integer_mod_ring m))
           (s:int^2^2)):int^2^2`;
      `mgs_phi m n k c (xs:P->bool) a x0 f z`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[GROUP_INV; MGSA_TYPE_PHI]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C AP_THM `x0:P`) THEN
    ASM_SIMP_TAC[MGSA_FUN_ACT; GROUP_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. f(t / Cx(&m))) IN cusp_forms k (congruence_subgroup_1 n)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\t. f(t / Cx(&m))) IN cusp_forms k {}` MP_TAC THENL
     [MATCH_MP_TAC CUSP_FORMS_EQ THEN
      EXISTS_TAC
       `\t. complex_zpow (Cx(&m)) k *
            modular_slash k (ring_mat2 (&1) (&0) (&0) (&m)) f t` THEN
      REWRITE_TAC[EMPTY_SUBSET] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CUSP_FORMS_CMUL THEN REWRITE_TAC[ETA_AX] THEN
        MATCH_MP_TAC MODULAR_SLASH_CUSP_FORMS THEN
        EXISTS_TAC `congruence_subgroup_1 (n * m EXP 2)` THEN
        ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_FORMS; EMPTY_SUBSET;
                     NOT_IN_EMPTY; INTEGER_MATRIX_DET_MAT2] THEN
        REWRITE_TAC[INT_MUL_LID; INT_MUL_LZERO; INT_SUB_RZERO;
                    INT_OF_NUM_LT; LT_NZ] THEN
        ASM_REWRITE_TAC[];
        X_GEN_TAC `t:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[MODULAR_SLASH_UPPER_TRIANGULAR; int_of_num_th;
                    COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
        MATCH_MP_TAC(COMPLEX_FIELD
         `~(z = Cx(&0)) ==> x = z * x / z`) THEN
        REWRITE_TAC[COMPLEX_ZPOW_EQ_0; CX_INJ; REAL_OF_NUM_EQ] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_CUSP_FORMS; NOT_IN_EMPTY] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`y:int^2^2`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(y:int^2^2) IN congruence_subgroup_0 n /\
      (y$1$1 == &1) (mod (&n:int))`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_1 n` THEN
      SIMP_TAC[IN_CONGRUENCE_SUBGROUP_1; IN_CONGRUENCE_SUBGROUP_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(y:int^2^2) IN group_carrier modular_group /\
      group_inv modular_group y IN congruence_subgroup_0 n`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `(y:int^2^2) IN congruence_subgroup_0 n` THEN
        SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0];
        MATCH_MP_TAC IN_SUBGROUP_INV THEN
        ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0]];
      ALL_TAC] THEN
    REMOVE_THEN "fl" (MP_TAC o SPECL
     [`group_inv modular_group (y:int^2^2)`; `z:complex`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[GROUP_INV_INV; MODULAR_GROUP_INV_COMPONENT] THEN
    SUBGOAL_THEN
     `(c:num->complex)(num_of_int((y:int^2^2)$1$1 rem &n)) = Cx(&1)`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS `(c:num->complex) 1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC DIRICHLET_CHARACTER_NUM_OF_INT_REM THEN
        ASM_REWRITE_TAC[];
        ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_1]];
      REWRITE_TAC[COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `n * m EXP 2`; `n:num`; `m:num`;
    `\t:complex. (f:complex->complex)(t / Cx(&m))`]
   CUSP_OLDFORMS_DILATION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0] THEN CONJ_TAC THENL
     [REWRITE_TAC[EXP_2] THEN CONV_TAC NUMBER_RULE;
      REWRITE_TAC[MESON[MULT_CLAUSES] `n = n * e <=> n * e = n * 1`;
                  EQ_MULT_LCANCEL; EXP_EQ_1] THEN
      ASM_REWRITE_TAC[ARITH_EQ]];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[]) THEN
  SUBGOAL_THEN `(f:complex->complex) IN cusp_oldforms k (n * m EXP 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUSP_OLDFORMS_EQ THEN
    EXISTS_TAC `\z:complex. (f:complex->complex)((Cx(&m) * z) / Cx(&m))` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(COMPLEX_FIELD `~(z = Cx(&0)) ==> (z * x) / z = x`) THEN
    ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:int`; `n * m EXP 2`; `f:complex->complex`]
    CUSP_OLDFORMS_INTER_CUSP_NEWFORMS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HECKE_NEWFORMS_IMP_CUSP_NEWFORMS; MULT_EQ_0; EXP_EQ_0];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `~p ==> p ==> F`) THEN
  MATCH_MP_TAC HECKE_NEWFORMS_NONZERO THEN
  MAP_EVERY EXISTS_TAC [`k:int`; `n * m EXP 2`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Proposition A: the type of a newform of level n q^2 at the prime q is     *)
(* irreducible, occurs once in the functions on the pairs of lines modulo q  *)
(* and is not the trivial module.                                            *)
(* ------------------------------------------------------------------------- *)

let MG_S_PROP_A = prove
 (`!q n k c f.
     prime q /\ ~(n = 0) /\ ~(q divides n) /\ &1 <= k /\
     dirichlet_character n c /\
     f IN hecke_newforms k (n * q EXP 2) /\
     (!y t. y IN congruence_subgroup_0 (n * q EXP 2) /\ t IN upper_halfplane
       ==> modular_slash k y f t = c(num_of_int(y$2$2 rem &(n))) * f t)
     ==> mgs_simple_type q (mgs_type q n k c (ml_line_pairs q) (mgs_pairs_act
       q) (ml_line_pairs_base q) f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "law"))))))) THEN
  SUBGOAL_THEN `~(q = 0) /\ ~(q = 1) /\ coprime(q,n)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[PRIME_IMP_NZ; PRIME_COPRIME_EQ] THEN
    ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPEC `q:num` MG_S_PAIRS_TORUS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "tor")] THEN
  REWRITE_TAC[mgs_simple_type] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MGSA_TYPE_SUBMODULE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC;
    X_GEN_TAC
     `e:((int^2->bool)#(int^2->bool)->complex)->
        ((int^2->bool)#(int^2->bool)->complex)` THEN
    DISCH_TAC THEN MATCH_MP_TAC MGSA_TYPE_ONCE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MGSA_TYPE_NONTRIVIAL THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[irreducible_group_module] THEN
  MP_TAC(ISPECL
   [`q:num`; `n:num`; `k:int`; `c:num->complex`; `ml_line_pairs q`;
    `mgs_pairs_act q`; `ml_line_pairs_base q`; `f:complex->complex`]
   MGSA_TYPE_SUBMODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "wsub")] THEN
  MP_TAC(ISPECL
   [`q:num`; `ml_line_pairs q`; `mgs_pairs_act q`; `ml_line_pairs_base q`]
   MGSA_FUN_MODULE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "vmod")] THEN
  SUBGOAL_THEN
   `group_carrier
     (subgroup_generated
       (FST(product_module (ml_line_pairs q)
             (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring)))
       (mgs_type q n k c (ml_line_pairs q) (mgs_pairs_act q)
         (ml_line_pairs_base q) f)) =
    mgs_type q n k c (ml_line_pairs q) (mgs_pairs_act q)
      (ml_line_pairs_base q) f`
  (LABEL_TAC "wcar") THENL
   [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN
    USE_THEN "wsub" (ACCEPT_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP);
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_SUBMODULE_IMP_GROUP_MODULE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[trivial_group; FST] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`q:num`; `n:num`; `k:int`; `c:num->complex`; `ml_line_pairs q`;
      `mgs_pairs_act q`; `ml_line_pairs_base q`; `f:complex->complex`]
     MGSA_TYPE_NONTRIVIAL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> F`) THEN
    ASM_REWRITE_TAC[IN_SING] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "vmod" (MATCH_MP_TAC o el 6 o CONJUNCTS o
      MATCH_MP GROUP_MODULE_ACTION) THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `s:((int^2->bool)#(int^2->bool)->complex)->bool` THEN
    MP_TAC(ISPECL
     [`complex_ring`;
      `general_linear_group (integer_mod_ring q):(int^2^2)group`;
      `FST(product_module (ml_line_pairs q)
            (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))`;
      `SND(product_module (ml_line_pairs q)
            (\pr:(int^2->bool)#(int^2->bool). ring_module complex_ring))`;
      `mgs_fun_act q (mgs_pairs_act q) (ml_line_pairs q)
       :int^2^2->((int^2->bool)#(int^2->bool)->complex)->
        ((int^2->bool)#(int^2->bool)->complex)`;
      `mgs_type q n k c (ml_line_pairs q) (mgs_pairs_act q)
        (ml_line_pairs_base q) f`;
      `s:((int^2->bool)#(int^2->bool)->complex)->bool`]
     GROUP_SUBMODULE_OF_SUBMODULE) THEN
    ASM_REWRITE_TAC[PAIR] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FST] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED] THEN STRIP_TAC THEN
    MATCH_MP_TAC MGSA_TYPE_IRREDUCIBLE THEN ASM_REWRITE_TAC[]]);;

the_interface := mg_s_typea_saved_interface;;
type_invention_error := mg_s_typea_saved_tie;;
