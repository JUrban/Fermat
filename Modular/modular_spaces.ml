(* ========================================================================= *)
(* The spaces of modular forms and cusp forms as modules over the complex    *)
(* numbers, and the dimension formula of level one.                          *)
(*                                                                           *)
(* A form is a total function complex->complex of which only the values on   *)
(* the upper half-plane matter, so modular_forms k G is a set of functions   *)
(* in which a form has many representatives. The module of forms has one     *)
(* element for each form f, the function RESTRICTION upper_halfplane f, in   *)
(* the module of all functions on the upper half-plane,                      *)
(*                                                                           *)
(*   product_module upper_halfplane (\z:complex. ring_module complex_ring)   *)
(*                                                                           *)
(* in the sense of Library/modules.ml (a module is a pair of an abelian      *)
(* group and a scalar multiplication). For an integer k and a set G of       *)
(* matrices,                                                                 *)
(*                                                                           *)
(*   modular_forms_module k G   is the submodule of the function module with *)
(*                              the carrier {RESTRICTION upper_halfplane f | *)
(*                              f IN modular_forms k G},                     *)
(*   cusp_forms_module k G      the same for cusp_forms k G.                 *)
(*                                                                           *)
(* For every k and G:                                                        *)
(*   SUBMODULE_MODULAR_FORMS, SUBMODULE_CUSP_FORMS: these two sets are       *)
(*     submodules of the function module (by                                 *)
(*     SUBMODULE_PRODUCT_MODULE_RESTRICTIONS of Library/modules.ml: a set of *)
(*     total functions that is closed under 0, sums and scalar multiples     *)
(*     gives a submodule of a product module);                               *)
(*   MODULE_MODULAR_FORMS_MODULE, MODULE_CUSP_FORMS_MODULE: both are modules *)
(*     over complex_ring;                                                    *)
(*   MODULAR_FORMS_MODULE, CUSP_FORMS_MODULE: the carrier, the zero, the     *)
(*     negation, the addition and the scalar multiplication, as clauses;     *)
(*   RESTRICTION_IN_MODULAR_FORMS_MODULE, CARRIER_MODULAR_FORMS_MODULE: for  *)
(*     G inside the modular group, RESTRICTION upper_halfplane f is in the   *)
(*     carrier iff f is a form, and the carrier is the set of the forms that *)
(*     are ARB off the upper half-plane; likewise for cusp forms. (Two       *)
(*     restrictions are equal iff the functions agree on the upper           *)
(*     half-plane: this is RESTRICTION_EXTENSION.)                           *)
(*   SUBMODULE_CUSP_FORMS_MODULE: the cusp forms are a submodule of the      *)
(*     module of forms;                                                      *)
(*   MODULE_HOMOMORPHISM_QCOEFFICIENT, MODULE_HOMOMORPHISM_QCOEFFICIENTS: if *)
(*     T is in G, the coefficients f |-> qcoefficient (&1) f n of the        *)
(*     q-expansion are module homomorphisms into ring_module complex_ring,   *)
(*     and the first d of them together into free_module complex_ring        *)
(*     {n | n < d};                                                          *)
(*   GROUP_SUM_CUSP_FORMS_MODULE, GROUP_SUM_MODULAR_FORMS_MODULE: finite     *)
(*     sums in cusp_forms_module k G and in modular_forms_module k G are     *)
(*     pointwise sums;                                                       *)
(*   IN_MODULE_SPAN_CUSP_FORMS_MODULE, MODULE_INDEPENDENT_CUSP_FORMS_MODULE: *)
(*     spans and linear independence in cusp_forms_module k G in terms of    *)
(*     functions: a function that is on the upper half-plane a linear        *)
(*     combination of the elements of a finite subset b of the module gives  *)
(*     an element of the span of b, and b is independent if every linear     *)
(*     combination of b that vanishes on the upper half-plane has the        *)
(*     coefficients 0.                                                       *)
(*                                                                           *)
(* Level one. Write M_k = modular_forms_module k (group_carrier              *)
(* modular_group) and S_k for the cusp forms, E_k = eisenstein_e k.          *)
(*   MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION: for a natural number k, M_k   *)
(*     is a finite free module, of dimension 0 if k is odd, k DIV 12 if      *)
(*     k MOD 12 = 2, and k DIV 12 + 1 otherwise;                             *)
(*   CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION: S_k is finite free of that       *)
(*     dimension less one (CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION_SHIFT: the  *)
(*     dimension of S_k is that of M_(k - 12), for every integer k);         *)
(*   MODULAR_FORMS_MODULE_LEVEL_ONE_TRIVIAL,                                 *)
(*   MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION_EQ_0,                          *)
(*   CUSP_FORMS_MODULE_LEVEL_ONE_TRIVIAL: for an integer k, M_k is finite    *)
(*     free, and it is trivial (and of dimension 0) iff k < 0, k is odd or   *)
(*     k = 2; S_k is trivial iff k < 12, k is odd or k = 14;                 *)
(*   MODULE_ISOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS: for even k the first d  *)
(*     coefficients of the q-expansion, d the dimension, are an isomorphism  *)
(*     of M_k onto free_module complex_ring {n | n < d};                     *)
(*   MODULE_BASIS_EISENSTEIN_MONOMIALS: the restrictions of the monomials    *)
(*     E_4^a E_6^b with 4 a + 6 b = k are a basis of M_k                     *)
(*     (MODULE_ISOMORPHISM_EISENSTEIN_MONOMIALS: M_k is isomorphic to the    *)
(*     free module on the set of these pairs (a,b)), and their number is the *)
(*     dimension (CARD_ISOBARIC_EXPONENTS_4_6,                               *)
(*     HAS_SIZE_EISENSTEIN_MONOMIALS);                                       *)
(*   MODULE_ISOMORPHISM_MODULAR_DISCRIMINANT_MUL: multiplication by the      *)
(*     discriminant is an isomorphism of M_(k - 12) onto S_k, for every      *)
(*     integer k; MODULE_BASIS_MODULAR_DISCRIMINANT: the discriminant is a   *)
(*     basis of S_12;                                                        *)
(*   MODULE_ISOMORPHISM_EISENSTEIN_CUSP_FORMS: for even k >= 4, M_k is the   *)
(*     direct sum of the line spanned by E_k and of S_k: (c,g) |-> c E_k + g *)
(*     is an isomorphism of prod_module (ring_module complex_ring) S_k onto  *)
(*     M_k;                                                                  *)
(*   MODULAR_FORMS_LEVEL_ONE_WEIGHTS_INDEPENDENT: forms of pairwise          *)
(*     different weights are linearly independent: if the sum of finitely    *)
(*     many forms f_k of weight k vanishes on the upper half-plane, then so  *)
(*     does each f_k;                                                        *)
(*   MODULAR_FORMS_LEVEL_ONE_CONST, MODULAR_FORMS_LEVEL_ONE_EQ_QCOEFFICIENT: *)
(*     a constant is a modular form of level one and weight k only if k = 0  *)
(*     or the constant is 0, so a form of level one and weight other than 0  *)
(*     is determined by its coefficients of positive index.                  *)
(*                                                                           *)
(* Method. The algebra is that of Library/modules.ml and the facts about     *)
(* forms are those of Modular/level_one.ml. Isomorphisms are obtained from   *)
(* homomorphisms that have trivial kernel and are onto                       *)
(* (MODULE_ISOMORPHISM_KERNEL_IMAGE). The dimension formula is               *)
(* MODULAR_FORMS_LEVEL_ONE_DIMENSION read as an isomorphism with a free      *)
(* module (FINITE_FREE_MODULE_EQ_DIMENSION). The basis of monomials is the   *)
(* image of the standard basis of a free module under the isomorphism that   *)
(* MODULAR_FORMS_LEVEL_ONE_EISENSTEIN_SPAN and EISENSTEIN_E_4_6_INDEPENDENT  *)
(* give, and the two isomorphisms together count the pairs (a,b). For cusp   *)
(* forms everything is carried over by the multiplication by the             *)
(* discriminant (CUSP_FORMS_LEVEL_ONE_DISCRIMINANT). For different weights,  *)
(* the relation at the images of z under the matrices with the rows (0,-1)   *)
(* and (1,n) says that the polynomial with the coefficients f_k(z) vanishes  *)
(* at all the points z + n.                                                  *)
(* ========================================================================= *)

needs "Modular/level_one.ml";;
needs "Library/linear_algebra.ml";;
needs "Multivariate/complex_ring.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The modules of modular forms and of cusp forms of weight k for a set G of *)
(* matrices: the restrictions of the forms to the upper half-plane, in the   *)
(* module of all complex functions on the upper half-plane.                  *)
(* ------------------------------------------------------------------------- *)

let modular_forms_module = new_definition
 `modular_forms_module (k:int) (G:int^2^2->bool) =
        submodule_generated complex_ring
         (product_module upper_halfplane
           (\z:complex. ring_module complex_ring))
         {RESTRICTION upper_halfplane f | f IN modular_forms k G}`;;

let cusp_forms_module = new_definition
 `cusp_forms_module (k:int) (G:int^2^2->bool) =
        submodule_generated complex_ring
         (product_module upper_halfplane
           (\z:complex. ring_module complex_ring))
         {RESTRICTION upper_halfplane f | f IN cusp_forms k G}`;;

let SUBMODULE_MODULAR_FORMS = prove
 (`!k G. submodule complex_ring
          (product_module upper_halfplane
            (\z:complex. ring_module complex_ring))
          {RESTRICTION upper_halfplane f | f IN modular_forms k G}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUBMODULE_PRODUCT_MODULE_RESTRICTIONS THEN
  REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; IN_UNIV; MODULAR_FORMS_0] THEN
  SIMP_TAC[MODULAR_FORMS_ADD; MODULAR_FORMS_CMUL]);;

let SUBMODULE_CUSP_FORMS = prove
 (`!k G. submodule complex_ring
          (product_module upper_halfplane
            (\z:complex. ring_module complex_ring))
          {RESTRICTION upper_halfplane f | f IN cusp_forms k G}`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUBMODULE_PRODUCT_MODULE_RESTRICTIONS THEN
  REWRITE_TAC[MODULE_RING_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; IN_UNIV; CUSP_FORMS_0] THEN
  SIMP_TAC[CUSP_FORMS_ADD; CUSP_FORMS_CMUL]);;

let MODULE_MODULAR_FORMS_MODULE = prove
 (`!k G. module complex_ring (modular_forms_module k G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[modular_forms_module] THEN
  MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
  MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE]);;

let MODULE_CUSP_FORMS_MODULE = prove
 (`!k G. module complex_ring (cusp_forms_module k G)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cusp_forms_module] THEN
  MATCH_MP_TAC MODULE_SUBMODULE_GENERATED THEN
  MATCH_MP_TAC MODULE_PRODUCT_MODULE THEN REWRITE_TAC[MODULE_RING_MODULE]);;

let MODULAR_FORMS_MODULE = prove
 (`(!k G. group_carrier(FST(modular_forms_module k G)) =
          {RESTRICTION upper_halfplane f | f IN modular_forms k G}) /\
   (!k G. group_id(FST(modular_forms_module k G)) =
          RESTRICTION upper_halfplane (\z. Cx(&0))) /\
   (!k G. group_inv(FST(modular_forms_module k G)) =
          \f. RESTRICTION upper_halfplane (\z. --(f z))) /\
   (!k G. group_mul(FST(modular_forms_module k G)) =
          \f g. RESTRICTION upper_halfplane (\z. f z + g z)) /\
   (!k G. SND(modular_forms_module k G) =
          \c f. RESTRICTION upper_halfplane (\z. c * f z))`,
  REWRITE_TAC[modular_forms_module; SUBMODULE_GENERATED] THEN
  SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_PRODUCT_MODULE;
           MODULE_RING_MODULE] THEN
  SIMP_TAC[MODULE_SPAN_EQ_SELF; MODULE_PRODUCT_MODULE; MODULE_RING_MODULE;
           SUBMODULE_MODULAR_FORMS] THEN
  REWRITE_TAC[product_module; FST; SND; PRODUCT_GROUP; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES]);;

let CUSP_FORMS_MODULE = prove
 (`(!k G. group_carrier(FST(cusp_forms_module k G)) =
          {RESTRICTION upper_halfplane f | f IN cusp_forms k G}) /\
   (!k G. group_id(FST(cusp_forms_module k G)) =
          RESTRICTION upper_halfplane (\z. Cx(&0))) /\
   (!k G. group_inv(FST(cusp_forms_module k G)) =
          \f. RESTRICTION upper_halfplane (\z. --(f z))) /\
   (!k G. group_mul(FST(cusp_forms_module k G)) =
          \f g. RESTRICTION upper_halfplane (\z. f z + g z)) /\
   (!k G. SND(cusp_forms_module k G) =
          \c f. RESTRICTION upper_halfplane (\z. c * f z))`,
  REWRITE_TAC[cusp_forms_module; SUBMODULE_GENERATED] THEN
  SIMP_TAC[CARRIER_SUBMODULE_GENERATED; MODULE_PRODUCT_MODULE;
           MODULE_RING_MODULE] THEN
  SIMP_TAC[MODULE_SPAN_EQ_SELF; MODULE_PRODUCT_MODULE; MODULE_RING_MODULE;
           SUBMODULE_CUSP_FORMS] THEN
  REWRITE_TAC[product_module; FST; SND; PRODUCT_GROUP; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Membership in the carriers in terms of forms. If G is a subset of the     *)
(* modular group, a function that agrees with a form on the upper half-plane *)
(* is a form, and the elements of the module are the forms that take the     *)
(* value ARB off the upper half-plane.                                       *)
(* ------------------------------------------------------------------------- *)

let IN_MODULAR_FORMS_MODULE = prove
 (`!k G f.
        f IN modular_forms k G
        ==> RESTRICTION upper_halfplane f IN
            group_carrier(FST(modular_forms_module k G))`,
  REWRITE_TAC[MODULAR_FORMS_MODULE] THEN SET_TAC[]);;

let IN_CUSP_FORMS_MODULE = prove
 (`!k G f.
        f IN cusp_forms k G
        ==> RESTRICTION upper_halfplane f IN
            group_carrier(FST(cusp_forms_module k G))`,
  REWRITE_TAC[CUSP_FORMS_MODULE] THEN SET_TAC[]);;

let RESTRICTION_IN_MODULAR_FORMS_MODULE = prove
 (`!k G f.
        G SUBSET group_carrier modular_group
        ==> (RESTRICTION upper_halfplane f IN
             group_carrier(FST(modular_forms_module k G)) <=>
             f IN modular_forms k G)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORMS_MODULE; IN_ELIM_THM; RESTRICTION_EXTENSION] THEN
  EQ_TAC THENL [ASM_MESON_TAC[MODULAR_FORMS_EQ]; MESON_TAC[]]);;

let RESTRICTION_IN_CUSP_FORMS_MODULE = prove
 (`!k G f.
        G SUBSET group_carrier modular_group
        ==> (RESTRICTION upper_halfplane f IN
             group_carrier(FST(cusp_forms_module k G)) <=>
             f IN cusp_forms k G)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CUSP_FORMS_MODULE; IN_ELIM_THM; RESTRICTION_EXTENSION] THEN
  EQ_TAC THENL [ASM_MESON_TAC[CUSP_FORMS_EQ]; MESON_TAC[]]);;

let CARRIER_MODULAR_FORMS_MODULE = prove
 (`!k G. G SUBSET group_carrier modular_group
         ==> group_carrier(FST(modular_forms_module k G)) =
             modular_forms k G INTER EXTENSIONAL upper_halfplane`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULAR_FORMS_MODULE; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `x:complex->complex` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC MODULAR_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[RESTRICTION];
    STRIP_TAC THEN EXISTS_TAC `x:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

let CARRIER_CUSP_FORMS_MODULE = prove
 (`!k G. G SUBSET group_carrier modular_group
         ==> group_carrier(FST(cusp_forms_module k G)) =
             cusp_forms k G INTER EXTENSIONAL upper_halfplane`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CUSP_FORMS_MODULE; EXTENSION; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `x:complex->complex` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `f:complex->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN
    MATCH_MP_TAC CUSP_FORMS_EQ THEN EXISTS_TAC `f:complex->complex` THEN
    ASM_SIMP_TAC[RESTRICTION];
    STRIP_TAC THEN EXISTS_TAC `x:complex->complex` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    ASM_REWRITE_TAC[RESTRICTION_FIXPOINT]]);;

let SUBMODULE_CUSP_FORMS_MODULE = prove
 (`!k G. submodule complex_ring (modular_forms_module k G)
                   (group_carrier(FST(cusp_forms_module k G)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CUSP_FORMS_MODULE; modular_forms_module] THEN
  SIMP_TAC[SUBMODULE_GENERATED_OF_SUBMODULE; MODULE_PRODUCT_MODULE;
           MODULE_RING_MODULE; SUBMODULE_MODULAR_FORMS] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUBMODULE_OF_SUBGROUP_GENERATED o
    snd) THEN
  REWRITE_TAC[PAIR; SUBMODULE_MODULAR_FORMS] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SUBMODULE_CUSP_FORMS; SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `f:complex->complex` THEN
  ASM_SIMP_TAC[CUSP_FORMS_IMP_MODULAR_FORMS]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of the q-expansion as module homomorphisms, for a set G  *)
(* that contains T: each coefficient is a homomorphism into the ring as a    *)
(* module over itself, and the first d of them together are a homomorphism   *)
(* into the free module on {n | n < d}.                                      *)
(* ------------------------------------------------------------------------- *)

let MODULE_HOMOMORPHISM_QCOEFFICIENT = prove
 (`!k G n.
        sl2_t IN G
        ==> module_homomorphism complex_ring
             (modular_forms_module k G,ring_module complex_ring)
             (\f. qcoefficient (&1) f n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              MODULAR_FORMS_MODULE; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; SUBSET_UNIV; IN_UNIV] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[QCOEFFICIENT_RESTRICTION_UPPER_HALFPLANE] THEN CONJ_TAC THENL
   [X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1) (\z. (f:complex->complex) z + g z) n` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_ADD THEN ASM_MESON_TAC[]];
    X_GEN_TAC `c:complex` THEN X_GEN_TAC `f:complex->complex` THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `qcoefficient (&1) (\z. c * (f:complex->complex) z) n` THEN
    CONJ_TAC THENL
     [AP_THM_TAC THEN MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
      SIMP_TAC[RESTRICTION];
      MATCH_MP_TAC QCOEFFICIENT_MODULAR_FORMS_CMUL THEN ASM_MESON_TAC[]]]);;

let MODULE_HOMOMORPHISM_QCOEFFICIENTS = prove
 (`!k G d.
        sl2_t IN G
        ==> module_homomorphism complex_ring
             (modular_forms_module k G,free_module complex_ring {n | n < d})
             (\f. RESTRICTION {n | n < d} (qcoefficient (&1) f))`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[free_module; SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_NUMSEG_LT] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `modular_forms_module k G`;
    `\n:num. ring_module complex_ring`;
    `\n (f:complex->complex). qcoefficient (&1) f n`; `{n:num | n < d}`]
   MODULE_HOMOMORPHISM_INTO_PRODUCT_MODULE) THEN
  ASM_SIMP_TAC[MODULE_HOMOMORPHISM_QCOEFFICIENT] THEN REWRITE_TAC[ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Level one: the modules that are trivial, the first coefficients of the    *)
(* q-expansion as coordinates, and the dimension formula.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_MODULE_LEVEL_ONE_TRIVIAL = prove
 (`!k. trivial_group
        (FST(modular_forms_module k (group_carrier modular_group))) <=>
       k < &0 \/ ~(&2 divides k) \/ k = &2`,
  GEN_TAC THEN
  REWRITE_TAC[TRIVIAL_GROUP_SUBSET; MODULAR_FORMS_MODULE; SUBSET;
              FORALL_IN_GSPEC; IN_SING; RESTRICTION_EXTENSION] THEN
  EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[DE_MORGAN_THM; INT_NOT_LT; GSYM INT_OF_NUM_EXISTS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) MP_TAC) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_2; INT_OF_NUM_EQ] THEN
    REWRITE_TAC[EVEN_EXISTS_4_6; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`; `b:num`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    DISCH_THEN(MP_TAC o SPEC
     `\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b`) THEN
    REWRITE_TAC[EISENSTEIN_E_4_6_MONOMIAL] THEN
    MP_TAC(ISPECL
     [`&(4 * a + 6 * b):int`; `group_carrier modular_group`;
      `\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b`]
     MODULAR_FORMS_EQ_0) THEN
    REWRITE_TAC[EISENSTEIN_E_4_6_MONOMIAL; MODULAR_GROUP_GENERATORS] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[EISENSTEIN_E_4_6_MONOMIAL; CX_INJ] THEN REAL_ARITH_TAC;
    STRIP_TAC THEN X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THENL
     [MATCH_MP_TAC MODULAR_FORMS_NEGATIVE_WEIGHT THEN ASM_MESON_TAC[];
      MATCH_MP_TAC MODULAR_FORMS_LEVEL_ONE_ODD_WEIGHT THEN ASM_MESON_TAC[];
      MATCH_MP_TAC MODULAR_FORMS_WEIGHT_TWO THEN ASM_MESON_TAC[]]]);;

let MODULE_ISOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS = prove
 (`!k. EVEN k
       ==> module_isomorphism complex_ring
            (modular_forms_module (&k) (group_carrier modular_group),
             free_module complex_ring
              {n | n < (if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1)})
            (\f. RESTRICTION
                  {n | n < (if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1)}
                  (qcoefficient (&1) f))`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULAR_FORMS_LEVEL_ONE_DIMENSION) THEN
  ABBREV_TAC `d = if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`&k:int`; `group_carrier modular_group`; `d:num`]
    MODULE_HOMOMORPHISM_QCOEFFICIENTS) THEN
  REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MODULE_ISOMORPHISM_GEN; GROUP_ISOMORPHISM] THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [ASM_SMT_TAC[group_homomorphism]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; CARRIER_FREE_MODULE; IN_ELIM_THM; IN_IMAGE;
                MODULAR_FORMS_MODULE] THEN
    X_GEN_TAC `c:num->complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `c:num->complex`) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION upper_halfplane (f:complex->complex)` THEN
    REWRITE_TAC[QCOEFFICIENT_RESTRICTION_UPPER_HALFPLANE] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN
      ASM_REWRITE_TAC[RESTRICTION_UNIQUE; IN_ELIM_THM];
      ASM_SMT_TAC[]];
    REWRITE_TAC[MODULAR_FORMS_MODULE; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_GSPEC] THEN
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[QCOEFFICIENT_RESTRICTION_UPPER_HALFPLANE;
                RESTRICTION_EXTENSION; IN_ELIM_THM] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION = prove
 (`!k. finite_free_module complex_ring
        (modular_forms_module (&k) (group_carrier modular_group)) /\
       module_dimension complex_ring
        (modular_forms_module (&k) (group_carrier modular_group)) =
       if ODD k then 0
       else if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1`,
  GEN_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `trivial_group
       (FST(modular_forms_module (&k) (group_carrier modular_group)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[MODULAR_FORMS_MODULE_LEVEL_ONE_TRIVIAL] THEN
      ASM_REWRITE_TAC[GSYM num_divides; DIVIDES_2; NOT_EVEN];
      ASM_SIMP_TAC[FINITE_FREE_MODULE_TRIVIAL; MODULE_DIMENSION_TRIVIAL;
                   FIELD_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE]];
    W(MP_TAC o PART_MATCH (lhand o rand) FINITE_FREE_MODULE_EQ_DIMENSION o
      snd) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; MODULE_MODULAR_FORMS_MODULE; CX_INJ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_SYM THEN
    REWRITE_TAC[MODULE_FREE_MODULE; MODULE_MODULAR_FORMS_MODULE] THEN
    MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
    ASM_MESON_TAC[MODULE_ISOMORPHISM_MODULAR_FORMS_QCOEFFICIENTS; NOT_ODD]]);;

let MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION_EQ_0 = prove
 (`!k. finite_free_module complex_ring
        (modular_forms_module k (group_carrier modular_group)) /\
       (module_dimension complex_ring
         (modular_forms_module k (group_carrier modular_group)) = 0 <=>
        k < &0 \/ ~(&2 divides k) \/ k = &2)`,
  GEN_TAC THEN ASM_CASES_TAC `k:int < &0` THENL
   [SUBGOAL_THEN
     `trivial_group
       (FST(modular_forms_module k (group_carrier modular_group)))`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[MODULAR_FORMS_MODULE_LEVEL_ONE_TRIVIAL];
      ASM_SIMP_TAC[FINITE_FREE_MODULE_TRIVIAL; MODULE_DIMENSION_TRIVIAL;
                   FIELD_COMPLEX_RING; MODULE_MODULAR_FORMS_MODULE]];
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC o
      REWRITE_RULE[INT_NOT_LT; GSYM INT_OF_NUM_EXISTS]) THEN
    REWRITE_TAC[MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION] THEN
    REWRITE_TAC[GSYM num_divides; DIVIDES_2; INT_OF_NUM_EQ; NOT_EVEN] THEN
    ASM_CASES_TAC `n = 2` THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: the monomials E_4^a E_6^b with 4 a + 6 b = k are a basis of    *)
(* the forms of weight k. The module of forms is isomorphic to the free      *)
(* module on the set of the pairs (a,b), the basis is the image of the       *)
(* standard basis, and the number of the pairs is the dimension.             *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_EISENSTEIN_MONOMIALS = prove
 (`!k. module_isomorphism complex_ring
        (free_module complex_ring {(a,b) | 4 * a + 6 * b = k},
         modular_forms_module (&k) (group_carrier modular_group))
        (\c. RESTRICTION upper_halfplane
              (\z. vsum {(a,b) | 4 * a + 6 * b = k}
                        (\(a,b). c(a,b) * eisenstein_e 4 z pow a *
                                 eisenstein_e 6 z pow b)))`,
  GEN_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; free_module] THEN
  SIMP_TAC[SUM_MODULE_EQ_PRODUCT_MODULE; FINITE_ISOBARIC_EXPONENTS_4_6] THEN
  REWRITE_TAC[product_module; FST; SND; PRODUCT_GROUP; RING_MODULE_FST_SND;
              RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES; MODULAR_FORMS_MODULE;
              IN_CARTESIAN_PRODUCT; IN_UNIV; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[RESTRICTION_EXTENSION] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `c:num#num->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC
     `\z. vsum {(a,b) | 4 * a + 6 * b = k}
               (\(a,b). (c:num#num->complex)(a,b) * eisenstein_e 4 z pow a *
                        eisenstein_e 6 z pow b)` THEN
    REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_EISENSTEIN_SPAN] THEN
    EXISTS_TAC `\a b. (c:num#num->complex)(a,b)` THEN REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:num#num->complex`; `c':num#num->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SIMP_TAC[GSYM VSUM_ADD; FINITE_ISOBARIC_EXPONENTS_4_6] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    SIMP_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`u:complex`; `c:num#num->complex`] THEN
    STRIP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_ISOBARIC_EXPONENTS_4_6] THEN
    MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    SIMP_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `c:num#num->complex` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `\a b. (c:num#num->complex)(a,b)`]
      EISENSTEIN_E_4_6_INDEPENDENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION_UNIQUE_ALT; FORALL_PAIR_THM;
                    IN_ELIM_PAIR_THM];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `f:complex->complex` THEN
    REWRITE_TAC[MODULAR_FORMS_LEVEL_ONE_EISENSTEIN_SPAN] THEN
    DISCH_THEN(X_CHOOSE_TAC `c:num->num->complex`) THEN
    EXISTS_TAC
     `RESTRICTION {(a,b) | 4 * a + 6 * b = k}
                  (\(a,b). (c:num->num->complex) a b)` THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; RESTRICTION] THEN
    SIMP_TAC[]]);;

let MODULE_BASIS_EISENSTEIN_MONOMIALS = prove
 (`!k. module_basis complex_ring
        (modular_forms_module (&k) (group_carrier modular_group))
        {RESTRICTION upper_halfplane
          (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) |
         4 * a + 6 * b = k}`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `free_module complex_ring {(a,b) | 4 * a + 6 * b = k}`;
    `modular_forms_module (&k) (group_carrier modular_group)`;
    `\c. RESTRICTION upper_halfplane
          (\z. vsum {(a,b) | 4 * a + 6 * b = k}
                    (\(a,b). c(a,b) * eisenstein_e 4 z pow a *
                             eisenstein_e 6 z pow b))`;
    `IMAGE (free_module_basis complex_ring {(a,b) | 4 * a + 6 * b = k})
           {(a,b) | 4 * a + 6 * b = k}`]
   MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; MODULE_MODULAR_FORMS_MODULE;
              MODULE_ISOMORPHISM_EISENSTEIN_MONOMIALS;
              MODULE_BASIS_FREE_MODULE] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM IMAGE_o] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM; EXISTS_PAIR_THM;
              IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
  X_GEN_TAC `x:complex->complex` THEN
  SUBGOAL_THEN
   `!a b. 4 * a + 6 * b = k
          ==> RESTRICTION upper_halfplane
               (\z. vsum {(a,b) | 4 * a + 6 * b = k}
                     (\(a',b').
                        free_module_basis complex_ring
                          {(a,b) | 4 * a + 6 * b = k} (a,b) (a',b') *
                        eisenstein_e 4 z pow a' * eisenstein_e 6 z pow b')) =
              RESTRICTION upper_halfplane
               (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b)`
   (fun th -> SMT_TAC[th]) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum {(a,b) | 4 * a + 6 * b = k}
         (\p. if p = (a:num,b:num)
              then eisenstein_e 4 z pow a * eisenstein_e 6 z pow b
              else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; free_module_basis;
                RESTRICTION; COMPLEX_RING_CLAUSES; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`a':num`; `b':num`] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_PAIR_THM]]);;

let CARD_ISOBARIC_EXPONENTS_4_6 = prove
 (`!k. CARD {(a,b) | 4 * a + 6 * b = k} =
       if ODD k then 0
       else if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `free_module complex_ring {(a,b) | 4 * a + 6 * b = k}`;
    `modular_forms_module (&k) (group_carrier modular_group)`;
    `\c. RESTRICTION upper_halfplane
          (\z. vsum {(a,b) | 4 * a + 6 * b = k}
                    (\(a,b). c(a,b) * eisenstein_e 4 z pow a *
                             eisenstein_e 6 z pow b))`]
   MODULE_DIMENSION_ISOMORPHISM) THEN
  REWRITE_TAC[MODULE_FREE_MODULE; MODULE_MODULAR_FORMS_MODULE;
              MODULE_ISOMORPHISM_EISENSTEIN_MONOMIALS;
              MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION] THEN
  SIMP_TAC[MODULE_DIMENSION_FREE_MODULE; FIELD_COMPLEX_RING;
           FINITE_ISOBARIC_EXPONENTS_4_6]);;

let HAS_SIZE_EISENSTEIN_MONOMIALS = prove
 (`!k. {RESTRICTION upper_halfplane
         (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) |
        4 * a + 6 * b = k} HAS_SIZE
       (if ODD k then 0
        else if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1)`,
  GEN_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `modular_forms_module (&k) (group_carrier modular_group)`;
    `{RESTRICTION upper_halfplane
       (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) |
      4 * a + 6 * b = k}`]
   FINITE_FREE_MODULE_DIMENSION) THEN
  REWRITE_TAC[MODULE_MODULAR_FORMS_MODULE; MODULE_BASIS_EISENSTEIN_MONOMIALS;
              MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION;
              COMPLEX_RING_CLAUSES; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* Level one: the cusp forms. The multiplication by the discriminant is an   *)
(* isomorphism of the forms of weight k - 12 onto the cusp forms of weight   *)
(* k, which gives the trivial modules, the dimensions, and the basis of the  *)
(* cusp forms of weight 12.                                                  *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_MODULAR_DISCRIMINANT_MUL = prove
 (`!k. module_isomorphism complex_ring
        (modular_forms_module (k - &12) (group_carrier modular_group),
         cusp_forms_module k (group_carrier modular_group))
        (\f. RESTRICTION upper_halfplane (\z. modular_discriminant z * f z))`,
  GEN_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM;
              MODULAR_FORMS_MODULE; CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES;
              IN_UNIV; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
              RESTRICTION_EXTENSION] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `g:complex->complex` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `\z. modular_discriminant z * (g:complex->complex) z` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN
      EXISTS_TAC `g:complex->complex` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[RESTRICTION_EXTENSION] THEN SIMP_TAC[RESTRICTION]];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    CONV_TAC COMPLEX_RING;
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN
    ASM_REWRITE_TAC[RESTRICTION; COMPLEX_ENTIRE] THEN
    ASM_MESON_TAC[MODULAR_DISCRIMINANT_NONZERO; IN_UPPER_HALFPLANE];
    X_GEN_TAC `f:complex->complex` THEN
    REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_DISCRIMINANT] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION upper_halfplane (g:complex->complex)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[RESTRICTION]]]);;

let CUSP_FORMS_MODULE_LEVEL_ONE_TRIVIAL = prove
 (`!k. trivial_group
        (FST(cusp_forms_module k (group_carrier modular_group))) <=>
       k < &12 \/ ~(&2 divides k) \/ k = &14`,
  GEN_TAC THEN
  MP_TAC(MATCH_MP ISOMORPHIC_MODULE_TRIVIALITY
   (MATCH_MP ISOMORPHIC_MODULE_ISOMORPHISM
     (SPEC `k:int` MODULE_ISOMORPHISM_MODULAR_DISCRIMINANT_MUL))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[MODULAR_FORMS_MODULE_LEVEL_ONE_TRIVIAL] THEN
  SUBGOAL_THEN `&2 divides (k - &12:int) <=> &2 divides k` SUBST1_TAC THENL
   [SUBST1_TAC(INT_ARITH `k - &12:int = k - &2 * &6`) THEN
    REWRITE_TAC[INTEGER_RULE
     `!d k e:int. d divides (k - d * e) <=> d divides k`];
    REWRITE_TAC[INT_ARITH `(k - &12:int < &0 <=> k < &12) /\
                           (k - &12:int = &2 <=> k = &14)`]]);;

let CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION_SHIFT = prove
 (`!k. finite_free_module complex_ring
        (cusp_forms_module k (group_carrier modular_group)) /\
       module_dimension complex_ring
        (cusp_forms_module k (group_carrier modular_group)) =
       module_dimension complex_ring
        (modular_forms_module (k - &12) (group_carrier modular_group))`,
  GEN_TAC THEN MATCH_MP_TAC MODULE_DIMENSION_ISOMORPHIC_FINITE_FREE THEN
  REWRITE_TAC[MODULE_MODULAR_FORMS_MODULE; MODULE_CUSP_FORMS_MODULE;
              MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION_EQ_0;
              COMPLEX_RING_CLAUSES; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MATCH_MP_TAC ISOMORPHIC_MODULE_ISOMORPHISM THEN
  MESON_TAC[MODULE_ISOMORPHISM_MODULAR_DISCRIMINANT_MUL]);;

let CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION = prove
 (`!k. finite_free_module complex_ring
        (cusp_forms_module (&k) (group_carrier modular_group)) /\
       module_dimension complex_ring
        (cusp_forms_module (&k) (group_carrier modular_group)) =
       (if ODD k then 0
        else if k MOD 12 = 2 then k DIV 12 else k DIV 12 + 1) - 1`,
  GEN_TAC THEN REWRITE_TAC[CUSP_FORMS_MODULE_LEVEL_ONE_DIMENSION_SHIFT] THEN
  ASM_CASES_TAC `k < 12` THENL
   [MP_TAC(SPEC `&k - &12:int`
      MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION_EQ_0) THEN
    ASM_REWRITE_TAC[INT_ARITH `a - b:int < &0 <=> a < b`; INT_OF_NUM_LT] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[DIV_LT] THEN
    REPEAT COND_CASES_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `&k - &12:int = &(k - 12)` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[MODULAR_FORMS_MODULE_LEVEL_ONE_DIMENSION] THEN
    SUBGOAL_THEN `?j. k = j + 1 * 12` (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC `k - 12` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; ARITH_EQ] THEN
    REWRITE_TAC[ARITH_RULE `(j + 1 * 12) - 12 = j`; ODD_ADD; ODD_MULT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC]);;

let MODULE_BASIS_MODULAR_DISCRIMINANT = prove
 (`module_basis complex_ring
     (cusp_forms_module (&12) (group_carrier modular_group))
     {RESTRICTION upper_halfplane modular_discriminant}`,
  MP_TAC(ISPECL
   [`complex_ring`;
    `modular_forms_module (&12 - &12) (group_carrier modular_group)`;
    `cusp_forms_module (&12) (group_carrier modular_group)`;
    `\f. RESTRICTION upper_halfplane
          (\z. modular_discriminant z * (f:complex->complex) z)`;
    `{RESTRICTION upper_halfplane
       (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) |
      4 * a + 6 * b = 0}`]
   MODULE_BASIS_ISOMORPHIC_IMAGE_GEN) THEN
  REWRITE_TAC[MODULE_MODULAR_FORMS_MODULE; MODULE_CUSP_FORMS_MODULE;
              MODULE_ISOMORPHISM_MODULAR_DISCRIMINANT_MUL] THEN
  REWRITE_TAC[INT_SUB_REFL; MODULE_BASIS_EISENSTEIN_MONOMIALS] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{RESTRICTION upper_halfplane
       (\z. eisenstein_e 4 z pow a * eisenstein_e 6 z pow b) |
      4 * a + 6 * b = 0} =
    {RESTRICTION upper_halfplane (\z. Cx(&1))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING;
                ARITH_RULE `4 * a + 6 * b = 0 <=> a = 0 /\ b = 0`] THEN
    GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID] THEN
    MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
    REWRITE_TAC[complex_pow; COMPLEX_MUL_LID];
    REWRITE_TAC[IMAGE_CLAUSES] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    SIMP_TAC[RESTRICTION; COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: for even k >= 4 the forms of weight k are the direct sum of    *)
(* the line spanned by the Eisenstein series E_k and of the cusp forms: each *)
(* form is c E_k + g for exactly one number c, the coefficient of index 0,   *)
(* and exactly one cusp form g.                                              *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_EISENSTEIN_CUSP_FORMS = prove
 (`!k. EVEN k /\ 4 <= k
       ==> module_isomorphism complex_ring
            (prod_module (ring_module complex_ring)
              (cusp_forms_module (&k) (group_carrier modular_group)),
             modular_forms_module (&k) (group_carrier modular_group))
            (\(c,g). RESTRICTION upper_halfplane
                       (\z. c * eisenstein_e k z + g z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MODULE_ISOMORPHISM_KERNEL_IMAGE THEN
  REWRITE_TAC[MODULE_HOMOMORPHISM_GEN; GROUP_HOMOMORPHISM; PROD_MODULE_ALT;
              FST; SND; PROD_GROUP; RING_MODULE_FST_SND; RING_ADDITIVE_GROUP;
              COMPLEX_RING_CLAUSES; MODULAR_FORMS_MODULE; CUSP_FORMS_MODULE;
              SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS; IN_UNIV;
              PAIR_EQ] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC;
              RESTRICTION_EXTENSION] THEN
  SUBGOAL_THEN
   `eisenstein_e k IN modular_forms (&k) (group_carrier modular_group)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EISENSTEIN_E_MODULAR_FORM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c g. g IN cusp_forms (&k) (group_carrier modular_group)
          ==> (\z. c * eisenstein_e k z + g z) IN
              modular_forms (&k) (group_carrier modular_group) /\
              qcoefficient (&1) (\z. c * eisenstein_e k z + g z) 0 = c`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP_FORMS_IMP_MODULAR_FORMS) THEN
    MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`; `c:complex`; `eisenstein_e k`]
     MODULAR_FORMS_CMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`;
      `\z. c * eisenstein_e k z`; `g:complex->complex`; `0`]
     QCOEFFICIENT_MODULAR_FORMS_ADD) THEN
    MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`;
      `\z. c * eisenstein_e k z`; `g:complex->complex`]
     MODULAR_FORMS_ADD) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`; `c:complex`; `eisenstein_e k`;
      `0`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
    MP_TAC(ISPECL
     [`&k:int`; `group_carrier modular_group`; `g:complex->complex`]
     CUSP_FORMS_QCOEFFICIENT_0) THEN
    ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`c:complex`; `g:complex->complex`] THEN
    DISCH_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
    EXISTS_TAC `\z. c * eisenstein_e k z + (g:complex->complex) z` THEN
    ASM_SIMP_TAC[RESTRICTION_EXTENSION; RESTRICTION];
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    CONV_TAC COMPLEX_RING;
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    CONV_TAC COMPLEX_RING;
    MAP_EVERY X_GEN_TAC [`c:complex`; `g:complex->complex`] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `c = Cx(&0)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`c:complex`; `g:complex->complex`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL
       [`&k:int`; `group_carrier modular_group`;
        `\z. c * eisenstein_e k z + (g:complex->complex) z`]
       MODULAR_FORMS_EQ_0) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ANTS_TAC THENL
       [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
        ASM_REWRITE_TAC[RESTRICTION];
        SIMP_TAC[]];
      REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
      ASM_REWRITE_TAC[RESTRICTION; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID]];
    X_GEN_TAC `f:complex->complex` THEN DISCH_TAC THEN
    EXISTS_TAC
     `qcoefficient (&1) f 0,
      RESTRICTION upper_halfplane
       (\z. (f:complex->complex) z -
            qcoefficient (&1) f 0 * eisenstein_e k z)` THEN
    REWRITE_TAC[IN_CROSS; IN_UNIV; IN_ELIM_THM; RESTRICTION_EXTENSION] THEN
    CONJ_TAC THENL
     [EXISTS_TAC
       `\z. (f:complex->complex) z -
            qcoefficient (&1) f 0 * eisenstein_e k z` THEN
      REWRITE_TAC[CUSP_FORMS_LEVEL_ONE_QCOEFFICIENT] THEN
      MP_TAC(ISPECL
       [`&k:int`; `group_carrier modular_group`; `qcoefficient (&1) f 0`;
        `eisenstein_e k`] MODULAR_FORMS_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPECL
       [`&k:int`; `group_carrier modular_group`; `f:complex->complex`;
        `\z. qcoefficient (&1) f 0 * eisenstein_e k z`; `0`]
       QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
      MP_TAC(ISPECL
       [`&k:int`; `group_carrier modular_group`; `f:complex->complex`;
        `\z. qcoefficient (&1) f 0 * eisenstein_e k z`]
       MODULAR_FORMS_SUB) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL
       [`&k:int`; `group_carrier modular_group`; `qcoefficient (&1) f 0`;
        `eisenstein_e k`; `0`] QCOEFFICIENT_MODULAR_FORMS_CMUL) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[QCOEFFICIENT_EISENSTEIN_E] THEN CONV_TAC COMPLEX_RING;
      SIMP_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
      CONV_TAC COMPLEX_RING]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: forms of pairwise different weights are linearly independent.  *)
(* If f_i has weight i for i = 0,...,N and the sum of the f_i vanishes on    *)
(* the upper half-plane, then at the image of z under the matrix with the    *)
(* rows (0,-1) and (1,n) the relation reads sum f_i(z) (z + n)^i = 0, so the *)
(* polynomial with the coefficients f_i(z) has infinitely many roots. The    *)
(* forms of negative weight vanish anyway.                                   *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_WEIGHTS_INDEPENDENT = prove
 (`!s f. FINITE s /\
         (!k. k IN s
              ==> f k IN modular_forms k (group_carrier modular_group)) /\
         (!z. z IN upper_halfplane ==> vsum s (\k. f k z) = Cx(&0))
         ==> !k z. k IN s /\ z IN upper_halfplane ==> f k z = Cx(&0)`,
  let lemma = prove
   (`!N f. (!i. i <= N
                ==> f i IN modular_forms (&i) (group_carrier modular_group)) /\
           (!z. z IN upper_halfplane ==> vsum (0..N) (\i. f i z) = Cx(&0))
           ==> !i z. i <= N /\ z IN upper_halfplane ==> f i z = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `INFINITE {w | vsum (0..N)
                         (\i. (f:num->complex->complex) i z * w pow i) =
                    Cx(&0)}`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[INFINITE; COMPLEX_POLYFUN_FINITE_ROOTS; IN_NUMSEG; LE_0] THEN
      MESON_TAC[]] THEN
    MATCH_MP_TAC INFINITE_SUPERSET THEN
    EXISTS_TAC `IMAGE (\n. z + Cx(&n)) (:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INFINITE_IMAGE THEN REWRITE_TAC[num_INFINITE; IN_UNIV] THEN
      REWRITE_TAC[COMPLEX_RING `z + a:complex = z + b <=> a = b`; CX_INJ;
                  REAL_OF_NUM_EQ];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `n:num` THEN
    ABBREV_TAC `g:int^2^2 = ring_mat2 (&0) (-- &1) (&1) (&n)` THEN
    SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[IN_MODULAR_GROUP_MAT2] THEN
      INT_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `automorphy_factor g z = z + Cx(&n)` ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      REWRITE_TAC[AUTOMORPHY_FACTOR_MAT2; int_of_num_th; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear g z`) THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[IN_MODULAR_FORMS] THEN
    DISCH_THEN(MP_TAC o SPECL [`g:int^2^2`; `z:complex`] o CONJUNCT1 o
      CONJUNCT2) THEN
    ASM_REWRITE_TAC[modular_slash; COMPLEX_ZPOW_NUM] THEN
    SUBGOAL_THEN `~((z + Cx(&n)) pow i = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
      ASM_MESON_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR];
      CONV_TAC COMPLEX_FIELD]) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k z. k IN s /\ k < &0 /\ z IN upper_halfplane
          ==> (f:int->complex->complex) k z = Cx(&0)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[MODULAR_FORMS_NEGATIVE_WEIGHT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`num_of_int`; `s:int->bool`] UPPER_BOUND_FINITE_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(ISPECL
   [`N:num`;
    `\i. if &i IN (s:int->bool) then (f:int->complex->complex) (&i)
         else (\z. Cx(&0))`]
   lemma) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[MODULAR_FORMS_0];
      ALL_TAC] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[COND_RATOR] THEN
    UNDISCH_TAC
     `!z. z IN upper_halfplane
          ==> vsum s (\k. (f:int->complex->complex) k z) = Cx(&0)` THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    TRANS_TAC EQ_TRANS
     `vsum (IMAGE int_of_num {i | i IN 0..N /\ &i IN (s:int->bool)})
           (\k. (f:int->complex->complex) k z)` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
      SIMP_TAC[FINITE_RESTRICT; FINITE_NUMSEG; INT_OF_NUM_EQ] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[VSUM_RESTRICT_SET; o_DEF; COMPLEX_VEC_0];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_IMAGE;
                  IN_NUMSEG; LE_0] THEN
      CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `k:int` THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM INT_NOT_LE] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
      EXISTS_TAC `num_of_int k` THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]];
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`k:int`; `z:complex`] THEN
    STRIP_TAC THEN ASM_CASES_TAC `k:int < &0` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC o
      REWRITE_RULE[INT_NOT_LT; GSYM INT_OF_NUM_EXISTS]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&i:int`) THEN
    ASM_REWRITE_TAC[NUM_OF_INT_OF_NUM]]);;

(* ------------------------------------------------------------------------- *)
(* Level one: forms whose coefficients of positive index vanish. Such a form *)
(* is constant on the upper half-plane (MODULAR_FORMS_QCOEFFICIENT_CONSTANT  *)
(* of Modular/modular_forms.ml), and a constant is a modular form of weight  *)
(* k only for k = 0 or if it is 0, since forms of different weights are      *)
(* linearly independent. So a form of level one and weight other than 0 is   *)
(* determined by its coefficients of positive index.                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FORMS_LEVEL_ONE_CONST = prove
 (`!k c. (\z. c) IN modular_forms k (group_carrier modular_group) <=>
         k = &0 \/ c = Cx(&0)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[MODULAR_FORMS_CONST; MODULAR_FORMS_0]] THEN
  DISCH_TAC THEN ASM_CASES_TAC `k:int = &0` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`{&0:int,k}`; `\j:int. \z:complex. if j = &0 then c else --c`]
   MODULAR_FORMS_LEVEL_ONE_WEIGHTS_INDEPENDENT) THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[MODULAR_FORMS_CONST] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`;
                     `\z:complex. (c:complex)`] MODULAR_FORMS_NEG) THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY] THEN
      ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC COMPLEX_RING];
    DISCH_THEN(MP_TAC o SPECL [`&0:int`; `ii`]) THEN
    REWRITE_TAC[IN_INSERT; IN_UPPER_HALFPLANE; IM_II; REAL_LT_01]]);;

let MODULAR_FORMS_LEVEL_ONE_EQ_QCOEFFICIENT = prove
 (`!k f g.
        ~(k = &0) /\
        f IN modular_forms k (group_carrier modular_group) /\
        g IN modular_forms k (group_carrier modular_group) /\
        (!n. ~(n = 0) ==> qcoefficient (&1) f n = qcoefficient (&1) g n)
        ==> !z. z IN upper_halfplane ==> f z = g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `h = \z. (f:complex->complex) z - g z` THEN
  SUBGOAL_THEN `h IN modular_forms k (group_carrier modular_group)`
  ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN MATCH_MP_TAC MODULAR_FORMS_SUB THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:int`; `group_carrier modular_group`; `h:complex->complex`]
   MODULAR_FORMS_QCOEFFICIENT_CONSTANT) THEN
  ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "h" THEN
    MP_TAC(ISPECL [`k:int`; `group_carrier modular_group`;
                   `f:complex->complex`; `g:complex->complex`; `n:num`]
      QCOEFFICIENT_MODULAR_FORMS_SUB) THEN
    ASM_SIMP_TAC[MODULAR_GROUP_GENERATORS; COMPLEX_SUB_REFL];
    DISCH_TAC] THEN
  MP_TAC(SPECL [`k:int`; `qcoefficient (&1) h 0`]
    MODULAR_FORMS_LEVEL_ONE_CONST) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_FORMS_EQ THEN EXISTS_TAC `h:complex->complex` THEN
    ASM_SIMP_TAC[SUBSET_REFL];
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `!z. z IN upper_halfplane ==> (h:complex->complex) z = Cx(&0)`
    THEN EXPAND_TAC "h" THEN REWRITE_TAC[COMPLEX_SUB_0]]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums in the module of cusp forms are pointwise sums.               *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_CUSP_FORMS_MODULE = prove
 (`!k G t (f:A->complex->complex).
        FINITE t /\
        (!i. i IN t ==> f i IN group_carrier(FST(cusp_forms_module k G)))
        ==> group_sum (FST(cusp_forms_module k G)) t f =
            RESTRICTION upper_halfplane (\z. vsum t (\i. f i z))`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    REWRITE_TAC[CUSP_FORMS_MODULE; VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`i:A`; `t:A->bool`] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(cusp_forms_module k G)`; `i:A`; `t:A->bool`;
                 `f:A->complex->complex`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `FST(cusp_forms_module k G)`;
                     `SND(cusp_forms_module k G)`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[PAIR; MODULE_CUSP_FORMS_MODULE];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; VSUM_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Finite sums in the module of modular forms are pointwise sums (as in      *)
(* GROUP_SUM_CUSP_FORMS_MODULE).                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_SUM_MODULAR_FORMS_MODULE = prove
 (`!k G t (f:A->complex->complex).
        FINITE t /\
        (!i. i IN t ==> f i IN group_carrier(FST(modular_forms_module k G)))
        ==> group_sum (FST(modular_forms_module k G)) t f =
            RESTRICTION upper_halfplane (\z. vsum t (\i. f i z))`,
  GEN_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CONJUNCT1(SPEC_ALL GROUP_SUM_CLAUSES_EXISTS)] THEN
    REWRITE_TAC[MODULAR_FORMS_MODULE; VSUM_CLAUSES; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`i:A`; `t:A->bool`] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FST(modular_forms_module k G)`; `i:A`; `t:A->bool`;
                 `f:A->complex->complex`] ABELIAN_GROUP_SUM_CLAUSES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`complex_ring`; `FST(modular_forms_module k G)`;
                     `SND(modular_forms_module k G)`]
        MODULE_IMP_ABELIAN_GROUP) THEN
      REWRITE_TAC[PAIR; MODULE_MODULAR_FORMS_MODULE];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `t:A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[MODULAR_FORMS_MODULE; RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION_DEFINED; VSUM_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Spans and linear independence in the module of the cusp forms for a set G *)
(* of matrices, in terms of functions: a function that is on the upper       *)
(* half-plane a linear combination of elements of a finite set b of the      *)
(* module gives an element of the span of b, and b is independent if every   *)
(* linear combination of b that vanishes on the upper half-plane has the     *)
(* coefficients 0.                                                           *)
(* ------------------------------------------------------------------------- *)

let IN_MODULE_SPAN_CUSP_FORMS_MODULE = prove
 (`!k G b c f.
        FINITE b /\
        b SUBSET group_carrier(FST(cusp_forms_module k G)) /\
        (!z. z IN upper_halfplane ==> f z = vsum b (\h. c h * h z))
        ==> RESTRICTION upper_halfplane f IN
            module_span complex_ring (cusp_forms_module k G) b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `RESTRICTION upper_halfplane f =
    group_sum (FST(cusp_forms_module k G)) b
              (\h. SND(cusp_forms_module k G)
                     ((c:(complex->complex)->complex) h) h)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_CUSP_FORMS_MODULE o
      rand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:complex->complex` THEN
      DISCH_TAC THEN
      MP_TAC(ISPECL
       [`(c:(complex->complex)->complex) h`; `h:complex->complex`]
       (MATCH_MP MODULE_SMUL_GEN
         (SPECL [`k:int`; `G:int^2^2->bool`] MODULE_CUSP_FORMS_MODULE))) THEN
      REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RESTRICTION_EXTENSION] THEN X_GEN_TAC `z:complex` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CUSP_FORMS_MODULE; RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k G)`;
    `SND(cusp_forms_module k G)`] MODULE_SPAN_CLOSED) THEN
  REWRITE_TAC[PAIR; MODULE_CUSP_FORMS_MODULE; COMPLEX_RING_CLAUSES;
              IN_UNIV] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC
   `\y:complex->complex.
        y IN module_span complex_ring (cusp_forms_module k G) b`
   GROUP_SUM_CLOSED)) THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `h:complex->complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBST1_TAC(SYM(ISPEC `cusp_forms_module k G` PAIR)) THEN
  MATCH_MP_TAC IN_MODULE_SPAN_SUPERSET THEN ASM_REWRITE_TAC[]);;

let MODULE_INDEPENDENT_CUSP_FORMS_MODULE = prove
 (`!k G b.
        FINITE b /\
        b SUBSET group_carrier(FST(cusp_forms_module k G)) /\
        (!c. (!z. z IN upper_halfplane
                  ==> vsum b (\h. c h * h z) = Cx(&0))
             ==> !h. h IN b ==> c h = Cx(&0))
        ==> module_independent complex_ring (cusp_forms_module k G) b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`complex_ring`; `FST(cusp_forms_module k G)`;
    `SND(cusp_forms_module k G)`; `b:(complex->complex)->bool`;
    `\h:complex->complex. h`] MODULE_INDEPENDENT_IMAGE_INJECTIVE) THEN
  REWRITE_TAC[IMAGE_ID; PAIR; MODULE_CUSP_FORMS_MODULE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; GSYM SUBSET] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `c:(complex->complex)->complex` THEN
  W(MP_TAC o PART_MATCH (lhand o rand) GROUP_SUM_CUSP_FORMS_MODULE o
    lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:complex->complex` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL
     [`(c:(complex->complex)->complex) h`; `h:complex->complex`]
     (MATCH_MP MODULE_SMUL_GEN
       (SPECL [`k:int`; `G:int^2^2->bool`] MODULE_CUSP_FORMS_MODULE))) THEN
    REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[CUSP_FORMS_MODULE; RESTRICTION_EXTENSION] THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `h:complex->complex` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RESTRICTION]);;
